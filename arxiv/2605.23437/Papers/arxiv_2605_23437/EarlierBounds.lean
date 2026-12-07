module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács,
"A superlinear improvement on line-free sets in $\mathbb{F}_p^3$", arXiv:2605.23437 (v2),
https://arxiv.org/abs/2605.23437. Original paper copyright (c) 2026 Benedek Kovács, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23437.PlanarBlocking
public import PaperLib.Combinatorics.Design.AffineBlocking.PlaneBound

/-!
# Section 1 Setup and Earlier Bounds on Line-Free Sets in $\mathbb{F}_p^3$ (`arXiv:2605.23437v1`)

This module formalizes, under standard Lean axioms, the combinatorial setup, low-dimensional
sharpness facts, blocking-number characterizations, and earlier `3`-dimensional bounds from
Section 1 (and the single-special-layer construction noted in Section 2) of Benedek Kovács,
*"A superlinear improvement on line-free sets in $\mathbb{F}_p^3$"* (`arXiv:2605.23437v2`).

## Main declarations

- `Papers.arxiv_2605_23437.standardHypercube`,
  `Papers.arxiv_2605_23437.isLineFree_standardHypercube`,
  `Papers.arxiv_2605_23437.isAPFree_standardHypercube`,
  `Papers.arxiv_2605_23437.standardHypercube_card_le_maxAPFreeCard`: hypercube
  `{0, 1, ..., p - 2}^n` in `Fin n → ZMod p` and `(p - 1)^n` lower bound.
- `Papers.arxiv_2605_23437.maxAPFreeCard_one_eq`,
  `Papers.arxiv_2605_23437.maxAPFreeCard_two_eq`,
  `Papers.arxiv_2605_23437.affineBlockingNumberPrimePow_one_two_eq`,
  `Papers.arxiv_2605_23437.capSet_collinear_iff_sum_eq_zero`: low-dimensional sharpness and
  characteristic-`3` collinearity.
- `Papers.arxiv_2605_23437.affineBlockingNumberPrimePow_eq_sInf_of_card_eq`,
  `Papers.arxiv_2605_23437.exists_isBlockingSet_card_eq_affineBlockingNumberPrimePow`,
  `Papers.arxiv_2605_23437.affineBlockingNumberPrimePow_pos_and_lt`,
  `Papers.arxiv_2605_23437.affineBlockingNumberPrimePow_two_three_add_maxAPFreeCard`:
  blocking-number characterization and `3D` complement duality.
- `Papers.arxiv_2605_23437.earlierLayer`, `Papers.arxiv_2605_23437.earlierLineFreeSet`,
  `Papers.arxiv_2605_23437.isLineFree_earlierLineFreeSet`,
  `Papers.arxiv_2605_23437.earlier_lower_bound`,
  `Papers.arxiv_2605_23437.earlier_lower_bound_expanded`: single-special-layer `3D` construction
  and `(p - 1)^3 + p - 2√p` lower bound for primes `p ≥ 5`.
- `Papers.arxiv_2605_23437.earlier_upper_bound`,
  `Papers.arxiv_2605_23437.earlier_upper_bound_lt_sziklai`,
  `Papers.arxiv_2605_23437.earlier_lower_bound_five`,
  `Papers.arxiv_2605_23437.earlier_bounds_five`: `p^3 - 2p^2 - (√2 - 1)p + 2` upper bound for
  primes `p ≥ 3`, strict improvement over `p^3 - 2p^2 + 1`, and concrete `p = 5` witnesses.

## Source correspondence

- `main.tex` (`arXiv:2605.23437v2`):
  - Section 1 setup, cap-set collinearity, hypercube bound, and `n = 1, 2` sharpness
    (lines 57–63, 109): `standardHypercube`, `mem_standardHypercube_iff_zmodInterval`,
    `card_standardHypercube`, `isLineFree_standardHypercube`, `isAPFree_standardHypercube`,
    `standardHypercube_card_le_maxAPFreeCard`, `maxAPFreeCard_one_eq`, `maxAPFreeCard_two_eq`,
    `affineBlockingNumberPrimePow_one_two_eq`, `capSet_collinear_iff_sum_eq_zero`.
  - Earlier `3D` lower bound (`\label{thm:earlier}`, lines 65–68) and single-special-layer
    construction (line 124): `earlierLayer`, `earlierLineFreeSet`, `isLineFree_earlierLineFreeSet`,
    `isAPFree_earlierLineFreeSet`, `card_earlierLineFreeSet_ge`, `earlier_lower_bound`,
    `earlier_lower_bound_expanded`, `earlier_lower_bound_five`.
  - Earlier `3D` upper bound and comparison with Sziklai's bound (lines 72–77):
    `earlier_upper_bound`, `earlier_upper_bound_lt_sziklai`, `earlier_bounds_five`.
  - Blocking-set definition and `3D` duality (lines 87–91):
    `affineBlockingNumberPrimePow_eq_sInf_of_card_eq`,
    `exists_isBlockingSet_card_eq_affineBlockingNumberPrimePow`,
    `affineBlockingNumberPrimePow_pos_and_lt`,
    `affineBlockingNumberPrimePow_two_three_add_maxAPFreeCard`.

## Formalization Notes

None.
-/

public section

open scoped Affine

namespace Papers.arxiv_2605_23437

open PaperLib.AffineBlocking

/-! ### 1. Hypercube construction, cap-set collinearity, sharpness, and blocking duality -/

section SetupAndDuality

private theorem natCast_pred_eq_neg_one' {p : ℕ} (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  calc
    ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 : ℕ) : ZMod p) := by push_cast; ring
    _ = (p : ZMod p) := by rw [Nat.sub_add_cancel hp]
    _ = 0 := ZMod.natCast_self p

/-- The standard hypercube `{0, 1, ..., p - 2}^n` in `Fin n → ZMod p`, defined as the
coordinate-avoiding cube excluding `-1` (`= p - 1`) in every coordinate. -/
noncomputable def standardHypercube (p n : ℕ) [NeZero p] : Finset (Fin n → ZMod p) :=
  coordAvoidCubeFinset fun _ : Fin n ↦ (-1 : ZMod p)

/-- Definitional unfolding of `Papers.arxiv_2605_23437.standardHypercube`. -/
theorem standardHypercube_def (p n : ℕ) [NeZero p] :
    standardHypercube p n = coordAvoidCubeFinset fun _ : Fin n ↦ (-1 : ZMod p) := by rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.standardHypercube`. -/
@[simp, grind =]
theorem mem_standardHypercube_iff {p n : ℕ} [NeZero p] {x : Fin n → ZMod p} :
    x ∈ standardHypercube p n ↔ ∀ j : Fin n, x j ≠ -1 := by
  rw [standardHypercube_def]
  exact mem_coordAvoidCubeFinset_iff

/-- Set coercion of `standardHypercube p n`. -/
@[simp]
theorem coe_standardHypercube (p n : ℕ) [NeZero p] :
    (standardHypercube p n : Set (Fin n → ZMod p)) =
      coordAvoidCube fun _ : Fin n ↦ (-1 : ZMod p) := by simp [standardHypercube_def]

/-- For `2 ≤ p`, a point `x : Fin n → ZMod p` lies in `standardHypercube p n` if and only if every
coordinate `x j` lies in `zmodInterval p 0 (p - 2)`. -/
theorem mem_standardHypercube_iff_zmodInterval {p n : ℕ} [NeZero p] (hp : 2 ≤ p)
    {x : Fin n → ZMod p} :
    x ∈ standardHypercube p n ↔ ∀ j : Fin n, x j ∈ zmodInterval p 0 (p - 2) := by
  rw [mem_standardHypercube_iff]; refine forall_congr' fun j ↦ ?_
  rw [mem_zmodInterval_iff_val (by omega), ← natCast_pred_eq_neg_one' (by omega)]
  have hj_lt : (x j).val < p := (x j).val_lt
  have hp1_val : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨fun hne ↦ ?_, fun ⟨_, hle⟩ heq ↦ by have hv := congrArg ZMod.val heq; omega⟩
  have hval_ne : (x j).val ≠ p - 1 := fun hv ↦ hne (ZMod.val_injective p (hv.trans hp1_val.symm))
  omega

/-- The standard hypercube `standardHypercube p n` has cardinality `(p - 1)^n`. -/
@[simp]
theorem card_standardHypercube (p n : ℕ) [NeZero p] :
    (standardHypercube p n).card = (p - 1) ^ n := by
  rw [standardHypercube_def, card_coordAvoidCubeFinset, ZMod.card]

/-- For prime `p`, `standardHypercube p n` is line-free in `Fin n → ZMod p`. -/
theorem isLineFree_standardHypercube (p n : ℕ) [Fact p.Prime] :
    IsLineFree (ZMod p) (standardHypercube p n : Set (Fin n → ZMod p)) := by
  rw [coe_standardHypercube]; exact isLineFree_coordAvoidCube _

/-- For prime `p`, `standardHypercube p n` contains no nontrivial `p`-term arithmetic
progression in `Fin n → ZMod p`. -/
theorem isAPFree_standardHypercube (p n : ℕ) [Fact p.Prime] :
    IsAPFree p (standardHypercube p n : Set (Fin n → ZMod p)) :=
  isAPFree_prime_iff_isLineFree.mpr (isLineFree_standardHypercube p n)

/-- Hypercube lower bound: for prime `p` and dimension `n`, `(p - 1)^n ≤ maxAPFreeCard p n (ZMod p)`
witnessed by `standardHypercube p n`. -/
theorem standardHypercube_card_le_maxAPFreeCard (p n : ℕ) [Fact p.Prime] :
    (p - 1) ^ n ≤ maxAPFreeCard p n (ZMod p) := by
  rw [← card_standardHypercube p n]; exact (isAPFree_standardHypercube p n).card_le_maxAPFreeCard

/-- Sharpness of the hypercube bound in dimension `1`: `maxAPFreeCard p 1 (ZMod p) = p - 1`. -/
theorem maxAPFreeCard_one_eq (p : ℕ) [Fact p.Prime] :
    maxAPFreeCard p 1 (ZMod p) = p - 1 := maxAPFreeCard_prime_one p

/-- Sharpness of the hypercube bound in dimension `2` (Jamison–Brouwer–Schrijver):
`maxAPFreeCard p 2 (ZMod p) = (p - 1)^2`. -/
theorem maxAPFreeCard_two_eq (p : ℕ) [Fact p.Prime] :
    maxAPFreeCard p 2 (ZMod p) = (p - 1) ^ 2 := maxAPFreeCard_prime_two p

/-- Planar `1`-blocking number over a prime `p` (Jamison–Brouwer–Schrijver):
`affineBlockingNumberPrimePow 1 2 p = 2 * p - 1`. -/
theorem affineBlockingNumberPrimePow_one_two_eq (p : ℕ) [Fact p.Prime] :
    affineBlockingNumberPrimePow 1 2 p = 2 * p - 1 := by
  rw [affineBlockingNumberPrimePow_prime]
  have hsum : affineBlockingNumber 1 2 (ZMod p) + (p - 1) ^ 2 = p ^ 2 := by
    rw [← maxAPFreeCard_prime_two p]
    exact affineBlockingNumber_add_maxAPFreeCard (by decide : 1 ≤ 2)
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hsq : p ^ 2 = (p - 1) ^ 2 + (2 * p - 1) := by
    rw [hm, Nat.add_sub_cancel]
    have h1 : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    omega
  omega

/-- Cap-set collinearity criterion in `Fin n → ZMod 3`: three pairwise distinct points
`a, b, c : Fin n → ZMod 3` form the point set of an affine line if and only if `a + b + c = 0`. -/
theorem capSet_collinear_iff_sum_eq_zero {n : ℕ} {a b c : Fin n → ZMod 3}
    (hdist : [a, b, c].Nodup) :
    (∃ L : AffineSubspace (ZMod 3) (Fin n → ZMod 3),
      IsAffineLine (ZMod 3) L ∧ (L : Set (Fin n → ZMod 3)) = {a, b, c}) ↔
      a + b + c = 0 :=
  exists_isAffineLine_zmod3_eq_iff fun hab ↦ (List.nodup_cons.mp hdist).1 (by simp [hab])

/-- For every finite field `F` of cardinality `q`, `affineBlockingNumberPrimePow d n q` equals the
minimum cardinality `sInf` of a `d`-blocking set in `Fin n → F`. -/
theorem affineBlockingNumberPrimePow_eq_sInf_of_card_eq (d n : ℕ) (F : Type*) [Field F]
    [Fintype F] {q : ℕ} (hqF : Fintype.card F = q) :
    affineBlockingNumberPrimePow d n q =
      sInf {k : ℕ | ∃ B : Finset (Fin n → F),
        IsBlockingSet F d (B : Set (Fin n → F)) ∧ B.card = k} := by
  rw [affineBlockingNumberPrimePow_eq_of_card_eq d n F hqF, affineBlockingNumber_def]

/-- Attainment of `affineBlockingNumberPrimePow d n q`: for every finite field `F` of cardinality
`q`, there exists a `d`-blocking `Finset` in `Fin n → F` of exact size
`affineBlockingNumberPrimePow d n q`, and no `d`-blocking `Finset` is smaller. -/
theorem exists_isBlockingSet_card_eq_affineBlockingNumberPrimePow (d n : ℕ) (F : Type*) [Field F]
    [Fintype F] {q : ℕ} (hqF : Fintype.card F = q) :
    (∃ B : Finset (Fin n → F),
      IsBlockingSet F d (B : Set (Fin n → F)) ∧
        B.card = affineBlockingNumberPrimePow d n q) ∧
      ∀ B' : Finset (Fin n → F),
        IsBlockingSet F d (B' : Set (Fin n → F)) →
          affineBlockingNumberPrimePow d n q ≤ B'.card := by
  rw [affineBlockingNumberPrimePow_eq_of_card_eq d n F hqF]
  exact ⟨affineBlockingNumber_spec d n F, fun _ hB' ↦ hB'.affineBlockingNumber_le⟩

/-- For `1 ≤ d`, `d ≤ n - 1` (hence `2 ≤ n`), and prime power `q`, the `d`-blocking number
`affineBlockingNumberPrimePow d n q` satisfies `1 ≤ a_d(n, q)` and `a_d(n, q) < q^n`. -/
theorem affineBlockingNumberPrimePow_pos_and_lt {d n q : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hq : IsPrimePow q) :
    1 ≤ affineBlockingNumberPrimePow d n q ∧ affineBlockingNumberPrimePow d n q < q ^ n := by
  classical
  let p₀ := q.minFac; let k₀ := Nat.log p₀ q
  let _ : Fact p₀.Prime := ⟨Nat.minFac_prime hq.ne_one⟩
  let F := GaloisField p₀ k₀; let _ : Fintype F := Fintype.ofFinite F
  have hq_nat := hq; rw [isPrimePow_nat_iff] at hq_nat
  rcases hq_nat with ⟨r, e, hp_prime, hr_pos, hq_eq⟩
  have hp₀_eq : p₀ = r := by dsimp [p₀]; rw [← hq_eq]; exact hp_prime.pow_minFac hr_pos.ne'
  have hk₀_eq : k₀ = e := by dsimp [k₀]; rw [hp₀_eq, ← hq_eq, Nat.log_pow hp_prime.one_lt]
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p₀ k₀ (by omega), hp₀_eq, hk₀_eq, hq_eq]
  rw [affineBlockingNumberPrimePow_eq_of_card_eq d n F hcard]
  refine ⟨affineBlockingNumber_pos (by omega) F, ?_⟩
  let B : Finset (Fin n → F) := Finset.univ.erase 0
  have hB : IsBlockingSet F d (B : Set (Fin n → F)) := by
    rw [isBlockingSet_iff]; intro L hL
    obtain ⟨x₀, hx₀⟩ := hL.nonempty
    have hfr := hL.finrank_direction; rw [Module.finrank_fin_fun] at hfr
    have hne_bot : L.direction ≠ ⊥ := fun hbot ↦ by rw [hbot] at hfr; simp at hfr; omega
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    by_cases hx0 : x₀ = 0
    · refine ⟨v +ᵥ x₀, ?_, AffineSubspace.vadd_mem_of_mem_direction hvL hx₀⟩
      rw [Finset.mem_coe, Finset.mem_erase, hx0, vadd_eq_add, add_zero]
      exact ⟨hv0, Finset.mem_univ _⟩
    · exact ⟨x₀, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩), hx₀⟩
  have hle : affineBlockingNumber d n F ≤ B.card := hB.affineBlockingNumber_le
  have hBcard : B.card = q ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n → F)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, hcard]
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow n q hq.pos
  omega

/-- Three-dimensional complement-duality identity over a prime `p`:
`affineBlockingNumberPrimePow 2 3 p + maxAPFreeCard p 3 (ZMod p) = p^3`. -/
theorem affineBlockingNumberPrimePow_two_three_add_maxAPFreeCard (p : ℕ) [Fact p.Prime] :
    affineBlockingNumberPrimePow 2 3 p + maxAPFreeCard p 3 (ZMod p) = p ^ 3 := by
  rw [affineBlockingNumberPrimePow_prime]
  exact affineBlockingNumber_add_maxAPFreeCard (by decide : 1 ≤ 3)

end SetupAndDuality

/-! ### 2. Single-special-layer 3D construction and `(p - 1)^3 + p - 2√p` lower bound -/

section EarlierConstructionAndLowerBound

private theorem two_le_sqrt_and_le_sub_three {p : ℕ} (hp : 5 ≤ p) :
    2 ≤ Nat.sqrt p ∧ Nat.sqrt p ≤ p - 3 := by
  set r := Nat.sqrt p
  have hr2 : 2 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hsq : r * r ≤ p := Nat.sqrt_le p
  refine ⟨hr2, ?_⟩
  by_cases hr3 : r = 2
  · omega
  · have := Nat.mul_le_mul_right r (by omega : 3 ≤ r); omega

/-- Planar `i`-th layer of the single-special-layer `3`-dimensional line-free construction:
`standardSquare p` for `i.val ≤ p - 3`, `Finset.univ \ diagonalGridBlockingFinset p (p - √p)` for
`i.val = p - 2`, and `[p - r, p - 2] × {0, r, ..., sr}` for `i.val = p - 1`. -/
noncomputable def earlierLayer (p : ℕ) [NeZero p] (i : ZMod p) : Finset (Fin 2 → ZMod p) :=
  if i.val ≤ p - 3 then standardSquare p
  else if i.val ≤ p - 2 then Finset.univ \ diagonalGridBlockingFinset p (p - Nat.sqrt p)
  else planarProd (zmodInterval p (p - Nat.sqrt p) (p - 2))
    (zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p))

/-- Definitional unfolding of `Papers.arxiv_2605_23437.earlierLayer`. -/
theorem earlierLayer_def (p : ℕ) [NeZero p] (i : ZMod p) :
    earlierLayer p i =
      if i.val ≤ p - 3 then standardSquare p
      else if i.val ≤ p - 2 then Finset.univ \ diagonalGridBlockingFinset p (p - Nat.sqrt p)
      else planarProd (zmodInterval p (p - Nat.sqrt p) (p - 2))
        (zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p)) := by rfl

/-- For `i.val ≤ p - 3`, `earlierLayer p i` equals `standardSquare p`. -/
theorem earlierLayer_of_le {p : ℕ} [NeZero p] {i : ZMod p} (hi : i.val ≤ p - 3) :
    earlierLayer p i = standardSquare p := by
  rw [earlierLayer_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- For `3 ≤ p`, layer `p - 2` of `earlierLayer p` is the complement of
`diagonalGridBlockingFinset p (p - Nat.sqrt p)`. -/
theorem earlierLayer_sub_two {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    earlierLayer p ((p - 2 : ℕ) : ZMod p) =
      Finset.univ \ diagonalGridBlockingFinset p (p - Nat.sqrt p) := by
  have hval : (((p - 2 : ℕ) : ZMod p)).val = p - 2 := ZMod.val_natCast_of_lt (by omega)
  rw [earlierLayer_def, hval, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (le_refl (p - 2)) h]

/-- For `3 ≤ p`, layer `p - 1` of `earlierLayer p` is `[p - r, p - 2] × {0, r, ..., sr}`. -/
theorem earlierLayer_sub_one {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    earlierLayer p ((p - 1 : ℕ) : ZMod p) =
      planarProd (zmodInterval p (p - Nat.sqrt p) (p - 2))
        (zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p)) := by
  have hval : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := ZMod.val_natCast_of_lt (by omega)
  rw [earlierLayer_def, hval, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private theorem earlierLayer_top_subset_standardSquare {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    planarProd (zmodInterval p (p - Nat.sqrt p) (p - 2))
        (zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p)) ⊆ standardSquare p := by
  intro x hx; rw [mem_planarProd_iff] at hx; rw [mem_standardSquare_iff_zmodInterval hp]
  intro j; fin_cases j
  · exact zmodInterval_mono (Nat.zero_le _) le_rfl hx.1
  · change x 1 ∈ zmodInterval p 0 (p - 2)
    rcases mem_zmodStepSet_iff.mp hx.2 with ⟨c, hc, hcx⟩
    rw [← hcx]; exact natCast_mem_zmodInterval (Nat.zero_le _)
      ((Nat.mul_le_mul_right _ hc).trans (Nat.div_mul_le_self (p - 2) _))

private theorem isLineFree_earlierLayer {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (i : ZMod p) :
    IsLineFree (ZMod p) (earlierLayer p i : Set (Fin 2 → ZMod p)) := by
  rw [earlierLayer_def]; split_ifs with h1 h2
  · exact isLineFree_standardSquare p
  · have hcoe :
        ((Finset.univ \ diagonalGridBlockingFinset p (p - Nat.sqrt p) :
            Finset (Fin 2 → ZMod p)) : Set (Fin 2 → ZMod p)) =
          (diagonalGridBlockingFinset p (p - Nat.sqrt p) : Set (Fin 2 → ZMod p))ᶜ := by ext x; simp
    rw [hcoe, ← isBlockingSet_one_fin_two_iff_isLineFree_compl]
    exact isBlockingSet_diagonalGridBlockingFinset le_rfl
  · exact (isLineFree_standardSquare p).anti
      (Finset.coe_subset.mpr (earlierLayer_top_subset_standardSquare (by omega)))

/-- The `3`-dimensional single-special-layer line-free set in `Fin 3 → ZMod p` whose `i`-th layer
is `earlierLayer p i`. -/
noncomputable def earlierLineFreeSet (p : ℕ) [NeZero p] : Finset (Fin 3 → ZMod p) :=
  Finset.univ.filter fun v ↦ ![v 1, v 2] ∈ earlierLayer p (v 0)

/-- Definitional unfolding of `Papers.arxiv_2605_23437.earlierLineFreeSet`. -/
theorem earlierLineFreeSet_def (p : ℕ) [NeZero p] :
    earlierLineFreeSet p = Finset.univ.filter fun v ↦ ![v 1, v 2] ∈ earlierLayer p (v 0) := by rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.earlierLineFreeSet`. -/
@[simp, grind =]
theorem mem_earlierLineFreeSet_iff {p : ℕ} [NeZero p] {v : Fin 3 → ZMod p} :
    v ∈ earlierLineFreeSet p ↔ ![v 1, v 2] ∈ earlierLayer p (v 0) := by
  simp [earlierLineFreeSet_def]

private theorem hit_neg_one_at_sub_two {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {u₀ m : ZMod p}
    (hu₀ : u₀ ≠ -1) (hm : m ≠ 0)
    (havoid : ∀ x : ZMod p, x.val ≤ p - 3 → u₀ + (x + 1) * m ≠ -1) :
    u₀ + (((p - 2 : ℕ) : ZMod p) + 1) * m = -1 := by
  let xstar : ZMod p := (-1 - u₀) * m⁻¹ - 1
  have hxstar_hit : u₀ + (xstar + 1) * m = -1 := by
    dsimp [xstar]; rw [sub_add_cancel, mul_assoc, inv_mul_cancel₀ hm, mul_one, add_sub_cancel]
  have hxstar_ne : xstar ≠ -1 := fun hneg ↦ hu₀ (by
    have h := hxstar_hit; rwa [hneg, neg_add_cancel, zero_mul, add_zero] at h)
  have hp1_eq : ((p - 1 : ℕ) : ZMod p) = -1 := natCast_pred_eq_neg_one' (by omega)
  have hxstar_val_ne : xstar.val ≠ p - 1 := fun hv ↦ hxstar_ne <|
    hp1_eq ▸ ZMod.val_injective p (hv.trans (ZMod.val_natCast_of_lt (by omega)).symm)
  have hxstar_not_le : ¬ xstar.val ≤ p - 3 := fun hle ↦ havoid xstar hle hxstar_hit
  have hxstar_lt : xstar.val < p := xstar.val_lt
  have hxstar_eq : xstar = ((p - 2 : ℕ) : ZMod p) :=
    ZMod.val_injective p ((by omega : xstar.val = p - 2).trans
      (ZMod.val_natCast_of_lt (by omega)).symm)
  rwa [← hxstar_eq]

/-- For every prime `p ≥ 5`, `earlierLineFreeSet p` is line-free in `Fin 3 → ZMod p`. -/
theorem isLineFree_earlierLineFreeSet {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    IsLineFree (ZMod p) (earlierLineFreeSet p : Set (Fin 3 → ZMod p)) := by
  rw [isLineFree_iff]; intro L hL hsub
  obtain ⟨a, v, hv, rfl⟩ := hL.exists_eq_affineLineParam
  have hmem : ∀ t : ZMod p, ![a 1 + t * v 1, a 2 + t * v 2] ∈ earlierLayer p (a 0 + t * v 0) :=
    fun t ↦ by
      simpa [mem_earlierLineFreeSet_iff] using
        Finset.mem_coe.mp (hsub (add_smul_mem_affineLineParam a v t))
  by_cases hv0 : v 0 = 0
  · have hv12 : (![v 1, v 2] : Fin 2 → ZMod p) ≠ 0 := fun h0 ↦ hv <| by
      ext j; fin_cases j <;> [exact hv0; exact congrFun h0 0; exact congrFun h0 1]
    refine isLineFree_earlierLayer hp (a 0)
      (affineLineParam (ZMod p) ![a 1, a 2] ![v 1, v 2]) (isAffineLine_affineLineParam hv12) ?_
    intro u hu; rw [SetLike.mem_coe, mem_affineLineParam_iff] at hu; rcases hu with ⟨t, rfl⟩
    have hmt := hmem t; rw [hv0, mul_zero, add_zero] at hmt
    have hvec : (![a 1, a 2] + t • ![v 1, v 2] : Fin 2 → ZMod p) =
        ![a 1 + t * v 1, a 2 + t * v 2] := by ext j; fin_cases j <;> simp
    rw [Finset.mem_coe, hvec]; exact hmt
  · obtain ⟨hr2, hr_le⟩ := two_le_sqrt_and_le_sub_three hp
    set r := Nat.sqrt p; set s := (p - 2) / r
    let t₀ : ZMod p := (-1 - a 0) * (v 0)⁻¹
    let P₀ : Fin 3 → ZMod p := a + t₀ • v; let w : Fin 3 → ZMod p := (v 0)⁻¹ • v
    have hline : ∀ x : ZMod p,
        ![P₀ 1 + (x + 1) * w 1, P₀ 2 + (x + 1) * w 2] ∈ earlierLayer p x := fun x ↦ by
      let t : ZMod p := t₀ + (x + 1) * (v 0)⁻¹
      have ht0 : a 0 + t * v 0 = x := by
        dsimp [t, t₀]
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hv0, mul_one, mul_assoc, inv_mul_cancel₀ hv0,
          mul_one]; ring
      have ht1 : a 1 + t * v 1 = P₀ 1 + (x + 1) * w 1 := by dsimp [t, P₀, w]; ring
      have ht2 : a 2 + t * v 2 = P₀ 2 + (x + 1) * w 2 := by dsimp [t, P₀, w]; ring
      simpa [ht0, ht1, ht2] using hmem t
    have hp1_eq : ((p - 1 : ℕ) : ZMod p) = -1 := natCast_pred_eq_neg_one' (by omega)
    have htop : ![P₀ 1, P₀ 2] ∈
        planarProd (zmodInterval p (p - r) (p - 2)) (zmodStepSet p r s) := by
      have hx1 := hline (-1)
      rwa [neg_add_cancel, zero_mul, zero_mul, add_zero, add_zero, ← hp1_eq,
        earlierLayer_sub_one (by omega)] at hx1
    have htop_sq := mem_standardSquare_iff.mp
      (earlierLayer_top_subset_standardSquare (by omega) htop)
    have hj_ne : P₀ 1 ≠ -1 := htop_sq 0
    have hk_ne : P₀ 2 ≠ -1 := htop_sq 1
    rw [mem_planarProd_iff] at htop
    have havoid : ∀ x : ZMod p, x.val ≤ p - 3 →
        P₀ 1 + (x + 1) * w 1 ≠ -1 ∧ P₀ 2 + (x + 1) * w 2 ≠ -1 := fun x hx ↦ by
      have hx_mem := hline x
      rw [earlierLayer_of_le hx, mem_standardSquare_iff] at hx_mem
      exact ⟨hx_mem 0, hx_mem 1⟩
    let x₂ : ZMod p := ((p - 2 : ℕ) : ZMod p)
    let y₂ : ZMod p := P₀ 1 + (x₂ + 1) * w 1; let z₂ : ZMod p := P₀ 2 + (x₂ + 1) * w 2
    have hx₂_mem : ![y₂, z₂] ∈ Finset.univ \ diagonalGridBlockingFinset p (p - r) := by
      simpa [x₂, y₂, z₂, earlierLayer_sub_two (by omega : 3 ≤ p)] using hline x₂
    have hy₂_int : y₂ ∈ zmodInterval p (p - r) (p - r + r - 1) := by
      rw [show p - r + r - 1 = p - 1 by omega]
      by_cases hw1 : w 1 = 0
      · simpa [y₂, hw1] using zmodInterval_mono le_rfl (by omega) htop.1
      · dsimp [y₂, x₂]
        rw [hit_neg_one_at_sub_two hp hj_ne hw1 fun x hx ↦ (havoid x hx).1, ← hp1_eq]
        exact natCast_mem_zmodInterval (by omega) le_rfl
    have hz₂_grid : z₂ = ((p - 1 : ℕ) : ZMod p) ∨ z₂ ∈ zmodStepSet p r s := by
      by_cases hw2 : w 2 = 0
      · exact Or.inr (by simpa [z₂, hw2] using htop.2)
      · exact Or.inl ((hit_neg_one_at_sub_two hp hk_ne hw2
          fun x hx ↦ (havoid x hx).2).trans hp1_eq.symm)
    exact (Finset.mem_sdiff.mp hx₂_mem).2
      (mem_diagonalGridBlockingFinset_iff.mpr (Or.inr ⟨hy₂_int, hz₂_grid⟩))

/-- For every prime `p ≥ 5`, `earlierLineFreeSet p` contains no nontrivial `p`-term arithmetic
progression in `Fin 3 → ZMod p`. -/
theorem isAPFree_earlierLineFreeSet {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    IsAPFree p (earlierLineFreeSet p : Set (Fin 3 → ZMod p)) :=
  isAPFree_prime_iff_isLineFree.mpr (isLineFree_earlierLineFreeSet hp)

private theorem card_earlierLineFreeSet_eq_sum (p : ℕ) [NeZero p] :
    (earlierLineFreeSet p).card = ∑ i : ZMod p, (earlierLayer p i).card := by
  let f : (Σ _ : ZMod p, Fin 2 → ZMod p) → (Fin 3 → ZMod p) := fun q ↦ ![q.1, q.2 0, q.2 1]
  have hf_inj : Function.Injective f := fun ⟨i₁, yz₁⟩ ⟨i₂, yz₂⟩ heq ↦ by
    have hi : i₁ = i₂ := congrFun heq 0
    subst hi; congr 1; ext j; fin_cases j <;> [exact congrFun heq 1; exact congrFun heq 2]
  have himg : ((Finset.univ : Finset (ZMod p)).sigma (earlierLayer p)).image f =
      earlierLineFreeSet p := by
    ext v; simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and,
      mem_earlierLineFreeSet_iff, f]
    refine ⟨?_, fun hv ↦ ⟨⟨v 0, ![v 1, v 2]⟩, hv, by ext j; fin_cases j <;> rfl⟩⟩
    rintro ⟨⟨i, yz⟩, hyz, rfl⟩
    have hyz_eq : (![yz 0, yz 1] : Fin 2 → ZMod p) = yz := by ext j; fin_cases j <;> rfl
    simpa [hyz_eq] using hyz
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_sigma]

private theorem sum_zmod_eq_sum_range {p : ℕ} [NeZero p] (g : ZMod p → ℕ) :
    ∑ i : ZMod p, g i = ∑ m ∈ Finset.range p, g (m : ZMod p) := by
  have huniv : (Finset.univ : Finset (ZMod p)) =
      (Finset.range p).image (Nat.cast : ℕ → ZMod p) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
    exact ⟨x.val, x.val_lt, ZMod.natCast_zmod_val x⟩
  rw [huniv, Finset.sum_image]; intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
  exact (ZMod.val_natCast_of_lt hm₁).symm.trans
    ((congrArg ZMod.val heq).trans (ZMod.val_natCast_of_lt hm₂))

private theorem card_earlierLineFreeSet_nat_identity {p : ℕ} [NeZero p] (hp : 5 ≤ p) :
    (earlierLineFreeSet p).card + Nat.sqrt p + (p - 2) / Nat.sqrt p + 2 =
      (p - 1) ^ 3 + p +
        (planarMainDiag p ∩ planarProd (zmodInterval p (p - Nat.sqrt p) (p - 1))
          (insert ((p - 1 : ℕ) : ZMod p)
            (zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p)))).card := by
  obtain ⟨hr2, hr_le⟩ := two_le_sqrt_and_le_sub_three hp
  set r := Nat.sqrt p; set s := (p - 2) / r; set D := planarMainDiag p
  set G := planarProd (zmodInterval p (p - r) (p - 1))
    (insert ((p - 1 : ℕ) : ZMod p) (zmodStepSet p r s))
  have hsr_le : s * r ≤ p - 2 := Nat.div_mul_le_self (p - 2) r
  have hrange : Finset.range p = Finset.range (p - 2 + 1 + 1) := congrArg Finset.range (by omega)
  have hsum : (earlierLineFreeSet p).card =
      (p - 2) * (p - 1) ^ 2 + (Finset.univ \ (D ∪ G)).card + (r - 1) * (s + 1) := by
    rw [card_earlierLineFreeSet_eq_sum, sum_zmod_eq_sum_range, hrange,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ m ∈ Finset.range (p - 2), (earlierLayer p (m : ZMod p)).card =
        (p - 2) * (p - 1) ^ 2 := by
      have hterm : ∀ m ∈ Finset.range (p - 2),
          (earlierLayer p (m : ZMod p)).card = (p - 1) ^ 2 := fun m hm ↦ by
        rw [Finset.mem_range] at hm
        have hval : ((m : ZMod p)).val = m := ZMod.val_natCast_of_lt (by omega)
        rw [earlierLayer_of_le (by omega), card_standardSquare]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hDG_eq : diagonalGridBlockingFinset p (p - r) = D ∪ G := by
      rw [diagonalGridBlockingFinset_def]
      simp only [r, s, D, G, show p - r + r - 1 = p - 1 by omega]
    rw [hlow, earlierLayer_sub_two (by omega), show p - 2 + 1 = p - 1 by omega,
      earlierLayer_sub_one (by omega), hDG_eq, card_planarProd, card_zmodInterval (by omega),
      card_zmodStepSet (by omega) ((Nat.div_mul_le_self _ _).trans_lt (by omega)),
      show p - 2 + 1 - (p - r) = r - 1 by omega]
  have hG_card : G.card = r * (s + 2) := by
    dsimp [G]; rw [card_planarProd, card_zmodInterval (by omega),
      Finset.card_insert_of_notMem (notMem_zmodStepSet_pred (by omega)),
      card_zmodStepSet (by omega) (by omega), show p - 1 + 1 - (p - r) = r by omega]
  have hunion_inter : (D ∪ G).card + (D ∩ G).card = p + r * (s + 2) := by
    rw [Finset.card_union_add_card_inter, card_planarMainDiag, hG_card]
  have hsdiff : (Finset.univ \ (D ∪ G)).card + (D ∪ G).card = p ^ 2 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 5 := ⟨p - 5, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hpoly :
      (m + 5 - 2) * (m + 5 - 1) ^ 2 + (m + 5) ^ 2 + (r - 1) * (s + 1) + r + s + 2 =
        (m + 5 - 1) ^ 3 + 2 * (m + 5) + r * (s + 2) := by
    rw [show m + 5 - 2 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega,
      show r - 1 = r' + 1 by omega, hr']; ring
  omega

private theorem step_mul_le_pred_add_inter_mul {p : ℕ} [NeZero p] (hp : 5 ≤ p) :
    ((p - 2) / Nat.sqrt p + 2) * Nat.sqrt p ≤
      (p - 1) +
        (planarMainDiag p ∩ planarProd (zmodInterval p (p - Nat.sqrt p) (p - 1))
          (insert ((p - 1 : ℕ) : ZMod p)
            (zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p)))).card * Nat.sqrt p := by
  obtain ⟨hr2, hr_le⟩ := two_le_sqrt_and_le_sub_three hp
  set r := Nat.sqrt p; set s := (p - 2) / r; set D := planarMainDiag p
  set G := planarProd (zmodInterval p (p - r) (p - 1))
    (insert ((p - 1 : ℕ) : ZMod p) (zmodStepSet p r s))
  have hsr_le : s * r ≤ p - 2 := Nat.div_mul_le_self (p - 2) r
  let pt₁ : Fin 2 → ZMod p := ![((p - 1 : ℕ) : ZMod p), ((p - 1 : ℕ) : ZMod p)]
  have hpt₁ : pt₁ ∈ D ∩ G := by
    rw [Finset.mem_inter, mem_planarMainDiag_iff, mem_planarProd_iff, Finset.mem_insert]
    exact ⟨rfl, natCast_mem_zmodInterval (by omega) le_rfl, Or.inl rfl⟩
  by_cases hdvd : r ∣ p - 1
  · rcases hdvd with ⟨k, hk⟩
    have hk_eq : p - 1 = k * r := by rw [hk, mul_comm]
    have hs_lt_k : s < k := by by_contra! hle; have := Nat.mul_le_mul_right r hle; omega
    have hs1_le : (s + 1) * r ≤ p - 1 := by
      rw [hk_eq]; exact Nat.mul_le_mul_right r (Nat.succ_le_of_lt hs_lt_k)
    have hcard1 : 1 ≤ (D ∩ G).card := Finset.card_pos.mpr ⟨pt₁, hpt₁⟩
    calc
      (s + 2) * r = (s + 1) * r + 1 * r := by ring
      _ ≤ (p - 1) + (D ∩ G).card * r := Nat.add_le_add hs1_le (Nat.mul_le_mul_right r hcard1)
  · let q₁ : ℕ := (p - 1) / r; let rem : ℕ := (p - 1) % r
    have hrem_ne : rem ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : rem < r := Nat.mod_lt (p - 1) (by omega)
    have hdiv : r * q₁ + rem = p - 1 := Nat.div_add_mod (p - 1) r
    let m : ℕ := q₁ * r
    have hm_bounds : p - r ≤ m ∧ m ≤ p - 2 := by have := mul_comm q₁ r; omega
    have hq₁_le : q₁ ≤ s :=
      (Nat.mul_div_cancel q₁ (by omega : 0 < r)) ▸ Nat.div_le_div_right hm_bounds.2
    let pt₂ : Fin 2 → ZMod p := ![(m : ZMod p), (m : ZMod p)]
    have hpt₂ : pt₂ ∈ D ∩ G := by
      rw [Finset.mem_inter, mem_planarMainDiag_iff, mem_planarProd_iff, Finset.mem_insert]
      exact ⟨rfl, natCast_mem_zmodInterval hm_bounds.1 (by omega),
        Or.inr (natCast_mul_mem_zmodStepSet hq₁_le)⟩
    have hne : pt₁ ≠ pt₂ := fun heq ↦ by
      have h0 : (((p - 1 : ℕ) : ZMod p)).val = ((m : ZMod p)).val :=
        congrArg ZMod.val (congrFun heq 0)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h0; omega
    have hcard2 : 2 ≤ (D ∩ G).card := Finset.one_lt_card.mpr ⟨pt₁, hpt₁, pt₂, hpt₂, hne⟩
    calc
      (s + 2) * r = s * r + 2 * r := by ring
      _ ≤ (p - 1) + (D ∩ G).card * r := Nat.add_le_add (by omega) (Nat.mul_le_mul_right r hcard2)

/-- For every integer `p ≥ 5` with `[NeZero p]`, `(earlierLineFreeSet p).card` satisfies
`(p - 1)^3 + p - 2√p ≤ (earlierLineFreeSet p).card`. -/
theorem card_earlierLineFreeSet_ge (p : ℕ) [NeZero p] (hp : 5 ≤ p) :
    ((p : ℝ) - 1) ^ 3 + (p : ℝ) - 2 * Real.sqrt (p : ℝ) ≤ ((earlierLineFreeSet p).card : ℝ) := by
  have hid := card_earlierLineFreeSet_nat_identity hp
  have hstep := step_mul_le_pred_add_inter_mul hp
  obtain ⟨hr2, _⟩ := two_le_sqrt_and_le_sub_three hp
  set r := Nat.sqrt p; set s := (p - 2) / r
  set I := (planarMainDiag p ∩ planarProd (zmodInterval p (p - r) (p - 1))
    (insert ((p - 1 : ℕ) : ZMod p) (zmodStepSet p r s))).card
  have hnat_bound :
      ((p - 1) ^ 3 + p) * r ≤ (earlierLineFreeSet p).card * r + r ^ 2 + (p - 1) := by
    have hmul_id : ((earlierLineFreeSet p).card + r + s + 2) * r = ((p - 1) ^ 3 + p + I) * r :=
      congrArg (· * r) hid
    have hexp1 : ((earlierLineFreeSet p).card + r + s + 2) * r =
        (earlierLineFreeSet p).card * r + r ^ 2 + (s + 2) * r := by ring
    have hexp2 : ((p - 1) ^ 3 + p + I) * r = ((p - 1) ^ 3 + p) * r + I * r := by ring
    omega
  have hcast :
      (((p : ℝ) - 1) ^ 3 + (p : ℝ)) * (r : ℝ) ≤
        ((earlierLineFreeSet p).card : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 + ((p : ℝ) - 1) := by
    have h1 : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hcastN : ((((p - 1) ^ 3 + p) * r : ℕ) : ℝ) ≤
        (((earlierLineFreeSet p).card * r + r ^ 2 + (p - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_bound
    push_cast [h1] at hcastN; exact hcastN
  have hlt_succ : (p : ℝ) < ((r : ℝ) + 1) * ((r : ℝ) + 1) := by exact_mod_cast Nat.lt_succ_sqrt p
  have hsqrt_lt : Real.sqrt (p : ℝ) < (r : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1),
      Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg p)]; nlinarith
  have hr_le_sqrt : (r : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg p)]
    have hsq_real : (r : ℝ) * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sqrt_le p
    nlinarith
  have hsq_p : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hquad : (r : ℝ) ^ 2 + ((p : ℝ) - 1) < 2 * (r : ℝ) * Real.sqrt (p : ℝ) := by nlinarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  nlinarith

/-- For all primes `p ≥ 5`, `(p - 1)^3 + p - 2√p ≤ maxAPFreeCard p 3 (ZMod p)`. -/
theorem earlier_lower_bound (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ((p : ℝ) - 1) ^ 3 + (p : ℝ) - 2 * Real.sqrt (p : ℝ) ≤ (maxAPFreeCard p 3 (ZMod p) : ℝ) := by
  refine (card_earlierLineFreeSet_ge p hp).trans ?_
  exact_mod_cast (isAPFree_earlierLineFreeSet hp).card_le_maxAPFreeCard

/-- Expanded polynomial form of the single-special-layer lower bound: for all primes `p ≥ 5`,
`p^3 - 3p^2 + 4p - 2√p - 1 ≤ maxAPFreeCard p 3 (ZMod p)`. -/
theorem earlier_lower_bound_expanded (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) - 2 * Real.sqrt (p : ℝ) - 1 ≤
      (maxAPFreeCard p 3 (ZMod p) : ℝ) := by
  have h := earlier_lower_bound p hp
  linarith [show ((p : ℝ) - 1) ^ 3 + (p : ℝ) - 2 * Real.sqrt (p : ℝ) =
    (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 4 * (p : ℝ) - 2 * Real.sqrt (p : ℝ) - 1 by ring]

end EarlierConstructionAndLowerBound

/-! ### 3. Plane-incidence upper bound in `(ZMod p)^3` and concrete `p = 5` witnesses -/

section UpperBoundAndWitnesses

/-- Plane-incidence upper bound on `maxAPFreeCard p 3 (ZMod p)`: for all primes `p ≥ 3`,
`maxAPFreeCard p 3 (ZMod p) ≤ p^3 - 2p^2 - (√2 - 1)p + 2`. -/
theorem earlier_upper_bound (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (maxAPFreeCard p 3 (ZMod p) : ℝ) ≤
      (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - (Real.sqrt 2 - 1) * (p : ℝ) + 2 :=
  maxAPFreeCard_prime_three_le p hp

/-- For all primes `p ≥ 3`, the plane-incidence bound `p^3 - 2p^2 - (√2 - 1)p + 2` strictly
improves upon Sziklai's bound `p^3 - 2p^2 + 1` (hence `maxAPFreeCard p 3 (ZMod p) ≤ p^3 - 2p^2`). -/
theorem earlier_upper_bound_lt_sziklai (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - (Real.sqrt 2 - 1) * (p : ℝ) + 2 <
        (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 + 1 ∧
      maxAPFreeCard p 3 (ZMod p) ≤ p ^ 3 - 2 * p ^ 2 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt : (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - (Real.sqrt 2 - 1) * (p : ℝ) + 2 <
      (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 + 1 := by nlinarith
  refine ⟨hlt, ?_⟩
  have hup := (earlier_upper_bound p hp).trans_lt hlt
  have hsub : 2 * p ^ 2 ≤ p ^ 3 := by nlinarith
  have hcast : ((maxAPFreeCard p 3 (ZMod p) : ℝ)) < ((p ^ 3 - 2 * p ^ 2 + 1 : ℕ) : ℝ) := by
    rwa [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow, Nat.cast_one]
  have hltN : maxAPFreeCard p 3 (ZMod p) < p ^ 3 - 2 * p ^ 2 + 1 := Nat.cast_lt.mp hcast
  omega

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity witness at `p = 5`: the single-special-layer lower bound applies to
`ZMod 5` and forces `65 ≤ maxAPFreeCard 5 3 (ZMod 5)`, strictly exceeding `(5 - 1)^3 = 64`. -/
theorem earlier_lower_bound_five :
    ((5 : ℝ) - 1) ^ 3 + (5 : ℝ) - 2 * Real.sqrt (5 : ℝ) ≤
        (maxAPFreeCard 5 3 (ZMod 5) : ℝ) ∧
      65 ≤ maxAPFreeCard 5 3 (ZMod 5) := by
  have hlow := earlier_lower_bound 5 (by decide)
  refine ⟨hlow, ?_⟩
  have hsqrt5 : 2 * Real.sqrt (5 : ℝ) < 5 := by
    have h1 : 2 * Real.sqrt (5 : ℝ) = Real.sqrt 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h1]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgt64 : (64 : ℝ) < (maxAPFreeCard 5 3 (ZMod 5) : ℝ) := by norm_num at hlow; linarith
  have hgt64N : 64 < maxAPFreeCard 5 3 (ZMod 5) := by exact_mod_cast hgt64
  omega

/-- Joint `p = 5` non-vacuity check combining both the single-special-layer lower bound and the
plane-incidence upper bound: `65 ≤ maxAPFreeCard 5 3 (ZMod 5) ∧ maxAPFreeCard 5 3 (ZMod 5) ≤ 74`. -/
theorem earlier_bounds_five :
    65 ≤ maxAPFreeCard 5 3 (ZMod 5) ∧ maxAPFreeCard 5 3 (ZMod 5) ≤ 74 := by
  refine ⟨earlier_lower_bound_five.2, ?_⟩
  have hup := earlier_upper_bound 5 (by decide)
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt75 : (maxAPFreeCard 5 3 (ZMod 5) : ℝ) < 75 := by norm_num at hup; linarith
  have hlt75N : maxAPFreeCard 5 3 (ZMod 5) < 75 := by exact_mod_cast hlt75
  omega

end UpperBoundAndWitnesses

end Papers.arxiv_2605_23437
