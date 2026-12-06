module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dyachenko, "Algebraic Proof of
   Completeness of a Positional Numeral System in the Normalized Mersenne Basis",
   arXiv:2609.25091 (v1), https://arxiv.org/abs/2609.25091. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25091.Existence
public import Papers.arxiv_2609_25091.Uniqueness

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Chain
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Splitting Cascade Dynamics, Completeness Synthesis, and Spectral Equivalence

This module formalizes under standard Lean axioms the headline completeness and absolute
uniqueness theorems for the normalized Mersenne numeral system, the Lyapunov convergence analysis
of the local mass-splitting cascade, the carry-split completion confluent to the canonical form,
and the descending algebraic transformation from spectral to canonical representations from
Section 5.4, Section 6, and Appendix C of E. Dyachenko, *Algebraic Proof of Completeness of a
Positional Numeral System in the Normalized Mersenne Basis* (`arXiv:2609.25091v1`).

## Main declarations

* `Papers.arxiv_2609_25091.existsUnique_isCanonicalFinsupp`,
  `Papers.arxiv_2609_25091.isCanonicalFinsupp_iff_eq_greedyFinsupp`,
  `Papers.arxiv_2609_25091.len_eq_greedyLen_and_digits_eq_greedyDigits`,
  `Papers.arxiv_2609_25091.digits_eq_greedyDigits_of_isCanonicalForm`,
  `Papers.arxiv_2609_25091.canonicalFinsuppEquiv`: synthesis of existence and uniqueness into
  `∃!` characterization, identification of every canonical decomposition with the greedy expansion,
  and the bijection between `ℕ` and canonical `Finsupp` digit sequences.
* `Papers.arxiv_2609_25091.linearPotentialSum`, `Papers.arxiv_2609_25091.linearPotential`,
  `Papers.arxiv_2609_25091.linearPotentialNat`,
  `Papers.arxiv_2609_25091.quadraticPotentialSum`, `Papers.arxiv_2609_25091.quadraticPotential`,
  `Papers.arxiv_2609_25091.quadraticPotentialNat`: linear ($P_1 = \sum_{k=1}^N c_k k$) and
  quadratic ($P_2 = \sum_{k=1}^N c_k k^2$) Lyapunov weight potentials.
* `Papers.arxiv_2609_25091.localSplitAt`, `Papers.arxiv_2609_25091.LocalSplitStep`,
  `Papers.arxiv_2609_25091.RegularSplitStep`,
  `Papers.arxiv_2609_25091.evalFinsupp_localSplitAt`,
  `Papers.arxiv_2609_25091.linearPotential_localSplitAt`,
  `Papers.arxiv_2609_25091.quadraticPotential_localSplitAt`,
  `Papers.arxiv_2609_25091.wellFounded_flip_localSplitStep`,
  `Papers.arxiv_2609_25091.wellFounded_flip_regularSplitStep`,
  `Papers.arxiv_2609_25091.localSplitChain_len_le`,
  `Papers.arxiv_2609_25091.exists_localSplitStar_alphabet_le_two`: local splitting transaction
  $3 M_k \to M_{k+1} + 2 M_{k-1}$ (and boundary $3 M_1 \to M_2$), exact drops $\Delta P_1 = -1$ and
  $\Delta P_2 = 3 - 2 k \le -1$, well-foundedness, step bound, and reduction to $\{0, 1, 2\}$.
* `Papers.arxiv_2609_25091.errata_localSplit_not_canonical_five`,
  `Papers.arxiv_2609_25091.two_mul_mersenneNorm_add_eq`,
  `Papers.arxiv_2609_25091.carrySplitAt`, `Papers.arxiv_2609_25091.CarrySplitStep`,
  `Papers.arxiv_2609_25091.wellFounded_flip_carrySplitStep`,
  `Papers.arxiv_2609_25091.isCanonicalFinsupp_iff_carrySplitNormal`,
  `Papers.arxiv_2609_25091.exists_carrySplitStar_isCanonicalFinsupp`: witness at $x = 5$
  showing `LocalSplitStep` normal forms need not be canonical, and generalized carry-split cascade
  $2 M_m + M_j \to M_{m+1} + 2 M_{j-1}$ ($1 \le j \le m$) confluent to `greedyFinsupp x`.
* `Papers.arxiv_2609_25091.reverseSplitSignedAt`,
  `Papers.arxiv_2609_25091.evalSignedSum_reverseSplitSignedAt`,
  `Papers.arxiv_2609_25091.appendixC_cascade_seven`,
  `Papers.arxiv_2609_25091.evalSignedSum_spectralCoeff_eq_evalFinsupp_greedyFinsupp`: reverse
  splitting on signed basis sums, six-step cascade on $x = 7$, and general spectral-canonical
  evaluation equivalence.

## Source correspondence

* Abstract, Section 1, Theorems 4.2 and 5.1, and Section 6
  (`dyachenko_norm_mersenn_eng.tex:384-391`):
  `existsUnique_isCanonicalFinsupp`, `eq_greedyFinsupp_of_isCanonicalFinsupp`,
  `isCanonicalFinsupp_iff_eq_greedyFinsupp`, `len_eq_greedyLen_and_digits_eq_greedyDigits`,
  `digits_eq_greedyDigits_of_isCanonicalForm`, and `canonicalFinsuppEquiv`.
* Section 5.4, Variant 1 (lines 359–368, Equations (35)–(36), $P_1 = \sum_{k=1}^N c_k k$ and
  $\Delta P_1 = -1$): `linearPotentialSum`, `linearPotential`, `linearPotentialNat`,
  `linearPotential_localSplitAt`, `linearPotentialNat_localSplitAt`,
  `wellFounded_flip_localSplitStep`, `localSplitChain_len_le`, and
  `exists_localSplitStar_alphabet_le_two`.
* Section 5.4, Variant 2 (lines 370–380, Equations (37)–(38), $P_2 = \sum_{k=1}^N c_k k^2$ and
  $\Delta P_2 = 3 - 2 k \le -1$ for $k \ge 2$): `quadraticPotentialSum`, `quadraticPotential`,
  `quadraticPotentialNat`, `quadraticPotential_localSplitAt`,
  `quadraticPotential_localSplitAt_le_neg_one`, and `wellFounded_flip_regularSplitStep`.
* Appendix C (`dyachenko_norm_mersenn_eng.tex:538-565`, Equation (39)): `reverseSplitSignedAt`,
  `evalSignedSum_reverseSplitSignedAt`, `appendixC_cascade_seven`,
  `evalSignedSum_spectralCoeff_seven_eq`, `evalFinsupp_greedyFinsupp_seven_eq`, and
  `evalSignedSum_spectralCoeff_eq_evalFinsupp_greedyFinsupp`.
-/

public section

namespace Papers.arxiv_2609_25091

/-! ### Completeness and absolute uniqueness synthesis (Abstract, Sections 1, 4, 5, and 6) -/

/-- Every natural number `x` admits a unique canonical `Finsupp` representation in the normalized
Mersenne basis. -/
theorem existsUnique_isCanonicalFinsupp (x : ℕ) : ∃! a : ℕ →₀ ℕ, IsCanonicalFinsupp x a :=
  ⟨greedyFinsupp x, isCanonicalFinsupp_greedyFinsupp x,
    fun _ ha ↦ isCanonicalFinsupp_unique ha (isCanonicalFinsupp_greedyFinsupp x)⟩
/-- Any canonical `Finsupp` representation of `x` coincides with `greedyFinsupp x`. -/
theorem eq_greedyFinsupp_of_isCanonicalFinsupp {x : ℕ} {a : ℕ →₀ ℕ}
    (ha : IsCanonicalFinsupp x a) : a = greedyFinsupp x :=
  isCanonicalFinsupp_unique ha (isCanonicalFinsupp_greedyFinsupp x)
/-- A finitely supported sequence `a` is a canonical representation of `x` if and only if
`a = greedyFinsupp x`. -/
theorem isCanonicalFinsupp_iff_eq_greedyFinsupp {x : ℕ} {a : ℕ →₀ ℕ} :
    IsCanonicalFinsupp x a ↔ a = greedyFinsupp x :=
  ⟨eq_greedyFinsupp_of_isCanonicalFinsupp, fun h ↦ h ▸ isCanonicalFinsupp_greedyFinsupp x⟩
/-- Either `greedyLen x = 0` (when `x = 0`) or the top greedy digit at `greedyLen x` is nonzero. -/
theorem greedyLen_eq_zero_or_greedyDigits_top_ne_zero (x : ℕ) :
    greedyLen x = 0 ∨ greedyDigits x (greedyLen x) ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inl greedyLen_zero
  · exact Or.inr (greedyDigits_top_ne_zero hx)
/-- Any canonical form `(K, a)` of `x` without a spurious trailing zero at its top index `K` has
length `K = greedyLen x` and digits matching `greedyDigits x` on `1 ≤ j ≤ K`. -/
theorem len_eq_greedyLen_and_digits_eq_greedyDigits {x K : ℕ} {a : ℕ → ℕ}
    (ha : IsCanonicalForm x K a) (htop : K = 0 ∨ a K ≠ 0) :
    K = greedyLen x ∧ ∀ j ∈ Finset.Icc 1 K, a j = greedyDigits x j :=
  len_and_digits_eq_of_isCanonicalForm ha (isCanonicalForm_greedyDigits x) htop
    (greedyLen_eq_zero_or_greedyDigits_top_ne_zero x)
/-- Any canonical form `a` of `x` of length `K` padded with zeros above `K` agrees with
`greedyDigits x` at every positive index `j ≥ 1`. -/
theorem digits_eq_greedyDigits_of_isCanonicalForm {x K : ℕ} {a : ℕ → ℕ}
    (ha : IsCanonicalForm x K a) (hz : ∀ k > K, a k = 0) {j : ℕ} (hj : 1 ≤ j) :
    a j = greedyDigits x j :=
  eq_of_isCanonicalForm ha (isCanonicalForm_greedyDigits x) hz
    (fun _ hk ↦ greedyDigits_eq_zero_of_gt hk) hj
/-- Any canonical infinite sequence `a` evaluating to `x` on `1 ≤ k ≤ K` and vanishing above `K`
equals `greedyDigits x` everywhere on `ℕ`. -/
theorem eq_greedyDigits_of_isCanonicalSeq {x K : ℕ} {a : ℕ → ℕ}
    (ha : IsCanonicalSeq a) (hz : ∀ k > K, a k = 0) (hx : (x : ℚ) = evalBasisSum K a) :
    a = greedyDigits x := by
  have hform : IsCanonicalForm x K a :=
    (isCanonicalForm_iff_isCanonicalSeq (isCanonicalSeq_iff.mp ha).1 hz).mpr ⟨ha, hx⟩
  ext j; rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact (isCanonicalSeq_iff.mp ha).1.trans (greedyDigits_zero_right x).symm
  · exact digits_eq_greedyDigits_of_isCanonicalForm hform hz hj

/-- A `Finsupp` digit sequence represents at most one natural number `x`. -/
theorem eq_of_isCanonicalFinsupp_left {x y : ℕ} {a : ℕ →₀ ℕ}
    (hx : IsCanonicalFinsupp x a) (hy : IsCanonicalFinsupp y a) : x = y :=
  Nat.cast_injective
    ((isCanonicalFinsupp_iff.mp hx).2.2.2.trans (isCanonicalFinsupp_iff.mp hy).2.2.2.symm)
/-- Injectivity of the canonical decomposition map `greedyFinsupp : ℕ → (ℕ →₀ ℕ)`. -/
theorem greedyFinsupp_injective : Function.Injective greedyFinsupp := fun x y hxy ↦
  eq_of_isCanonicalFinsupp_left (isCanonicalFinsupp_greedyFinsupp x)
    (hxy ▸ isCanonicalFinsupp_greedyFinsupp y)

/-- Bijection between `ℕ` and the subtype of canonical `Finsupp` digit sequences in the normalized
Mersenne basis. -/
noncomputable def canonicalFinsuppEquiv :
    ℕ ≃ {a : ℕ →₀ ℕ // ∃ x : ℕ, IsCanonicalFinsupp x a} where
  toFun x := ⟨greedyFinsupp x, ⟨x, isCanonicalFinsupp_greedyFinsupp x⟩⟩
  invFun s := ⌊evalFinsupp s.1⌋₊
  left_inv x := by
    dsimp only
    rw [← (isCanonicalFinsupp_iff.mp (isCanonicalFinsupp_greedyFinsupp x)).2.2.2, Nat.floor_natCast]
  right_inv := fun ⟨a, ⟨x, hx⟩⟩ ↦ Subtype.ext <| by
    dsimp only
    have hfl : ⌊evalFinsupp a⌋₊ = x := by
      rw [← (isCanonicalFinsupp_iff.mp hx).2.2.2, Nat.floor_natCast]
    rw [hfl, (eq_greedyFinsupp_of_isCanonicalFinsupp hx).symm]
/-- Definitional unfolding of `canonicalFinsuppEquiv` on `x : ℕ`. -/
theorem canonicalFinsuppEquiv_def (x : ℕ) :
    canonicalFinsuppEquiv x = ⟨greedyFinsupp x, ⟨x, isCanonicalFinsupp_greedyFinsupp x⟩⟩ := by rfl
/-- Coercing `canonicalFinsuppEquiv x` to `ℕ →₀ ℕ` yields `greedyFinsupp x`. -/
@[simp, grind =] theorem coe_canonicalFinsuppEquiv_apply (x : ℕ) :
    (canonicalFinsuppEquiv x : ℕ →₀ ℕ) = greedyFinsupp x := by rfl
/-- Explicit formula for the inverse map `canonicalFinsuppEquiv.symm`. -/
theorem canonicalFinsuppEquiv_symm_apply (s : {a : ℕ →₀ ℕ // ∃ x : ℕ, IsCanonicalFinsupp x a}) :
    canonicalFinsuppEquiv.symm s = ⌊evalFinsupp (s : ℕ →₀ ℕ)⌋₊ := by rfl

/-- Specification of `canonicalFinsuppEquiv.symm`: every element `s` of the canonical subtype is
the canonical representation of `canonicalFinsuppEquiv.symm s`. -/
theorem canonicalFinsuppEquiv_symm_spec (s : {a : ℕ →₀ ℕ // ∃ x : ℕ, IsCanonicalFinsupp x a}) :
    IsCanonicalFinsupp (canonicalFinsuppEquiv.symm s) (s : ℕ →₀ ℕ) := by
  have h := congrArg Subtype.val (canonicalFinsuppEquiv.apply_symm_apply s)
  change (canonicalFinsuppEquiv (canonicalFinsuppEquiv.symm s) : ℕ →₀ ℕ) = (s : ℕ →₀ ℕ) at h
  rw [coe_canonicalFinsuppEquiv_apply] at h
  exact h ▸ isCanonicalFinsupp_greedyFinsupp (canonicalFinsuppEquiv.symm s)

/-- Characterization of `canonicalFinsuppEquiv.symm s = x` via `IsCanonicalFinsupp x`. -/
theorem canonicalFinsuppEquiv_symm_eq_iff
    {s : {a : ℕ →₀ ℕ // ∃ x : ℕ, IsCanonicalFinsupp x a}} {x : ℕ} :
    canonicalFinsuppEquiv.symm s = x ↔ IsCanonicalFinsupp x (s : ℕ →₀ ℕ) :=
  ⟨fun h ↦ h ▸ canonicalFinsuppEquiv_symm_spec s,
    fun hx ↦ eq_of_isCanonicalFinsupp_left (canonicalFinsuppEquiv_symm_spec s) hx⟩

/-! ### Linear and quadratic Lyapunov potentials (Section 5.4, Variants 1 and 2) -/

/-- Bounded linear weight potential `∑_{k=1}^N c_k * k` in `ℤ`. -/
def linearPotentialSum (N : ℕ) (c : ℕ → ℤ) : ℤ := ∑ k ∈ Finset.Icc 1 N, c k * (k : ℤ)
/-- Definitional unfolding of `linearPotentialSum`. -/
theorem linearPotentialSum_def (N : ℕ) (c : ℕ → ℤ) :
    linearPotentialSum N c = ∑ k ∈ Finset.Icc 1 N, c k * (k : ℤ) := by rfl
/-- At `N = 0`, `linearPotentialSum 0 c = 0`. -/
@[simp, grind =] theorem linearPotentialSum_zero (c : ℕ → ℤ) : linearPotentialSum 0 c = 0 := by
  rw [linearPotentialSum_def]; simp

/-- Global `ℤ`-valued linear weight potential `∑_k c_k * k` on `c : ℕ →₀ ℕ`. -/
def linearPotential (c : ℕ →₀ ℕ) : ℤ := c.sum fun k v ↦ (v : ℤ) * (k : ℤ)
/-- Definitional unfolding of `linearPotential`. -/
theorem linearPotential_def (c : ℕ →₀ ℕ) :
    linearPotential c = c.sum fun k v ↦ (v : ℤ) * (k : ℤ) := by rfl
/-- Global `ℕ`-valued linear weight potential `∑_k c_k * k` on `c : ℕ →₀ ℕ`. -/
def linearPotentialNat (c : ℕ →₀ ℕ) : ℕ := c.sum fun k v ↦ v * k
/-- Definitional unfolding of `linearPotentialNat`. -/
theorem linearPotentialNat_def (c : ℕ →₀ ℕ) :
    linearPotentialNat c = c.sum fun k v ↦ v * k := by rfl
/-- At `0`, `linearPotential 0 = 0`. -/
@[simp, grind =] theorem linearPotential_zero : linearPotential 0 = 0 := by
  rw [linearPotential_def]; simp
/-- At `0`, `linearPotentialNat 0 = 0`. -/
@[simp, grind =] theorem linearPotentialNat_zero : linearPotentialNat 0 = 0 := by
  rw [linearPotentialNat_def]; simp
/-- Linear potential of a single digit `v` at index `k` in `ℤ`. -/
@[simp, grind =] theorem linearPotential_single (k v : ℕ) :
    linearPotential (Finsupp.single k v) = (v : ℤ) * (k : ℤ) := by
  rw [linearPotential_def]; exact Finsupp.sum_single_index (by simp)
/-- Linear potential of a single digit `v` at index `k` in `ℕ`. -/
@[simp, grind =] theorem linearPotentialNat_single (k v : ℕ) :
    linearPotentialNat (Finsupp.single k v) = v * k := by
  rw [linearPotentialNat_def]; exact Finsupp.sum_single_index (by simp)
/-- Additivity of `linearPotential` on `ℕ →₀ ℕ`. -/
theorem linearPotential_add (a b : ℕ →₀ ℕ) :
    linearPotential (a + b) = linearPotential a + linearPotential b := by
  rw [linearPotential_def, linearPotential_def, linearPotential_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
/-- Additivity of `linearPotentialNat` on `ℕ →₀ ℕ`. -/
theorem linearPotentialNat_add (a b : ℕ →₀ ℕ) :
    linearPotentialNat (a + b) = linearPotentialNat a + linearPotentialNat b := by
  rw [linearPotentialNat_def, linearPotentialNat_def, linearPotentialNat_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ Nat.right_distrib _ _ _)
/-- `linearPotential c` is the integer cast of `linearPotentialNat c`. -/
theorem linearPotential_eq_natCast (c : ℕ →₀ ℕ) :
    linearPotential c = (linearPotentialNat c : ℤ) := by
  rw [linearPotential_def, linearPotentialNat_def]; push_cast; rfl
/-- Nonnegativity of `linearPotential c` for every `c : ℕ →₀ ℕ`. -/
theorem linearPotential_nonneg (c : ℕ →₀ ℕ) : 0 ≤ linearPotential c := by
  rw [linearPotential_eq_natCast]; exact Int.natCast_nonneg _

/-- Agreement between `linearPotential c` and `linearPotentialSum N` whenever `c.support` is
bounded above by `N`. -/
theorem linearPotential_eq_linearPotentialSum {N : ℕ} {c : ℕ →₀ ℕ}
    (h : ∀ k ∈ c.support, k ≤ N) :
    linearPotential c = linearPotentialSum N (fun k ↦ (c k : ℤ)) := by
  rw [linearPotential_def, linearPotentialSum_def,
    Finsupp.sum_of_support_subset c (s := Finset.Icc 0 N)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le k, h k hk⟩) _ (fun _ _ ↦ by simp)]
  have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; simp

/-- Bounded quadratic weight potential `∑_{k=1}^N c_k * k^2` in `ℤ`. -/
def quadraticPotentialSum (N : ℕ) (c : ℕ → ℤ) : ℤ := ∑ k ∈ Finset.Icc 1 N, c k * (k : ℤ) ^ 2
/-- Definitional unfolding of `quadraticPotentialSum`. -/
theorem quadraticPotentialSum_def (N : ℕ) (c : ℕ → ℤ) :
    quadraticPotentialSum N c = ∑ k ∈ Finset.Icc 1 N, c k * (k : ℤ) ^ 2 := by rfl
/-- At `N = 0`, `quadraticPotentialSum 0 c = 0`. -/
@[simp, grind =] theorem quadraticPotentialSum_zero (c : ℕ → ℤ) :
    quadraticPotentialSum 0 c = 0 := by rw [quadraticPotentialSum_def]; simp

/-- Global `ℤ`-valued quadratic weight potential `∑_k c_k * k^2` on `c : ℕ →₀ ℕ`. -/
def quadraticPotential (c : ℕ →₀ ℕ) : ℤ := c.sum fun k v ↦ (v : ℤ) * (k : ℤ) ^ 2
/-- Definitional unfolding of `quadraticPotential`. -/
theorem quadraticPotential_def (c : ℕ →₀ ℕ) :
    quadraticPotential c = c.sum fun k v ↦ (v : ℤ) * (k : ℤ) ^ 2 := by rfl
/-- Global `ℕ`-valued quadratic weight potential `∑_k c_k * k^2` on `c : ℕ →₀ ℕ`. -/
def quadraticPotentialNat (c : ℕ →₀ ℕ) : ℕ := c.sum fun k v ↦ v * k ^ 2
/-- Definitional unfolding of `quadraticPotentialNat`. -/
theorem quadraticPotentialNat_def (c : ℕ →₀ ℕ) :
    quadraticPotentialNat c = c.sum fun k v ↦ v * k ^ 2 := by rfl
/-- At `0`, `quadraticPotential 0 = 0`. -/
@[simp, grind =] theorem quadraticPotential_zero : quadraticPotential 0 = 0 := by
  rw [quadraticPotential_def]; simp
/-- At `0`, `quadraticPotentialNat 0 = 0`. -/
@[simp, grind =] theorem quadraticPotentialNat_zero : quadraticPotentialNat 0 = 0 := by
  rw [quadraticPotentialNat_def]; simp
/-- Quadratic potential of a single digit `v` at index `k` in `ℤ`. -/
@[simp, grind =] theorem quadraticPotential_single (k v : ℕ) :
    quadraticPotential (Finsupp.single k v) = (v : ℤ) * (k : ℤ) ^ 2 := by
  rw [quadraticPotential_def]; exact Finsupp.sum_single_index (by simp)
/-- Quadratic potential of a single digit `v` at index `k` in `ℕ`. -/
@[simp, grind =] theorem quadraticPotentialNat_single (k v : ℕ) :
    quadraticPotentialNat (Finsupp.single k v) = v * k ^ 2 := by
  rw [quadraticPotentialNat_def]; exact Finsupp.sum_single_index (by simp)
/-- Additivity of `quadraticPotential` on `ℕ →₀ ℕ`. -/
theorem quadraticPotential_add (a b : ℕ →₀ ℕ) :
    quadraticPotential (a + b) = quadraticPotential a + quadraticPotential b := by
  rw [quadraticPotential_def, quadraticPotential_def, quadraticPotential_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
/-- Additivity of `quadraticPotentialNat` on `ℕ →₀ ℕ`. -/
theorem quadraticPotentialNat_add (a b : ℕ →₀ ℕ) :
    quadraticPotentialNat (a + b) = quadraticPotentialNat a + quadraticPotentialNat b := by
  rw [quadraticPotentialNat_def, quadraticPotentialNat_def, quadraticPotentialNat_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ Nat.right_distrib _ _ _)
/-- `quadraticPotential c` is the integer cast of `quadraticPotentialNat c`. -/
theorem quadraticPotential_eq_natCast (c : ℕ →₀ ℕ) :
    quadraticPotential c = (quadraticPotentialNat c : ℤ) := by
  rw [quadraticPotential_def, quadraticPotentialNat_def]; push_cast; rfl
/-- Nonnegativity of `quadraticPotential c` for every `c : ℕ →₀ ℕ`. -/
theorem quadraticPotential_nonneg (c : ℕ →₀ ℕ) : 0 ≤ quadraticPotential c := by
  rw [quadraticPotential_eq_natCast]; exact Int.natCast_nonneg _

/-- Agreement between `quadraticPotential c` and `quadraticPotentialSum N` whenever `c.support` is
bounded above by `N`. -/
theorem quadraticPotential_eq_quadraticPotentialSum {N : ℕ} {c : ℕ →₀ ℕ}
    (h : ∀ k ∈ c.support, k ≤ N) :
    quadraticPotential c = quadraticPotentialSum N (fun k ↦ (c k : ℤ)) := by
  rw [quadraticPotential_def, quadraticPotentialSum_def,
    Finsupp.sum_of_support_subset c (s := Finset.Icc 0 N)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le k, h k hk⟩) _ (fun _ _ ↦ by simp)]
  have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; simp

/-! ### Local splitting transaction and Lyapunov termination (Section 5.4) -/

private theorem finsupp_update_sub_add_single {c : ℕ →₀ ℕ} {k v : ℕ} (hv : v ≤ c k) :
    c.update k (c k - v) + Finsupp.single k v = c := by
  ext i
  rw [Finsupp.add_apply, Finsupp.coe_update, Function.update_apply, Finsupp.single_apply]
  rcases eq_or_ne i k with rfl | hik
  · simp [hv]
  · simp [hik, hik.symm]

/-- Local mass-splitting operator at index `k`: for `k ≥ 1`, subtracts `3` from `c k`, adds `1` at
`k + 1`, and when `2 ≤ k` adds `2` at `k - 1` (leaving `c` unchanged if `k = 0`, and always
preserving index `0`). -/
noncomputable def localSplitAt (c : ℕ →₀ ℕ) (k : ℕ) : ℕ →₀ ℕ :=
  if k = 0 then c
  else c.update k (c k - 3) + Finsupp.single (k + 1) 1 +
    if 2 ≤ k then Finsupp.single (k - 1) 2 else 0
/-- Definitional unfolding of `localSplitAt`. -/
theorem localSplitAt_def (c : ℕ →₀ ℕ) (k : ℕ) :
    localSplitAt c k = if k = 0 then c
      else c.update k (c k - 3) + Finsupp.single (k + 1) 1 +
        if 2 ≤ k then Finsupp.single (k - 1) 2 else 0 := by rfl
/-- At `k = 0`, `localSplitAt c 0 = c`. -/
@[simp, grind =] theorem localSplitAt_zero (c : ℕ →₀ ℕ) : localSplitAt c 0 = c := by
  rw [localSplitAt_def]; simp

/-- Pointwise formula for `localSplitAt c k` at positive split index `1 ≤ k`. -/
theorem localSplitAt_apply_of_one_le (c : ℕ →₀ ℕ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    localSplitAt c k i =
      (if i = k then c k - 3 else c i) + (if i = k + 1 then 1 else 0) +
        if 2 ≤ k ∧ i = k - 1 then 2 else 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [localSplitAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
  simp only [Finsupp.add_apply, Finsupp.coe_update, Function.update_apply, Finsupp.single_apply]
  congr 1
  · congr 1; simp [eq_comm]
  · by_cases hk2 : 2 ≤ k <;> simp [hk2, Finsupp.single_apply, eq_comm]

/-- `localSplitAt` always leaves the unused `0`-th coordinate unchanged. -/
@[simp, grind =] theorem localSplitAt_zero_index (c : ℕ →₀ ℕ) (k : ℕ) :
    localSplitAt c k 0 = c 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact congrArg (· 0) (localSplitAt_zero c)
  · rw [localSplitAt_apply_of_one_le c hk 0]
    have h1 : (0 : ℕ) ≠ k := by omega
    simp [h1]; omega

/-- Single step of the local splitting cascade (`1 ≤ k` and `3 ≤ c k`, covering both regular
splits `k ≥ 2` and the boundary carry `3 * M_1 → M_2` at `k = 1`). -/
def LocalSplitStep (c c' : ℕ →₀ ℕ) : Prop := ∃ k, 1 ≤ k ∧ 3 ≤ c k ∧ c' = localSplitAt c k
/-- Definitional unfolding of `LocalSplitStep`. -/
theorem localSplitStep_def (c c' : ℕ →₀ ℕ) :
    LocalSplitStep c c' = (∃ k, 1 ≤ k ∧ 3 ≤ c k ∧ c' = localSplitAt c k) := by rfl
/-- Logical equivalence unfolding `LocalSplitStep`. -/
@[simp, grind =] theorem localSplitStep_iff {c c' : ℕ →₀ ℕ} :
    LocalSplitStep c c' ↔ ∃ k, 1 ≤ k ∧ 3 ≤ c k ∧ c' = localSplitAt c k := by rfl
/-- Single step of a regular interior split (`2 ≤ k` and `3 ≤ c k`). -/
def RegularSplitStep (c c' : ℕ →₀ ℕ) : Prop := ∃ k, 2 ≤ k ∧ 3 ≤ c k ∧ c' = localSplitAt c k
/-- Definitional unfolding of `RegularSplitStep`. -/
theorem regularSplitStep_def (c c' : ℕ →₀ ℕ) :
    RegularSplitStep c c' = (∃ k, 2 ≤ k ∧ 3 ≤ c k ∧ c' = localSplitAt c k) := by rfl
/-- Logical equivalence unfolding `RegularSplitStep`. -/
@[simp, grind =] theorem regularSplitStep_iff {c c' : ℕ →₀ ℕ} :
    RegularSplitStep c c' ↔ ∃ k, 2 ≤ k ∧ 3 ≤ c k ∧ c' = localSplitAt c k := by rfl
/-- Every regular split step (`k ≥ 2`) is in particular a `LocalSplitStep` (`k ≥ 1`). -/
theorem RegularSplitStep.to_localSplitStep {c c' : ℕ →₀ ℕ} (h : RegularSplitStep c c') :
    LocalSplitStep c c' := by rcases h with ⟨k, hk2, hc3, rfl⟩; exact ⟨k, by omega, hc3, rfl⟩

/-- Value invariance of `evalFinsupp` under a valid local split at any `k ≥ 1` with `3 ≤ c k`. -/
theorem evalFinsupp_localSplitAt {c : ℕ →₀ ℕ} {k : ℕ} (hk : 1 ≤ k) (hc : 3 ≤ c k) :
    evalFinsupp (localSplitAt c k) = evalFinsupp c := by
  have hk0 : k ≠ 0 := by omega
  have hc_eq := congrArg evalFinsupp (finsupp_update_sub_add_single hc).symm
  rw [evalFinsupp_add, evalFinsupp_single] at hc_eq
  have hsplit := three_mul_mersenneNorm_eq_split hk
  rw [localSplitAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
    evalFinsupp_add, evalFinsupp_add, evalFinsupp_single, hc_eq]
  have hlow : evalFinsupp (if 2 ≤ k then Finsupp.single (k - 1) 2 else 0) =
      2 * mersenneNorm (k - 1) := by
    split_ifs with hk2
    · rw [evalFinsupp_single]; norm_num
    · rw [evalFinsupp_zero, show k - 1 = 0 by omega, mersenneNorm_zero, mul_zero]
  rw [hlow]; push_cast at hc_eq ⊢; linarith
/-- Every `LocalSplitStep` preserves `evalFinsupp`. -/
theorem LocalSplitStep.evalFinsupp_eq {c c' : ℕ →₀ ℕ} (h : LocalSplitStep c c') :
    evalFinsupp c' = evalFinsupp c := by
  rcases h with ⟨k, hk, hc, rfl⟩; exact evalFinsupp_localSplitAt hk hc
/-- Every `LocalSplitStep` preserves the `0`-th coordinate. -/
theorem LocalSplitStep.zero_index_eq {c c' : ℕ →₀ ℕ} (h : LocalSplitStep c c') :
    c' 0 = c 0 := by rcases h with ⟨k, _, _, rfl⟩; exact localSplitAt_zero_index c k

/-- Natural-number linear potential drop: each valid local split at any `k ≥ 1` decreases
`linearPotentialNat` by `1`. -/
theorem linearPotentialNat_localSplitAt {c : ℕ →₀ ℕ} {k : ℕ} (hk : 1 ≤ k) (hc : 3 ≤ c k) :
    linearPotentialNat (localSplitAt c k) + 1 = linearPotentialNat c := by
  have hk0 : k ≠ 0 := by omega
  have hc_eq := congrArg linearPotentialNat (finsupp_update_sub_add_single hc).symm
  rw [linearPotentialNat_add, linearPotentialNat_single] at hc_eq
  rw [localSplitAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
    linearPotentialNat_add, linearPotentialNat_add, linearPotentialNat_single, hc_eq]
  split_ifs with hk2
  · rw [linearPotentialNat_single]; omega
  · rw [linearPotentialNat_zero]; omega
/-- Constant-gradient linear potential law: `linearPotential (localSplitAt c k) - linearPotential c`
equals `-1` for every `k ≥ 1` with `3 ≤ c k`. -/
theorem linearPotential_localSplitAt {c : ℕ →₀ ℕ} {k : ℕ} (hk : 1 ≤ k) (hc : 3 ≤ c k) :
    linearPotential (localSplitAt c k) - linearPotential c = -1 := by
  rw [linearPotential_eq_natCast, linearPotential_eq_natCast,
    ← linearPotentialNat_localSplitAt hk hc]; push_cast; ring
/-- Exact quadratic potential change `3 - 2 * k` under a regular split at `k ≥ 2` with
`3 ≤ c k`. -/
theorem quadraticPotential_localSplitAt {c : ℕ →₀ ℕ} {k : ℕ} (hk : 2 ≤ k) (hc : 3 ≤ c k) :
    quadraticPotential (localSplitAt c k) - quadraticPotential c = 3 - 2 * (k : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  have hc_eq := congrArg quadraticPotential (finsupp_update_sub_add_single hc).symm
  rw [quadraticPotential_add, quadraticPotential_single] at hc_eq
  rw [localSplitAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, ite_eq_left hk,
    quadraticPotential_add, quadraticPotential_add, quadraticPotential_single,
    quadraticPotential_single, hc_eq, show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
  push_cast; ring
/-- Strict negative upper bound `quadraticPotential (localSplitAt c k) - quadraticPotential c ≤ -1`
for every regular split (`2 ≤ k`, `3 ≤ c k`). -/
theorem quadraticPotential_localSplitAt_le_neg_one {c : ℕ →₀ ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hc : 3 ≤ c k) :
    quadraticPotential (localSplitAt c k) - quadraticPotential c ≤ -1 := by
  rw [quadraticPotential_localSplitAt hk hc]; omega
/-- Strict decrease of `quadraticPotentialNat` across any regular split (`2 ≤ k`, `3 ≤ c k`). -/
theorem quadraticPotentialNat_localSplitAt_lt {c : ℕ →₀ ℕ} {k : ℕ}
    (hk : 2 ≤ k) (hc : 3 ≤ c k) :
    quadraticPotentialNat (localSplitAt c k) < quadraticPotentialNat c := by
  have hle := quadraticPotential_localSplitAt_le_neg_one hk hc
  rw [quadraticPotential_eq_natCast, quadraticPotential_eq_natCast] at hle; omega

/-- Well-foundedness of reverse `LocalSplitStep` transitions (no infinite local splitting sequences
exist), proved via `linearPotentialNat`. -/
theorem wellFounded_flip_localSplitStep : WellFounded (fun c' c ↦ LocalSplitStep c c') := by
  refine Subrelation.wf (r := InvImage (· < ·) linearPotentialNat) (fun {c' c} h ↦ ?_)
    (InvImage.wf linearPotentialNat wellFounded_lt)
  rcases h with ⟨k, hk, hc, rfl⟩
  change linearPotentialNat (localSplitAt c k) < linearPotentialNat c
  have := linearPotentialNat_localSplitAt hk hc; omega
/-- Well-foundedness of reverse `RegularSplitStep` transitions, proved directly via the quadratic
Lyapunov potential `quadraticPotentialNat`. -/
theorem wellFounded_flip_regularSplitStep : WellFounded (fun c' c ↦ RegularSplitStep c c') := by
  refine Subrelation.wf (r := InvImage (· < ·) quadraticPotentialNat) (fun {c' c} h ↦ ?_)
    (InvImage.wf quadraticPotentialNat wellFounded_lt)
  rcases h with ⟨k, hk, hc, rfl⟩; exact quadraticPotentialNat_localSplitAt_lt hk hc
/-- Exact upper bound on the length of any `LocalSplitStep` reduction chain starting at `c`: at most
`linearPotentialNat c` steps can occur. -/
theorem localSplitChain_len_le {l : List (ℕ →₀ ℕ)} {c : ℕ →₀ ℕ}
    (hchain : List.IsChain LocalSplitStep (c :: l)) :
    l.length ≤ linearPotentialNat c := by
  induction l generalizing c with
  | nil => simp
  | cons c' l' ih =>
    rw [List.isChain_cons_cons] at hchain; rcases hchain.1 with ⟨k, hk, hc, rfl⟩
    have hpot := linearPotentialNat_localSplitAt hk hc; have htail := ih hchain.2
    simp only [List.length_cons]; omega
/-- Normal-form characterization for `LocalSplitStep`: no local split applies to `c` if and only if
`c k ≤ 2` for every `k ≥ 1`. -/
theorem not_exists_localSplitStep_iff {c : ℕ →₀ ℕ} :
    (¬ ∃ c', LocalSplitStep c c') ↔ ∀ k, 1 ≤ k → c k ≤ 2 := by
  refine ⟨fun h k hk ↦ ?_, fun hall ⟨_, k, hk, hc3, _⟩ ↦ ?_⟩
  · by_contra hgt; exact h ⟨localSplitAt c k, k, hk, by omega, rfl⟩
  · have := hall k hk; omega
/-- Finite termination of the local splitting cascade in the `{0, 1, 2}` alphabet: from any `c`
with `c 0 = 0`, finitely many `LocalSplitStep` transitions reach a state `c'` with `c' 0 = 0`,
`∀ k, c' k ≤ 2`, and `evalFinsupp c' = evalFinsupp c`. -/
theorem exists_localSplitStar_alphabet_le_two (c : ℕ →₀ ℕ) (hc0 : c 0 = 0) :
    ∃ c' : ℕ →₀ ℕ, Relation.ReflTransGen LocalSplitStep c c' ∧
      c' 0 = 0 ∧ (∀ k, c' k ≤ 2) ∧ evalFinsupp c' = evalFinsupp c := by
  induction c using wellFounded_flip_localSplitStep.induction with
  | h c ih =>
    classical
    by_cases hstep : ∃ y, LocalSplitStep c y
    · obtain ⟨y, hy⟩ := hstep
      obtain ⟨c', hstar, hc'0, hle2, heval⟩ := ih y hy (hy.zero_index_eq.trans hc0)
      exact ⟨c', Relation.ReflTransGen.head hy hstar, hc'0, hle2, heval.trans hy.evalFinsupp_eq⟩
    · refine ⟨c, Relation.ReflTransGen.refl, hc0, fun k ↦ ?_, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · omega
      · exact not_exists_localSplitStep_iff.mp hstep k hk

/-! ### Discrepancy witness at `x = 5` and confluent carry-split cascade -/

/-- Witness at `x = 5` showing that `LocalSplitStep` normal forms need not satisfy
`IsCanonicalFinsupp`: starting from `5 * M_2 = 5` (`Finsupp.single 2 5`), the unique local split
produces `2 * M_1 + 2 * M_2 + M_3 = 5`, whose digits all lie in `{0, 1, 2}` so no further
`LocalSplitStep` applies, yet `evalBasisSum 2 = 8 / 3 > 7 / 3 = M_3`. -/
theorem errata_localSplit_not_canonical_five :
    (5 : ℚ) = evalFinsupp (Finsupp.single 2 5) ∧
      (∀ d, LocalSplitStep (Finsupp.single 2 5) d ↔
        d = localSplitAt (Finsupp.single 2 5) 2) ∧
      evalFinsupp (localSplitAt (Finsupp.single 2 5) 2) = 5 ∧
      (∀ k, localSplitAt (Finsupp.single 2 5) 2 k ≤ 2) ∧
      (¬ ∃ c'', LocalSplitStep (localSplitAt (Finsupp.single 2 5) 2) c'') ∧
      evalBasisSum 2 (localSplitAt (Finsupp.single 2 5) 2) = 8 / 3 ∧
      mersenneNorm 3 = 7 / 3 ∧
      ¬ IsCanonicalFinsupp 5 (localSplitAt (Finsupp.single 2 5) 2) := by
  have heval0 : (5 : ℚ) = evalFinsupp (Finsupp.single 2 5) := by
    rw [evalFinsupp_single, mersenneNorm_two]; norm_num
  have hstep_uniq : ∀ d, LocalSplitStep (Finsupp.single 2 5) d ↔
      d = localSplitAt (Finsupp.single 2 5) 2 := by
    intro d; rw [localSplitStep_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨2, by omega, by simp, rfl⟩⟩
    rintro ⟨k, _, hk3, rfl⟩; rw [Finsupp.single_apply] at hk3
    have hk2 : k = 2 := by split_ifs at hk3 with h <;> omega
    rw [hk2]
  have heval1 : evalFinsupp (localSplitAt (Finsupp.single 2 5) 2) = 5 := by
    rw [evalFinsupp_localSplitAt (by omega) (by simp), ← heval0]
  have hdig : ∀ k, localSplitAt (Finsupp.single 2 5) 2 k ≤ 2 := fun k ↦ by
    rw [localSplitAt_apply_of_one_le _ (by omega) k, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hnorm : ¬ ∃ c'', LocalSplitStep (localSplitAt (Finsupp.single 2 5) 2) c'' :=
    not_exists_localSplitStep_iff.mpr fun k _ ↦ hdig k
  have hc1 : localSplitAt (Finsupp.single 2 5) 2 1 = 2 := by
    rw [localSplitAt_apply_of_one_le _ (by omega) 1]; simp
  have hc2 : localSplitAt (Finsupp.single 2 5) 2 2 = 2 := by
    rw [localSplitAt_apply_of_one_le _ (by omega) 2]; simp
  have hpre2 : evalBasisSum 2 (localSplitAt (Finsupp.single 2 5) 2) = 8 / 3 := by
    rw [evalBasisSum_succ, evalBasisSum_succ, evalBasisSum_zero, hc1, hc2, mersenneNorm_one,
      mersenneNorm_two]; norm_num
  have hnot_can : ¬ IsCanonicalFinsupp 5 (localSplitAt (Finsupp.single 2 5) 2) := fun hcan ↦ by
    have hlt := (isCanonicalFinsupp_iff.mp hcan).2.2.1 3 (by omega)
    rw [show 3 - 1 = 2 by rfl, hpre2, mersenneNorm_three] at hlt; norm_num at hlt
  exact ⟨heval0, hstep_uniq, heval1, hdig, hnorm, hpre2, mersenneNorm_three, hnot_can⟩

/-- Generalized nonlocal carry-split identity `2 * M_m + M_j = M_{m+1} + 2 * M_{j-1}` for all `m`
and all `j ≥ 1` (recovering `3 * M_m = M_{m+1} + 2 * M_{m-1}` at `j = m`). -/
theorem two_mul_mersenneNorm_add_eq {m j : ℕ} (hj : 1 ≤ j) :
    2 * mersenneNorm m + mersenneNorm j = mersenneNorm (m + 1) + 2 * mersenneNorm (j - 1) := by
  have hm := two_mul_mersenneNorm m; have hj' := two_mul_mersenneNorm_sub_one hj; linarith

private theorem finsupp_update_two_one_add_singles {c : ℕ →₀ ℕ} {m j : ℕ}
    (hjm : j ≠ m) (hcm : 2 ≤ c m) (hcj : 1 ≤ c j) :
    (c.update m (c m - 2)).update j (c j - 1) +
      Finsupp.single m 2 + Finsupp.single j 1 = c := by
  ext i
  simp only [Finsupp.add_apply, Finsupp.coe_update, Function.update_apply, Finsupp.single_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [hjm.symm, hcj]
  · rcases eq_or_ne i m with rfl | him
    · simp [hij, hij.symm, hcm]
    · simp [hij, hij.symm, him, him.symm]

/-- Generalized carry-split operator at `(m, j)`: reduces to `localSplitAt c m` when `j = m`, and
for distinct positive indices `m, j ≥ 1` subtracts `2` at `m` and `1` at `j`, adds `1` at `m + 1`,
and when `2 ≤ j` adds `2` at `j - 1` (leaving `c` unchanged if `m = 0 ∨ j = 0`). -/
noncomputable def carrySplitAt (c : ℕ →₀ ℕ) (m j : ℕ) : ℕ →₀ ℕ :=
  if m = 0 ∨ j = 0 then c
  else if j = m then localSplitAt c m
  else (c.update m (c m - 2)).update j (c j - 1) + Finsupp.single (m + 1) 1 +
    if 2 ≤ j then Finsupp.single (j - 1) 2 else 0
/-- Definitional unfolding of `carrySplitAt`. -/
theorem carrySplitAt_def (c : ℕ →₀ ℕ) (m j : ℕ) :
    carrySplitAt c m j = if m = 0 ∨ j = 0 then c
      else if j = m then localSplitAt c m
      else (c.update m (c m - 2)).update j (c j - 1) + Finsupp.single (m + 1) 1 +
        if 2 ≤ j then Finsupp.single (j - 1) 2 else 0 := by rfl
/-- On the diagonal `j = m`, `carrySplitAt c m m` coincides with `localSplitAt c m`. -/
@[simp, grind =] theorem carrySplitAt_self (c : ℕ →₀ ℕ) (m : ℕ) :
    carrySplitAt c m m = localSplitAt c m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [carrySplitAt_def, localSplitAt_zero]; simp
  · have hm0 : ¬ (m = 0 ∨ m = 0) := by omega
    rw [carrySplitAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]; simp

/-- `carrySplitAt` always leaves index `0` unchanged. -/
@[simp, grind =] theorem carrySplitAt_zero_index (c : ℕ →₀ ℕ) (m j : ℕ) :
    carrySplitAt c m j 0 = c 0 := by
  rw [carrySplitAt_def]; split_ifs with h0 hjm hj2
  · rfl
  · exact localSplitAt_zero_index c m
  · push Not at h0; have hj1 : j - 1 ≠ 0 := by omega
    simp [h0.1.symm, h0.2.symm, hj1]
  · push Not at h0; simp [h0.1.symm, h0.2.symm]

/-- Single step of the completed carry-split cascade: either a `LocalSplitStep` (`3 * M_k`) or a
nonlocal carry-split (`2 * M_m + M_j → M_{m+1} + 2 * M_{j-1}` for `1 ≤ j < m` with `2 ≤ c m` and
`1 ≤ c j`). -/
def CarrySplitStep (c c' : ℕ →₀ ℕ) : Prop :=
  LocalSplitStep c c' ∨ ∃ m j, 1 ≤ j ∧ j < m ∧ 2 ≤ c m ∧ 1 ≤ c j ∧ c' = carrySplitAt c m j
/-- Definitional unfolding of `CarrySplitStep`. -/
theorem carrySplitStep_def (c c' : ℕ →₀ ℕ) :
    CarrySplitStep c c' = (LocalSplitStep c c' ∨
      ∃ m j, 1 ≤ j ∧ j < m ∧ 2 ≤ c m ∧ 1 ≤ c j ∧ c' = carrySplitAt c m j) := by rfl
/-- Logical equivalence unfolding `CarrySplitStep`. -/
@[simp, grind =] theorem carrySplitStep_iff {c c' : ℕ →₀ ℕ} :
    CarrySplitStep c c' ↔ LocalSplitStep c c' ∨
      ∃ m j, 1 ≤ j ∧ j < m ∧ 2 ≤ c m ∧ 1 ≤ c j ∧ c' = carrySplitAt c m j := by rfl
/-- Every `LocalSplitStep` is a `CarrySplitStep`. -/
theorem LocalSplitStep.to_carrySplitStep {c c' : ℕ →₀ ℕ} (h : LocalSplitStep c c') :
    CarrySplitStep c c' := Or.inl h

/-- Value invariance of `evalFinsupp` under a nonlocal carry-split (`1 ≤ j`, `j ≠ m`, `1 ≤ m`,
`2 ≤ c m`, `1 ≤ c j`). -/
theorem evalFinsupp_carrySplitAt {c : ℕ →₀ ℕ} {m j : ℕ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hjm : j ≠ m) (hcm : 2 ≤ c m) (hcj : 1 ≤ c j) :
    evalFinsupp (carrySplitAt c m j) = evalFinsupp c := by
  have h0 : ¬ (m = 0 ∨ j = 0) := by omega
  have hc_eq := congrArg evalFinsupp (finsupp_update_two_one_add_singles hjm hcm hcj).symm
  rw [evalFinsupp_add, evalFinsupp_add, evalFinsupp_single, evalFinsupp_single] at hc_eq
  have hid := two_mul_mersenneNorm_add_eq (m := m) hj
  rw [carrySplitAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hjm, evalFinsupp_add, evalFinsupp_add,
    evalFinsupp_single, hc_eq]
  have hlow : evalFinsupp (if 2 ≤ j then Finsupp.single (j - 1) 2 else 0) =
      2 * mersenneNorm (j - 1) := by
    split_ifs with hj2
    · rw [evalFinsupp_single]; norm_num
    · rw [evalFinsupp_zero, show j - 1 = 0 by omega, mersenneNorm_zero, mul_zero]
  rw [hlow]; push_cast at hc_eq ⊢; linarith
/-- Every `CarrySplitStep` preserves `evalFinsupp`. -/
theorem CarrySplitStep.evalFinsupp_eq {c c' : ℕ →₀ ℕ} (h : CarrySplitStep c c') :
    evalFinsupp c' = evalFinsupp c := by
  rcases h with hloc | ⟨m, j, hj1, hjm, hcm, hcj, rfl⟩
  · exact hloc.evalFinsupp_eq
  · exact evalFinsupp_carrySplitAt (by omega) hj1 hjm.ne hcm hcj
/-- Every `CarrySplitStep` preserves the `0`-th coordinate. -/
theorem CarrySplitStep.zero_index_eq {c c' : ℕ →₀ ℕ} (h : CarrySplitStep c c') :
    c' 0 = c 0 := by
  rcases h with hloc | ⟨m, j, _, _, _, _, rfl⟩
  · exact hloc.zero_index_eq
  · exact carrySplitAt_zero_index c m j

/-- Exact linear potential drop `m + 1 - j` across a nonlocal carry-split (`1 ≤ j < m`,
`2 ≤ c m`, `1 ≤ c j`). -/
theorem linearPotentialNat_carrySplitAt {c : ℕ →₀ ℕ} {m j : ℕ}
    (hj : 1 ≤ j) (hjm : j < m) (hcm : 2 ≤ c m) (hcj : 1 ≤ c j) :
    linearPotentialNat (carrySplitAt c m j) + (m + 1 - j) = linearPotentialNat c := by
  have h0 : ¬ (m = 0 ∨ j = 0) := by omega
  have hc_eq :=
    congrArg linearPotentialNat (finsupp_update_two_one_add_singles hjm.ne hcm hcj).symm
  rw [linearPotentialNat_add, linearPotentialNat_add, linearPotentialNat_single,
    linearPotentialNat_single] at hc_eq
  rw [carrySplitAt_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
    ite_eq_right_iff.mpr fun h ↦ absurd h hjm.ne, linearPotentialNat_add,
    linearPotentialNat_add, linearPotentialNat_single, hc_eq]
  split_ifs with hj2
  · rw [linearPotentialNat_single]; omega
  · rw [linearPotentialNat_zero]; omega
/-- Strict decrease of `linearPotentialNat` across every `CarrySplitStep`. -/
theorem CarrySplitStep.linearPotentialNat_lt {c c' : ℕ →₀ ℕ} (h : CarrySplitStep c c') :
    linearPotentialNat c' < linearPotentialNat c := by
  rcases h with ⟨k, hk, hc, rfl⟩ | ⟨m, j, hj1, hjm, hcm, hcj, rfl⟩
  · have := linearPotentialNat_localSplitAt hk hc; omega
  · have := linearPotentialNat_carrySplitAt hj1 hjm hcm hcj; omega
/-- Well-foundedness of reverse `CarrySplitStep` transitions via `linearPotentialNat`. -/
theorem wellFounded_flip_carrySplitStep : WellFounded (fun c' c ↦ CarrySplitStep c c') :=
  Subrelation.wf (r := InvImage (· < ·) linearPotentialNat)
    (fun h ↦ h.linearPotentialNat_lt) (InvImage.wf linearPotentialNat wellFounded_lt)
/-- Exact step-count bound for any `CarrySplitStep` chain starting at `c`. -/
theorem carrySplitChain_len_le {l : List (ℕ →₀ ℕ)} {c : ℕ →₀ ℕ}
    (hchain : List.IsChain CarrySplitStep (c :: l)) :
    l.length ≤ linearPotentialNat c := by
  induction l generalizing c with
  | nil => simp
  | cons c' l' ih =>
    rw [List.isChain_cons_cons] at hchain
    have hlt := hchain.1.linearPotentialNat_lt; have htail := ih hchain.2
    simp only [List.length_cons]; omega

/-- Syntactic characterization of `CarrySplitStep` normal forms: no `CarrySplitStep` applies to `c`
if and only if all digits at `k ≥ 1` lie in `{0, 1, 2}` and every `c m = 2` has all lower digits
`1 ≤ j < m` equal to `0`. -/
theorem not_exists_carrySplitStep_iff {c : ℕ →₀ ℕ} :
    (¬ ∃ c', CarrySplitStep c c') ↔
      (∀ k, 1 ≤ k → c k ≤ 2) ∧ (∀ m, 1 ≤ m → c m = 2 → ∀ j, 1 ≤ j → j < m → c j = 0) := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, fun m _ hcm j hj1 hjm ↦ ?_⟩, fun ⟨hle2, hproh⟩ ⟨_, hstep⟩ ↦ ?_⟩
  · by_contra hgt; exact h ⟨localSplitAt c k, Or.inl ⟨k, hk, by omega, rfl⟩⟩
  · by_contra hcj; exact h ⟨carrySplitAt c m j, Or.inr ⟨m, j, hj1, hjm, by omega, by omega, rfl⟩⟩
  · rcases hstep with ⟨k, hk, hc3, _⟩ | ⟨m, j, hj1, hjm, hcm2, hcj1, _⟩
    · have := hle2 k hk; omega
    · have := hle2 m (by omega); have := hproh m (by omega) (by omega) j hj1 hjm; omega
/-- Equivalence between `IsCanonicalFinsupp x c` and being a `CarrySplitStep` normal form with
`c 0 = 0` and `(x : ℚ) = evalFinsupp c`. -/
theorem isCanonicalFinsupp_iff_carrySplitNormal {x : ℕ} {c : ℕ →₀ ℕ} :
    IsCanonicalFinsupp x c ↔
      c 0 = 0 ∧ (¬ ∃ c', CarrySplitStep c c') ∧ (x : ℚ) = evalFinsupp c := by
  rw [isCanonicalFinsupp_iff_lexicographic, not_exists_carrySplitStep_iff]
  refine ⟨fun ⟨hc0, hle2, hproh, heval⟩ ↦ ⟨hc0, ⟨fun k _ ↦ hle2 k, hproh⟩, heval⟩,
    fun ⟨hc0, ⟨hle2, hproh⟩, heval⟩ ↦ ⟨hc0, fun k ↦ ?_, hproh, heval⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · exact hle2 k hk
/-- Multi-step preservation of `evalFinsupp` and index `0` along `CarrySplitStep` reductions. -/
theorem evalFinsupp_and_zero_of_carrySplitStar {c c' : ℕ →₀ ℕ}
    (h : Relation.ReflTransGen CarrySplitStep c c') :
    evalFinsupp c' = evalFinsupp c ∧ c' 0 = c 0 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hstep ih => exact ⟨hstep.evalFinsupp_eq.trans ih.1, hstep.zero_index_eq.trans ih.2⟩

/-- Church–Rosser uniqueness of normal forms: any `CarrySplitStep` reduction from a nonnegative
decomposition `c` of `x` (with `c 0 = 0`) to a `CarrySplitStep`-irreducible state `c'` necessarily
yields the unique canonical representation `greedyFinsupp x`. -/
theorem eq_greedyFinsupp_of_carrySplitStar_normal {x : ℕ} {c c' : ℕ →₀ ℕ}
    (hc0 : c 0 = 0) (hx : (x : ℚ) = evalFinsupp c)
    (hstar : Relation.ReflTransGen CarrySplitStep c c')
    (hnorm : ¬ ∃ c'', CarrySplitStep c' c'') :
    IsCanonicalFinsupp x c' ∧ c' = greedyFinsupp x := by
  obtain ⟨heval, hc'0⟩ := evalFinsupp_and_zero_of_carrySplitStar hstar
  have hcan : IsCanonicalFinsupp x c' :=
    isCanonicalFinsupp_iff_carrySplitNormal.mpr ⟨hc'0.trans hc0, hnorm, hx.trans heval.symm⟩
  exact ⟨hcan, eq_greedyFinsupp_of_isCanonicalFinsupp hcan⟩
/-- Dynamic confluence to the canonical form: from any finitely supported nonnegative decomposition
`c` of `x : ℕ` with `c 0 = 0`, the `CarrySplitStep` cascade terminates in finitely many steps at
the unique canonical representation `greedyFinsupp x`. -/
theorem exists_carrySplitStar_isCanonicalFinsupp {x : ℕ} (c : ℕ →₀ ℕ)
    (hc0 : c 0 = 0) (hx : (x : ℚ) = evalFinsupp c) :
    ∃ c' : ℕ →₀ ℕ, Relation.ReflTransGen CarrySplitStep c c' ∧
      IsCanonicalFinsupp x c' ∧ c' = greedyFinsupp x := by
  induction c using wellFounded_flip_carrySplitStep.induction with
  | h c ih =>
    classical
    by_cases hstep : ∃ y, CarrySplitStep c y
    · obtain ⟨y, hy⟩ := hstep
      obtain ⟨c', hstar, hcan, heq⟩ :=
        ih y hy (hy.zero_index_eq.trans hc0) (hx.trans hy.evalFinsupp_eq.symm)
      exact ⟨c', Relation.ReflTransGen.head hy hstar, hcan, heq⟩
    · obtain ⟨hcan, heq⟩ :=
        eq_greedyFinsupp_of_carrySplitStar_normal hc0 hx Relation.ReflTransGen.refl hstep
      exact ⟨c, Relation.ReflTransGen.refl, hcan, heq⟩

/-! ### Equivalence of spectral and canonical forms (Appendix C) -/

/-- Reverse splitting step on signed coefficient vectors at `k + 1` (`k ≥ 1`), replacing `d` units
of `M_{k+1}` by `3 * d` units of `M_k` and `-2 * d` units of `M_{k-1}`. -/
def reverseSplitSignedAt (c : ℕ → ℤ) (k : ℕ) (d : ℤ) (i : ℕ) : ℤ :=
  c i + (if i = k + 1 then -d else 0) + (if i = k then 3 * d else 0) +
    if 2 ≤ k ∧ i = k - 1 then -2 * d else 0
/-- Definitional unfolding of `reverseSplitSignedAt`. -/
theorem reverseSplitSignedAt_def (c : ℕ → ℤ) (k : ℕ) (d : ℤ) (i : ℕ) :
    reverseSplitSignedAt c k d i =
      c i + (if i = k + 1 then -d else 0) + (if i = k then 3 * d else 0) +
        if 2 ≤ k ∧ i = k - 1 then -2 * d else 0 := by rfl
/-- Evaluation invariance of `evalSignedSum N` under `reverseSplitSignedAt c k d` whenever
`1 ≤ k` and `k + 1 ≤ N`. -/
theorem evalSignedSum_reverseSplitSignedAt (c : ℕ → ℤ) {N k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 ≤ N)
    (d : ℤ) :
    evalSignedSum N (reverseSplitSignedAt c k d) = evalSignedSum N c := by
  have hfun : reverseSplitSignedAt c k d = fun i ↦
      ((c i + if i = k + 1 then -d else 0) + if i = k then 3 * d else 0) +
        if i = k - 1 then (if 2 ≤ k then -2 * d else 0) else 0 := by
    ext i; rw [reverseSplitSignedAt_def]; split_ifs <;> omega
  rw [hfun, evalSignedSum_add, evalSignedSum_add, evalSignedSum_add, evalSignedSum_single,
    evalSignedSum_single, evalSignedSum_single,
    ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, hkN⟩),
    ite_eq_left (Finset.mem_Icc.mpr ⟨hk, by omega⟩)]
  have hlow : (if k - 1 ∈ Finset.Icc 1 N then
      ((if 2 ≤ k then -2 * d else 0 : ℤ) : ℚ) * mersenneNorm (k - 1) else 0) =
      (-2 * (d : ℚ)) * mersenneNorm (k - 1) := by
    by_cases hk2 : 2 ≤ k
    · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ite_eq_left hk2]; push_cast; ring
    · have hnot : (0 : ℕ) ∉ Finset.Icc 1 N := by rw [Finset.mem_Icc]; omega
      rw [show k - 1 = 0 by omega, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mersenneNorm_zero,
        mul_zero]
  rw [hlow]; have hrev := mersenneNorm_succ_eq_three_mul_sub hk
  push_cast; linear_combination -(d : ℚ) * hrev

/-- Six-step descending algebraic cascade transforming the spectral form
`M_5 - M_4 + M_3 - M_2 + M_1` of `x = 7` into the canonical form `M_4 + 2 * M_2 = 7` via repeated
applications of `M_{k+1} = 3 * M_k - 2 * M_{k-1}` and the boundary carry `3 * M_1 = M_2`. -/
theorem appendixC_cascade_seven :
    mersenneNorm 5 - mersenneNorm 4 + mersenneNorm 3 - mersenneNorm 2 + mersenneNorm 1 =
        2 * mersenneNorm 4 - mersenneNorm 3 - mersenneNorm 2 + mersenneNorm 1 ∧
      2 * mersenneNorm 4 - mersenneNorm 3 - mersenneNorm 2 + mersenneNorm 1 =
        mersenneNorm 4 + 2 * mersenneNorm 3 - 3 * mersenneNorm 2 + mersenneNorm 1 ∧
      mersenneNorm 4 + 2 * mersenneNorm 3 - 3 * mersenneNorm 2 + mersenneNorm 1 =
        mersenneNorm 4 + mersenneNorm 3 - mersenneNorm 1 ∧
      mersenneNorm 4 + mersenneNorm 3 - mersenneNorm 1 =
        mersenneNorm 4 + 3 * mersenneNorm 2 - 3 * mersenneNorm 1 ∧
      mersenneNorm 4 + 3 * mersenneNorm 2 - 3 * mersenneNorm 1 =
        mersenneNorm 4 + 2 * mersenneNorm 2 ∧
      mersenneNorm 4 + 2 * mersenneNorm 2 = 7 := by
  have h5 := mersenneNorm_succ_eq_three_mul_sub (k := 4) (by omega)
  have h4 := mersenneNorm_succ_eq_three_mul_sub (k := 3) (by omega)
  have h3 := mersenneNorm_succ_eq_three_mul_sub (k := 2) (by omega)
  have h1 := three_mul_mersenneNorm_one
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [mersenneNorm_four, mersenneNorm_two]; norm_num
/-- Explicit expansion of `evalSignedSum (spectralLen 7) (spectralCoeff 7)` into the initial
spectral expression `M_5 - M_4 + M_3 - M_2 + M_1` of the cascade for `x = 7`. -/
theorem evalSignedSum_spectralCoeff_seven_eq :
    evalSignedSum (spectralLen 7) (spectralCoeff 7) =
      mersenneNorm 5 - mersenneNorm 4 + mersenneNorm 3 - mersenneNorm 2 + mersenneNorm 1 := by
  rw [spectralLen_seven, evalSignedSum_succ, evalSignedSum_succ, evalSignedSum_succ,
    evalSignedSum_succ, evalSignedSum_succ, evalSignedSum_zero, spectralCoeff_seven_one,
    spectralCoeff_seven_two, spectralCoeff_seven_three, spectralCoeff_seven_four,
    spectralCoeff_seven_five]; push_cast; ring
/-- Explicit expansion of `evalFinsupp (greedyFinsupp 7)` into the terminal canonical expression
`M_4 + 2 * M_2` of the cascade for `x = 7`. -/
theorem evalFinsupp_greedyFinsupp_seven_eq :
    evalFinsupp (greedyFinsupp 7) = mersenneNorm 4 + 2 * mersenneNorm 2 := by
  rw [greedyFinsupp_def, evalFinsupp_finsuppOfBasis, greedyLen_seven, evalBasisSum_succ,
    evalBasisSum_succ, evalBasisSum_succ, evalBasisSum_succ, evalBasisSum_zero,
    greedyDigits_seven_one, greedyDigits_seven_two, greedyDigits_seven_three,
    greedyDigits_seven_four]; push_cast; ring
/-- Any spectral form and any canonical `Finsupp` form of the same natural number `x` have equal
rational evaluations. -/
theorem evalSignedSum_eq_evalFinsupp_of_isSpectralForm {x N : ℕ} {c : ℕ → ℤ} {a : ℕ →₀ ℕ}
    (hs : IsSpectralForm x N c) (ha : IsCanonicalFinsupp x a) :
    evalSignedSum N c = evalFinsupp a :=
  hs.eval_eq.symm.trans (isCanonicalFinsupp_iff.mp ha).2.2.2
/-- General evaluation equivalence between the canonical spectral decomposition `spectralCoeff x`
and the canonical greedy decomposition `greedyFinsupp x` for every `x : ℕ`. -/
theorem evalSignedSum_spectralCoeff_eq_evalFinsupp_greedyFinsupp (x : ℕ) :
    evalSignedSum (spectralLen x) (spectralCoeff x) = evalFinsupp (greedyFinsupp x) :=
  evalSignedSum_eq_evalFinsupp_of_isSpectralForm (isSpectralForm_spectralCoeff x)
    (isCanonicalFinsupp_greedyFinsupp x)

attribute [nolint defsWithUnderscore]
  canonicalFinsuppEquiv linearPotentialSum linearPotential linearPotentialNat quadraticPotentialSum
  quadraticPotential quadraticPotentialNat localSplitAt LocalSplitStep RegularSplitStep carrySplitAt
  CarrySplitStep reverseSplitSignedAt

end Papers.arxiv_2609_25091
