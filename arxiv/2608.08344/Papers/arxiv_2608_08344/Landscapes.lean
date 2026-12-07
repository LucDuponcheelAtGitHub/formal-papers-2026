module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blessings Mambwe, "PRISM: A Predictive
   Protocol for Permutation Optimization via Landscape Diagnostics", arXiv:2608.08344 (v1),
   https://arxiv.org/abs/2608.08344v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Permutation Fitness Landscapes and Pre-Flight Diagnostics

Formalizes the permutation search spaces, multiset arrangement cardinality bound, fitness
landscapes, global optimum sets, move operators (swap, insertion, inversion, scramble),
transposition distance, and pre-flight diagnostic correlations (`oneMoveAutocorr` and
`fitnessDistanceCorr`) from Sections 1–3 and 5 of Mambwe (2026).

## Main declarations

* `Papers.arxiv_2608_08344.multisetArrangementCount`: exact multinomial count of fixed-multiset
  arrangements (`Eq. (2)`), with `multisetArrangementCount_le_pow` proving `≤ k ^ n`.
* `Papers.arxiv_2608_08344.optimaSet`: global maximizers `argmax_{π ∈ S_n} F(π)`
  (`Eq. (1)`), with nonemptiness `optimaSet_nonempty`.
* `Papers.arxiv_2608_08344.swapMove`, `insertMove`, `invertMove`, `scrambleMove`: permutation
  neighbourhood move operators on `Equiv.Perm (Fin n)` (Section 2, Section 5).
* `Papers.arxiv_2608_08344.transpositionDist`, `setDist`, `optimaDist`, and `proxyOptimaDist`:
  minimum transposition distance on `Equiv.Perm (Fin n)` and distance to `optimaSet` or to a
  frozen probe's best sample.
* `Papers.arxiv_2608_08344.pearsonCorr`, `oneMoveAutocorr`, `fitnessDistanceCorr`, and
  `proxyFitnessDistanceCorr`: sample Pearson correlation bounded in `[-1, 1]`
  (`abs_pearsonCorr_le_one`), one-move fitness autocorrelation `ρ₁` over indexed samples
  (`Eq. (3)`), and both exact and frozen-probe proxy fitness-distance correlation `FDC` (`Eq. (4)`).

## Source correspondence

* `sections/01_introduction.tex` (Section 1, `Eq. (1)`, `Eq. (2)`)
* `sections/01_terminology.tex` (Section 2)
* `sections/02_protocol.tex` (Section 3, `Eq. (3)`, `Eq. (4)`)
* `sections/03_landscapes.tex` (Section 5)

## Formalization Notes

* Move operators (`swapMove`, `insertMove`, `invertMove`, `scrambleMove`) act by left
  multiplication on permutations representing component-to-position assignments, so `insertPerm i j`
  maps position `i` to position `j` (`insertPerm_apply_eq`, `insertMove_apply_eq`).
* `oneMoveAutocorr` takes an arbitrary finite index set `S : Finset ι` and map
  `pairs : ι → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)`, preserving multiplicity under sampling
  with replacement (e.g. `ι = Fin k`, `S = Finset.univ`).
* Both exact `fitnessDistanceCorr` (with respect to `optimaFinset F`) and the frozen-probe proxy
  `proxyFitnessDistanceCorr` (with respect to `frozenProbeOptima F probe hprobe`) from `Eq. (4)`
  are formalized.
-/

public section

namespace Papers.arxiv_2608_08344

/-! ### 1. Multiset Arrangement Space (`eq:multiset-space`) -/

/-- Exact number of distinct linear orderings of `n = ∑ i, c i` components drawn from `k` types
with fixed component multiplicities `c : Fin k → ℕ` (`eq:multiset-space`). -/
def multisetArrangementCount {k : ℕ} (c : Fin k → ℕ) : ℕ :=
  Nat.multinomial Finset.univ c

/-- Unfolding lemma for `multisetArrangementCount`. -/
theorem multisetArrangementCount_def {k : ℕ} (c : Fin k → ℕ) :
    multisetArrangementCount c = Nat.multinomial Finset.univ c := by
  rw [multisetArrangementCount]

/-- The multiset arrangement count is always strictly positive. -/
theorem multisetArrangementCount_pos {k : ℕ} (c : Fin k → ℕ) :
    0 < multisetArrangementCount c := by
  rw [multisetArrangementCount_def]
  exact Nat.multinomial_pos _ _

/-- Factorial identity `(∏ i, (c i)!) * |S(c)| = (∑ i, c i)!` (`eq:multiset-space`). -/
theorem multisetArrangementCount_mul_factorial {k : ℕ} (c : Fin k → ℕ) :
    (∏ i : Fin k, Nat.factorial (c i)) * multisetArrangementCount c =
      Nat.factorial (∑ i : Fin k, c i) := by
  rw [multisetArrangementCount_def]
  exact Nat.multinomial_spec _ _

/-- Restricting `k`-ary sequences of length `n = ∑ i, c i` to fixed component counts `c` yields
at most `k ^ n` arrangements (`eq:multiset-space`). -/
theorem multisetArrangementCount_le_pow {k : ℕ} (c : Fin k → ℕ) :
    multisetArrangementCount c ≤ k ^ (∑ i : Fin k, c i) := by
  classical
  set n := ∑ i : Fin k, c i
  have hpow : (∑ _i : Fin k, (1 : ℕ)) ^ n =
      ∑ f ∈ Finset.piAntidiag Finset.univ n,
        Nat.multinomial Finset.univ f * ∏ i : Fin k, (1 : ℕ) ^ f i :=
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun _ => (1 : ℕ)) n
  have hcard : (∑ _i : Fin k, (1 : ℕ)) ^ n = k ^ n := by simp
  have hmem : c ∈ Finset.piAntidiag Finset.univ n := by
    simp [Finset.mem_piAntidiag, n]
  have hle : Nat.multinomial Finset.univ c * ∏ i : Fin k, (1 : ℕ) ^ c i ≤
      ∑ f ∈ Finset.piAntidiag Finset.univ n,
        Nat.multinomial Finset.univ f * ∏ i : Fin k, (1 : ℕ) ^ f i :=
    Finset.single_le_sum (f := fun f =>
      Nat.multinomial Finset.univ f * ∏ i : Fin k, (1 : ℕ) ^ f i)
      (fun _ _ => Nat.zero_le _) hmem
  rw [multisetArrangementCount_def, ← hcard, hpow]
  simpa using hle

/-- When all `n` components are distinct (`c i = 1` for each `i : Fin n`), the arrangement count
equals `n!`. -/
theorem multisetArrangementCount_distinct (n : ℕ) :
    multisetArrangementCount (fun _ : Fin n => 1) = Nat.factorial n := by
  have h := multisetArrangementCount_mul_factorial (fun _ : Fin n => 1)
  simp only [Nat.factorial_one, Finset.prod_const_one, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  exact h

/-! ### 2. Fitness Landscapes and Global Optimum Set (`eq:objective`) -/

/-- The set `Ω = argmax_{π ∈ S_n} F(π)` of global maximizers of a fitness function
`F : Equiv.Perm (Fin n) → ℝ` (`eq:objective`). -/
def optimaSet {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) : Set (Equiv.Perm (Fin n)) :=
  { π | ∀ σ : Equiv.Perm (Fin n), F σ ≤ F π }

/-- Characterization of membership in `optimaSet F`. -/
@[simp]
theorem mem_optimaSet_iff {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    π ∈ optimaSet F ↔ ∀ σ : Equiv.Perm (Fin n), F σ ≤ F π := by
  rw [optimaSet]
  rfl

/-- Every fitness landscape on `Equiv.Perm (Fin n)` admits at least one global optimum. -/
theorem optimaSet_nonempty {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    (optimaSet F).Nonempty := by
  obtain ⟨π, _, hmax⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  exact ⟨π, fun σ => hmax σ (Finset.mem_univ σ)⟩

/-- Finite-set representation of `optimaSet F`. -/
noncomputable def optimaFinset {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun π => ∀ σ : Equiv.Perm (Fin n), F σ ≤ F π)

/-- Membership in `optimaFinset F` agrees with `optimaSet F`. -/
@[simp]
theorem mem_optimaFinset_iff {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    π ∈ optimaFinset F ↔ π ∈ optimaSet F := by
  classical
  simp [optimaFinset]

/-- `optimaFinset F` is always nonempty. -/
theorem optimaFinset_nonempty {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    (optimaFinset F).Nonempty := by
  obtain ⟨π, hπ⟩ := optimaSet_nonempty F
  exact ⟨π, (mem_optimaFinset_iff F π).2 hπ⟩

/-- Maximum attainable fitness `max_{π ∈ S_n} F(π)`. -/
def maxFitness {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty F

/-- Every permutation has fitness at most `maxFitness F`. -/
theorem le_maxFitness {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    F π ≤ maxFitness F := by
  rw [maxFitness]
  exact Finset.le_sup' F (Finset.mem_univ π)

/-- A permutation is a global optimum iff its fitness equals `maxFitness F`. -/
theorem mem_optimaSet_iff_eq_maxFitness {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) :
    π ∈ optimaSet F ↔ F π = maxFitness F := by
  constructor
  · intro hπ
    apply le_antisymm (le_maxFitness F π)
    rw [maxFitness]
    exact (Finset.sup'_le_iff Finset.univ_nonempty F).2 fun σ _ => hπ σ
  · intro heq σ
    rw [heq]
    exact le_maxFitness F σ

/-- For `n ≤ 1`, `Equiv.Perm (Fin n)` is a singleton and every permutation is optimal. -/
theorem optimaSet_eq_univ_of_le_one {n : ℕ} (hn : n ≤ 1) (F : Equiv.Perm (Fin n) → ℝ) :
    optimaSet F = Set.univ := by
  ext π
  simp only [mem_optimaSet_iff, Set.mem_univ, iff_true]
  intro σ
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  have hperm : Subsingleton (Equiv.Perm (Fin n)) := inferInstance
  rw [Subsingleton.elim σ π]

/-! ### 3. Permutation Move Operators (`sec:terminology`, `sec:landscapes`) -/

/-- Swap move exchanging positions `i` and `j` of a permutation `π`. -/
def swapMove {n : ℕ} (i j : Fin n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.swap i j * π

/-- Swapping a position with itself leaves `π` unchanged. -/
@[simp]
theorem swapMove_self {n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin n)) :
    swapMove i i π = π := by
  ext x
  simp [swapMove]

/-- Applying the same swap twice restores `π`. -/
@[simp]
theorem swapMove_involutive {n : ℕ} (i j : Fin n) (π : Equiv.Perm (Fin n)) :
    swapMove i j (swapMove i j π) = π := by
  simp [swapMove, ← mul_assoc]

private def insertFun {n : ℕ} (i j x : Fin n) : Fin n :=
  if x = i then j
  else if hij : i ≤ j then
    if hix : i < x ∧ x ≤ j then ⟨x.val - 1, by have := x.isLt; omega⟩
    else x
  else
    if hxi : j ≤ x ∧ x < i then ⟨x.val + 1, by have := i.isLt; simp only [Fin.lt_def] at hxi; omega⟩
    else x

private theorem insertFun_left_inv {n : ℕ} (i j x : Fin n) :
    insertFun j i (insertFun i j x) = x := by
  by_cases hxi : x = i
  · subst hxi
    simp [insertFun]
  · apply Fin.ext
    simp only [insertFun, hxi, ↓reduceIte]
    split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega

/-- Cyclic shift permutation moving position `i` to position `j` and shifting intermediate
positions by one slot toward `i`. -/
def insertPerm {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n) where
  toFun := insertFun i j
  invFun := insertFun j i
  left_inv := insertFun_left_inv i j
  right_inv := insertFun_left_inv j i

/-- `insertPerm i j` maps position `i` to position `j`. -/
@[simp]
theorem insertPerm_apply_eq {n : ℕ} (i j : Fin n) :
    insertPerm i j i = j := by
  simp [insertPerm, insertFun]

/-- Insertion move moving the component at position `i` to position `j` and shifting intermediate
positions by one slot toward `i` (under left multiplication on component-to-position maps). -/
def insertMove {n : ℕ} (i j : Fin n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  insertPerm i j * π

/-- Inserting from `i` to `i` is the identity move. -/
@[simp]
theorem insertMove_self {n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin n)) :
    insertMove i i π = π := by
  have hid : insertPerm i i = 1 := by
    ext x
    simp only [insertPerm, insertFun, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> omega
  simp [insertMove, hid]

/-- `insertMove i j` moves a component at position `i` to position `j`. -/
theorem insertMove_apply_eq {n : ℕ} (i j : Fin n) (π : Equiv.Perm (Fin n)) (c : Fin n)
    (hc : π c = i) :
    insertMove i j π c = j := by
  simp [insertMove, hc]

/-- Undoing an insertion from `i` to `j` via insertion from `j` to `i` restores `π`. -/
@[simp]
theorem insertMove_symm_cancel {n : ℕ} (i j : Fin n) (π : Equiv.Perm (Fin n)) :
    insertMove j i (insertMove i j π) = π := by
  have hinv : insertPerm j i * insertPerm i j = 1 := by
    ext x
    exact congrArg Fin.val (insertFun_left_inv i j x)
  simp [insertMove, ← mul_assoc, hinv]

private def invertFun {n : ℕ} (i j x : Fin n) : Fin n :=
  let a := min i.val j.val
  let b := max i.val j.val
  if h : a ≤ x.val ∧ x.val ≤ b then
    ⟨a + b - x.val, by have := i.isLt; have := j.isLt; omega⟩
  else x

private theorem invertFun_involutive {n : ℕ} (i j x : Fin n) :
    invertFun i j (invertFun i j x) = x := by
  apply Fin.ext
  dsimp only [invertFun]
  split_ifs <;> simp only at * <;> omega

/-- Block-reversal permutation reversing the contiguous segment between `min i j` and `max i j`. -/
def invertPerm {n : ℕ} (i j : Fin n) : Equiv.Perm (Fin n) where
  toFun := invertFun i j
  invFun := invertFun i j
  left_inv := invertFun_involutive i j
  right_inv := invertFun_involutive i j

/-- Inversion move reversing the contiguous block of positions between `i` and `j`. -/
def invertMove {n : ℕ} (i j : Fin n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  invertPerm i j * π

/-- Inverting a single-element segment `[i, i]` leaves `π` unchanged. -/
@[simp]
theorem invertMove_self {n : ℕ} (i : Fin n) (π : Equiv.Perm (Fin n)) :
    invertMove i i π = π := by
  have hid : invertPerm i i = 1 := by
    ext x
    dsimp only [invertPerm, invertFun, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
    simp only [min_self, max_self]
    split_ifs
    · simp only at *; omega
    · rfl
  simp [invertMove, hid]

/-- Applying the same block inversion twice restores `π`. -/
@[simp]
theorem invertMove_involutive {n : ℕ} (i j : Fin n) (π : Equiv.Perm (Fin n)) :
    invertMove i j (invertMove i j π) = π := by
  have hinv : invertPerm i j * invertPerm i j = 1 := by
    ext x
    exact congrArg Fin.val (invertFun_involutive i j x)
  simp [invertMove, ← mul_assoc, hinv]

/-- Scramble move permuting positions via an arbitrary permutation `σ`. -/
def scrambleMove {n : ℕ} (σ π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  σ * π

/-- Scrambling by the identity permutation leaves `π` unchanged. -/
@[simp]
theorem scrambleMove_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    scrambleMove 1 π = π := by
  simp [scrambleMove]

/-! ### 4. Transposition Distance and Pre-Flight Diagnostics (`eq:rho1`, `eq:fdc`) -/

/-- `IsTranspositionProd π σ k` asserts that `σ` is obtained from `π` by multiplying on the left
by a list of `k` transpositions. -/
def IsTranspositionProd {n : ℕ} (π σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ l : List (Equiv.Perm (Fin n)), l.length = k ∧ (∀ g ∈ l, g.IsSwap) ∧ l.prod * π = σ

/-- Definitional unfolding lemma for `IsTranspositionProd`. -/
theorem isTranspositionProd_def {n : ℕ} (π σ : Equiv.Perm (Fin n)) (k : ℕ) :
    IsTranspositionProd π σ k =
      ∃ l : List (Equiv.Perm (Fin n)), l.length = k ∧ (∀ g ∈ l, g.IsSwap) ∧ l.prod * π = σ := by
  rw [IsTranspositionProd]

/-- Every permutation `σ` is reachable from `π` by a finite sequence of transpositions. -/
theorem exists_isTranspositionProd {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    ∃ k : ℕ, IsTranspositionProd π σ k := by
  have hgen : ∀ τ : Equiv.Perm (Fin n),
      ∃ l : List (Equiv.Perm (Fin n)), (∀ g ∈ l, g.IsSwap) ∧ l.prod = τ := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨[], by simp, rfl⟩
    | swap_mul f x y hxy ih =>
      obtain ⟨l, hl, hprod⟩ := ih
      refine ⟨Equiv.swap x y :: l, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨x, y, hxy, rfl⟩
        · exact hl g hg'
      · simp [hprod]
  obtain ⟨l, hl, hprod⟩ := hgen (σ * π⁻¹)
  refine ⟨l.length, l, rfl, hl, ?_⟩
  rw [hprod, inv_mul_cancel_right]

/-- Minimum number of transpositions transforming `π` into `σ` (Cayley distance on `S_n`). -/
noncomputable def transpositionDist {n : ℕ} (π σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact Nat.find (exists_isTranspositionProd π σ)

/-- Witness list realizing `transpositionDist π σ`. -/
theorem transpositionDist_spec {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    IsTranspositionProd π σ (transpositionDist π σ) := by
  classical
  exact Nat.find_spec (exists_isTranspositionProd π σ)

/-- Any transposition sequence from `π` to `σ` has length at least `transpositionDist π σ`. -/
theorem transpositionDist_le {n : ℕ} {π σ : Equiv.Perm (Fin n)} {k : ℕ}
    (hk : IsTranspositionProd π σ k) :
    transpositionDist π σ ≤ k := by
  classical
  exact Nat.find_min' (exists_isTranspositionProd π σ) hk

/-- Distance from any permutation to itself is zero. -/
@[simp]
theorem transpositionDist_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    transpositionDist π π = 0 :=
  Nat.eq_zero_of_le_zero (transpositionDist_le ⟨[], rfl, by simp, by simp⟩)

/-- `transpositionDist π σ = 0` iff `π = σ`. -/
@[simp]
theorem transpositionDist_eq_zero_iff {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    transpositionDist π σ = 0 ↔ π = σ := by
  constructor
  · intro h0
    obtain ⟨l, hlen, _, hprod⟩ := transpositionDist_spec π σ
    rw [h0] at hlen
    cases l with
    | nil => simpa using hprod
    | cons _ _ => simp at hlen
  · rintro rfl
    exact transpositionDist_self π

private theorem reverse_prod_mul_prod_eq_one {n : ℕ} {l : List (Equiv.Perm (Fin n))}
    (hswap : ∀ g ∈ l, g.IsSwap) :
    l.reverse.prod * l.prod = 1 := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨x, y, _, rfl⟩ := hswap g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.IsSwap := fun g' hg' => hswap g' (List.mem_cons_of_mem _ hg')
    simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    calc
      (gs.reverse.prod * Equiv.swap x y) * (Equiv.swap x y * gs.prod)
          = gs.reverse.prod * (Equiv.swap x y * (Equiv.swap x y * gs.prod)) := by
            simp [mul_assoc]
      _ = gs.reverse.prod * gs.prod := by simp [← mul_assoc]
      _ = 1 := ih hgs

/-- Transposition distance is symmetric. -/
theorem transpositionDist_symm {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    transpositionDist π σ = transpositionDist σ π := by
  suffices h : ∀ a b : Equiv.Perm (Fin n), transpositionDist a b ≤ transpositionDist b a from
    le_antisymm (h π σ) (h σ π)
  intro a b
  obtain ⟨l, hlen, hswap, hprod⟩ := transpositionDist_spec b a
  refine transpositionDist_le ⟨l.reverse, by simp [hlen], ?_, ?_⟩
  · intro g hg
    exact hswap g (List.mem_reverse.mp hg)
  · calc
      l.reverse.prod * a = l.reverse.prod * (l.prod * b) := by rw [hprod]
      _ = (l.reverse.prod * l.prod) * b := by rw [mul_assoc]
      _ = b := by rw [reverse_prod_mul_prod_eq_one hswap, one_mul]

/-- Transposition distance satisfies the triangle inequality. -/
theorem transpositionDist_triangle {n : ℕ} (π σ ρ : Equiv.Perm (Fin n)) :
    transpositionDist π ρ ≤ transpositionDist π σ + transpositionDist σ ρ := by
  obtain ⟨l₁, hlen₁, hswap₁, hprod₁⟩ := transpositionDist_spec π σ
  obtain ⟨l₂, hlen₂, hswap₂, hprod₂⟩ := transpositionDist_spec σ ρ
  refine transpositionDist_le ⟨l₂ ++ l₁, by simp [hlen₁, hlen₂, Nat.add_comm], ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg₂ | hg₁
    · exact hswap₂ g hg₂
    · exact hswap₁ g hg₁
  · simp [mul_assoc, hprod₁, hprod₂]

/-- Multiplying by a non-trivial transposition `Equiv.swap a b` (`a ≠ b`) moves by distance `1`. -/
theorem transpositionDist_swap_mul {n : ℕ} {a b : Fin n} (hab : a ≠ b) (π : Equiv.Perm (Fin n)) :
    transpositionDist π (Equiv.swap a b * π) = 1 := by
  have hle : transpositionDist π (Equiv.swap a b * π) ≤ 1 := by
    refine transpositionDist_le ⟨[Equiv.swap a b], rfl, ?_, by simp⟩
    intro g hg
    rcases List.mem_singleton.mp hg with rfl
    exact ⟨a, b, hab, rfl⟩
  have hne : transpositionDist π (Equiv.swap a b * π) ≠ 0 := by
    intro h0
    have heq : π = Equiv.swap a b * π := (transpositionDist_eq_zero_iff _ _).1 h0
    have hswap1 : Equiv.swap a b = 1 := by
      have := congrArg (· * π⁻¹) heq
      simpa using this.symm
    exact hab (by simpa using (congrArg (fun f => f a) hswap1).symm)
  omega

/-- Minimum transposition distance `d(π, Ω)` from `π` to a nonempty finite target set `Ω`. -/
noncomputable def setDist {n : ℕ} (Ω : Finset (Equiv.Perm (Fin n))) (hΩ : Ω.Nonempty)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  Ω.inf' hΩ (fun ω => transpositionDist π ω)

/-- Definitional unfolding lemma for `setDist`. -/
theorem setDist_def {n : ℕ} (Ω : Finset (Equiv.Perm (Fin n))) (hΩ : Ω.Nonempty)
    (π : Equiv.Perm (Fin n)) :
    setDist Ω hΩ π = Ω.inf' hΩ (fun ω => transpositionDist π ω) := by
  rw [setDist]

/-- Minimum transposition distance `d(π, Ω)` from `π` to the global optimum set
`Ω = optimaSet F`. -/
noncomputable def optimaDist {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : ℕ :=
  setDist (optimaFinset F) (optimaFinset_nonempty F) π

/-- Definitional unfolding lemma for `optimaDist`. -/
theorem optimaDist_def {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    optimaDist F π = setDist (optimaFinset F) (optimaFinset_nonempty F) π := by
  rw [optimaDist]

/-- Best-scoring subset of a nonempty frozen probe sample (`Eq. (4)`). -/
noncomputable def frozenProbeOptima {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact probe.filter (fun π => F π = probe.sup' hprobe F)

/-- Definitional unfolding lemma for `frozenProbeOptima`. -/
theorem frozenProbeOptima_def {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty) :
    frozenProbeOptima F probe hprobe =
      @Finset.filter (Equiv.Perm (Fin n)) (fun π => F π = probe.sup' hprobe F)
        (Classical.decPred _) probe := by
  classical
  rfl

/-- Membership in `frozenProbeOptima F probe hprobe`. -/
@[simp]
theorem mem_frozenProbeOptima_iff {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty)
    (π : Equiv.Perm (Fin n)) :
    π ∈ frozenProbeOptima F probe hprobe ↔ π ∈ probe ∧ F π = probe.sup' hprobe F := by
  classical
  simp [frozenProbeOptima]

/-- The best frozen probe subset is nonempty whenever the probe is nonempty. -/
theorem frozenProbeOptima_nonempty {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty) :
    (frozenProbeOptima F probe hprobe).Nonempty := by
  obtain ⟨π, hπ, hmax⟩ := Finset.exists_max_image probe F hprobe
  refine ⟨π, (mem_frozenProbeOptima_iff F probe hprobe π).2 ⟨hπ, ?_⟩⟩
  exact le_antisymm (Finset.le_sup' F hπ)
    ((Finset.sup'_le_iff hprobe F).2 fun σ hσ => hmax σ hσ)

/-- When the probe enumerates all of `Equiv.Perm (Fin n)`, `frozenProbeOptima` agrees with
`optimaFinset F`. -/
theorem frozenProbeOptima_univ_eq {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    frozenProbeOptima F Finset.univ Finset.univ_nonempty = optimaFinset F := by
  ext π
  rw [mem_frozenProbeOptima_iff, mem_optimaFinset_iff, mem_optimaSet_iff_eq_maxFitness]
  simp [maxFitness]

/-- Minimum transposition distance from `π` to the best frozen probe sample `frozenProbeOptima`. -/
noncomputable def proxyOptimaDist {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  setDist (frozenProbeOptima F probe hprobe) (frozenProbeOptima_nonempty F probe hprobe) π

/-- Definitional unfolding lemma for `proxyOptimaDist`. -/
theorem proxyOptimaDist_def {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty)
    (π : Equiv.Perm (Fin n)) :
    proxyOptimaDist F probe hprobe π =
      setDist (frozenProbeOptima F probe hprobe)
        (frozenProbeOptima_nonempty F probe hprobe) π := by
  rw [proxyOptimaDist]

/-- On the exhaustive probe `Finset.univ`, `proxyOptimaDist` coincides with `optimaDist`. -/
theorem proxyOptimaDist_univ_eq {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    proxyOptimaDist F Finset.univ Finset.univ_nonempty π = optimaDist F π := by
  simp only [proxyOptimaDist, optimaDist, setDist, frozenProbeOptima_univ_eq]

/-- Sample arithmetic mean over a finite set `S`. -/
noncomputable def sampleMean {ι : Type*} (S : Finset ι) (X : ι → ℝ) : ℝ :=
  (∑ i ∈ S, X i) / (S.card : ℝ)

/-- Definitional unfolding lemma for `sampleMean`. -/
theorem sampleMean_def {ι : Type*} (S : Finset ι) (X : ι → ℝ) :
    sampleMean S X = (∑ i ∈ S, X i) / (S.card : ℝ) := by
  rw [sampleMean]

/-- Centered sample cross-product `∑_{i ∈ S} (X i - X̄)(Y i - Ȳ)`. -/
noncomputable def sampleCov {ι : Type*} (S : Finset ι) (X Y : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (X i - sampleMean S X) * (Y i - sampleMean S Y)

/-- Definitional unfolding lemma for `sampleCov`. -/
theorem sampleCov_def {ι : Type*} (S : Finset ι) (X Y : ι → ℝ) :
    sampleCov S X Y = ∑ i ∈ S, (X i - sampleMean S X) * (Y i - sampleMean S Y) := by
  rw [sampleCov]

/-- Centered sample sum of squares `∑_{i ∈ S} (X i - X̄)^2`. -/
noncomputable def sampleSS {ι : Type*} (S : Finset ι) (X : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (X i - sampleMean S X) ^ 2

/-- Definitional unfolding lemma for `sampleSS`. -/
theorem sampleSS_def {ι : Type*} (S : Finset ι) (X : ι → ℝ) :
    sampleSS S X = ∑ i ∈ S, (X i - sampleMean S X) ^ 2 := by
  rw [sampleSS]

/-- Sample Pearson correlation coefficient `corr_S(X, Y)` (totalized to `0` when either observable
has zero variance on `S`). -/
noncomputable def pearsonCorr {ι : Type*} (S : Finset ι) (X Y : ι → ℝ) : ℝ :=
  sampleCov S X Y / Real.sqrt (sampleSS S X * sampleSS S Y)

/-- Definitional unfolding lemma for `pearsonCorr`. -/
theorem pearsonCorr_def {ι : Type*} (S : Finset ι) (X Y : ι → ℝ) :
    pearsonCorr S X Y = sampleCov S X Y / Real.sqrt (sampleSS S X * sampleSS S Y) := by
  rw [pearsonCorr]

/-- When both observables have positive variance on `S`, Pearson correlation lies in `[-1, 1]`. -/
theorem abs_pearsonCorr_le_one {ι : Type*} (S : Finset ι) (X Y : ι → ℝ)
    (hX : 0 < sampleSS S X) (hY : 0 < sampleSS S Y) :
    |pearsonCorr S X Y| ≤ 1 := by
  have hprod : 0 < sampleSS S X * sampleSS S Y := mul_pos hX hY
  have hsqrt_pos : 0 < Real.sqrt (sampleSS S X * sampleSS S Y) := Real.sqrt_pos.2 hprod
  have hcs : (sampleCov S X Y) ^ 2 ≤ sampleSS S X * sampleSS S Y :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun i => X i - sampleMean S X) (fun i => Y i - sampleMean S Y)
  have habs_le : |sampleCov S X Y| ≤ Real.sqrt (sampleSS S X * sampleSS S Y) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  rw [pearsonCorr, abs_div, abs_of_pos hsqrt_pos]
  exact (div_le_one hsqrt_pos).2 habs_le

/-- One-move fitness autocorrelation `ρ₁(o) = corr(F(π), F(o(π)))` over an indexed sample
`pairs : ι → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)` on `S : Finset ι`, preserving sample
multiplicity under sampling with replacement (`Eq. (3)`). -/
noncomputable def oneMoveAutocorr {n : ℕ} {ι : Type*} (F : Equiv.Perm (Fin n) → ℝ)
    (S : Finset ι) (pairs : ι → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ :=
  pearsonCorr S (fun i => F (pairs i).1) (fun i => F (pairs i).2)

/-- Definitional unfolding lemma for `oneMoveAutocorr`. -/
theorem oneMoveAutocorr_def {n : ℕ} {ι : Type*} (F : Equiv.Perm (Fin n) → ℝ)
    (S : Finset ι) (pairs : ι → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    oneMoveAutocorr F S pairs =
      pearsonCorr S (fun i => F (pairs i).1) (fun i => F (pairs i).2) := by
  rw [oneMoveAutocorr]

/-- One-move autocorrelation lies in `[-1, 1]` whenever parent and child fitnesses have positive
sample variance. -/
theorem abs_oneMoveAutocorr_le_one {n : ℕ} {ι : Type*} (F : Equiv.Perm (Fin n) → ℝ)
    (S : Finset ι) (pairs : ι → Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (h1 : 0 < sampleSS S (fun i => F (pairs i).1))
    (h2 : 0 < sampleSS S (fun i => F (pairs i).2)) :
    |oneMoveAutocorr F S pairs| ≤ 1 :=
  abs_pearsonCorr_le_one S (fun i => F (pairs i).1) (fun i => F (pairs i).2) h1 h2

/-- Exact fitness-distance correlation `FDC = corr(F(π), d(π, Ω))` with respect to `optimaSet F`
over a distinct probe set `probe` (`Eq. (4)`). -/
noncomputable def fitnessDistanceCorr {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) : ℝ :=
  pearsonCorr probe F (fun π => (optimaDist F π : ℝ))

/-- Definitional unfolding lemma for `fitnessDistanceCorr`. -/
theorem fitnessDistanceCorr_def {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) :
    fitnessDistanceCorr F probe = pearsonCorr probe F (fun π => (optimaDist F π : ℝ)) := by
  rw [fitnessDistanceCorr]

/-- Exact `FDC` lies in `[-1, 1]` whenever fitness and distance have positive variance on
`probe`. -/
theorem abs_fitnessDistanceCorr_le_one {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n)))
    (hF : 0 < sampleSS probe F) (hd : 0 < sampleSS probe (fun π => (optimaDist F π : ℝ))) :
    |fitnessDistanceCorr F probe| ≤ 1 :=
  abs_pearsonCorr_le_one probe F (fun π => (optimaDist F π : ℝ)) hF hd

/-- Proxy fitness-distance correlation `FDC` using the best frozen probe sample
`frozenProbeOptima F probe hprobe` in place of `optimaSet F` (`Eq. (4)`). -/
noncomputable def proxyFitnessDistanceCorr {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty) : ℝ :=
  pearsonCorr probe F (fun π => (proxyOptimaDist F probe hprobe π : ℝ))

/-- Definitional unfolding lemma for `proxyFitnessDistanceCorr`. -/
theorem proxyFitnessDistanceCorr_def {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty) :
    proxyFitnessDistanceCorr F probe hprobe =
      pearsonCorr probe F (fun π => (proxyOptimaDist F probe hprobe π : ℝ)) := by
  rw [proxyFitnessDistanceCorr]

/-- Proxy `FDC` lies in `[-1, 1]` whenever fitness and proxy distance have positive variance on
`probe`. -/
theorem abs_proxyFitnessDistanceCorr_le_one {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ)
    (probe : Finset (Equiv.Perm (Fin n))) (hprobe : probe.Nonempty)
    (hF : 0 < sampleSS probe F)
    (hd : 0 < sampleSS probe (fun π => (proxyOptimaDist F probe hprobe π : ℝ))) :
    |proxyFitnessDistanceCorr F probe hprobe| ≤ 1 :=
  abs_pearsonCorr_le_one probe F (fun π => (proxyOptimaDist F probe hprobe π : ℝ)) hF hd

/-- On the exhaustive probe `Finset.univ`, `proxyFitnessDistanceCorr` equals exact
`fitnessDistanceCorr`. -/
theorem proxyFitnessDistanceCorr_univ_eq {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    proxyFitnessDistanceCorr F Finset.univ Finset.univ_nonempty =
      fitnessDistanceCorr F Finset.univ := by
  simp only [proxyFitnessDistanceCorr, fitnessDistanceCorr, proxyOptimaDist_univ_eq]

end Papers.arxiv_2608_08344
