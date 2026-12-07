module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmytro Karvatskyi, "Topological, metric and fractal properties of one family of self-similar sets",
arXiv:2603.07575 (v1), https://arxiv.org/abs/2603.07575. Original paper copyright (c) 2026
Dmytro Karvatskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
public import Mathlib.Analysis.Convex.Hull

/-!
# Homogeneous Cantorval Family: Digit Sets, Iterated Function Systems, and Core Sets

This module formalizes the foundational definitions and attractor equivalence for the
one-parameter family of homogeneous self-similar sets $K_l \subseteq \mathbb{R}$ ($l \in
\mathbb{N}$)
studied in Section 3 of Dmytro Karvatskyi, *Topological, metric and fractal properties of one family
of self-similar sets* (`arXiv:2603.07575v2`).

## Main declarations

- `Papers.arxiv_2603_07575.cantorvalDigit`, `Papers.arxiv_2603_07575.cantorvalDigitFinset`:
  the $(2l + 2)$-element digit set $T_l = \{0, 2, \dots, 2l, 2l + 1, 2l + 3, \dots, 4l + 1\}$ with
  strict monotonicity, exact cardinality $2l + 2$, parity-interval membership characterization,
  complement symmetry $4l + 1 - d \in T_l$, and Guthrie--Nymann specialization
  $T_1 = \{0, 2, 3, 5\}$.
- `Papers.arxiv_2603_07575.cantorvalIFS`,
  `Papers.arxiv_2603_07575.isContractingSimilarity_cantorvalIFS`,
  `Papers.arxiv_2603_07575.sum_ratio_cantorvalIFS`,
  `Papers.arxiv_2603_07575.similarityDim_cantorvalIFS`: the homogeneous iterated function system
  $\Psi_l = \{\psi_i\}_{i = 0}^{2l + 1}$ with $\psi_i(x) = (x + d_i) / (2l + 2)$, contraction
  ratio $1 / (2l + 2)$, and similarity dimension $1$.
- `Papers.arxiv_2603_07575.cantorvalSet`, `Papers.arxiv_2603_07575.cantorvalSet_eq_attractor`,
  `Papers.arxiv_2603_07575.iUnion_image_cantorvalIFS`,
  `Papers.arxiv_2603_07575.isCompact_cantorvalSet`: the $(2l + 2)$-adic set
  $K_l = \{\sum_{n = 0}^{\infty} \varepsilon_n / (2l + 2)^{n + 1} : \varepsilon_n \in T_l\}$ and
  its coincidence with the unique nonempty compact Hutchinson attractor of $\Psi_l$.
- `Papers.arxiv_2603_07575.cantorvalSeries`, `Papers.arxiv_2603_07575.cantorvalHull`,
  `Papers.arxiv_2603_07575.cantorvalCoreInterval`: the multigeometric series $(z_n)_{n \in
  \mathbb{N}}$, convex hull interval $H_l = [0, (4l + 1) / (2l + 1)]$, and central core interval
  $I_l = [2l / (2l + 1), 1] \subseteq H_l$.

## Source correspondence

- `arXiv:2603.07575v2`, Section 3 definitions ($T_l$, $\Psi_l$, $K_l$, $\sum z_n$, $H_l$, $I_l$):
  `Papers.arxiv_2603_07575.cantorvalDigit`, `Papers.arxiv_2603_07575.cantorvalDigitFinset`,
  `Papers.arxiv_2603_07575.cantorvalIFS`, `Papers.arxiv_2603_07575.cantorvalSet`,
  `Papers.arxiv_2603_07575.cantorvalSeries`, `Papers.arxiv_2603_07575.cantorvalHull`,
  `Papers.arxiv_2603_07575.cantorvalCoreInterval`,
  `Papers.arxiv_2603_07575.cantorvalSet_eq_attractor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_07575

open Dynamics Filter Metric Set
open scoped NNReal Topology

/-! ### Section 1: Digit Set $T_l$ and Parity-Interval Structure -/

section DigitSet

/-- The $i$-th digit ($0 \le i < 2l + 2$) of the digit set
$T_l = \{0, 2, \dots, 2l, 2l + 1, 2l + 3, \dots, 4l + 1\}$, equal to $2i$ for $i \le l$ and
$2i - 1$ for $l < i$. Under $1$-based indexing $k = i + 1 \in \{1, \dots, 2l + 2\}$, this equals
$2k - 2$ for $1 \le k \le l + 1$ and $2k - 3$ for $l + 2 \le k \le 2l + 2$. -/
@[expose] def cantorvalDigit (l : ℕ) (i : Fin (2 * l + 2)) : ℕ :=
  if i.1 ≤ l then 2 * i.1 else 2 * i.1 - 1

lemma cantorvalDigit_def (l : ℕ) (i : Fin (2 * l + 2)) :
    cantorvalDigit l i = if i.1 ≤ l then 2 * i.1 else 2 * i.1 - 1 := rfl

lemma cantorvalDigit_of_le {l : ℕ} {i : Fin (2 * l + 2)} (hi : i.1 ≤ l) :
    cantorvalDigit l i = 2 * i.1 := by
  simp [cantorvalDigit, hi]

lemma cantorvalDigit_of_gt {l : ℕ} {i : Fin (2 * l + 2)} (hi : l < i.1) :
    cantorvalDigit l i = 2 * i.1 - 1 := by
  simp [cantorvalDigit, Nat.not_le.mpr hi]

/-- Formula for `Papers.arxiv_2603_07575.cantorvalDigit` in terms of the $1$-based index $i + 1$
on the lower half $i \le l$ ($1 \le i + 1 \le l + 1$). -/
lemma cantorvalDigit_eq_two_mul_succ_sub_two {l : ℕ} {i : Fin (2 * l + 2)} (hi : i.1 ≤ l) :
    cantorvalDigit l i = 2 * (i.1 + 1) - 2 := by
  rw [cantorvalDigit_of_le hi]
  omega

/-- Formula for `Papers.arxiv_2603_07575.cantorvalDigit` in terms of the $1$-based index $i + 1$
on the upper half $l + 1 \le i$ ($l + 2 \le i + 1 \le 2l + 2$). -/
lemma cantorvalDigit_eq_two_mul_succ_sub_three {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : l + 1 ≤ i.1) :
    cantorvalDigit l i = 2 * (i.1 + 1) - 3 := by
  rw [cantorvalDigit_of_gt (by omega)]
  omega

@[simp]
lemma cantorvalDigit_zero (l : ℕ) : cantorvalDigit l 0 = 0 := by
  simp [cantorvalDigit]

@[simp]
lemma cantorvalDigit_last (l : ℕ) : cantorvalDigit l ⟨2 * l + 1, by omega⟩ = 4 * l + 1 := by
  rw [cantorvalDigit_of_gt (by dsimp; omega)]
  dsimp
  omega

lemma cantorvalDigit_le (l : ℕ) (i : Fin (2 * l + 2)) :
    cantorvalDigit l i ≤ 4 * l + 1 := by
  rw [cantorvalDigit_def]
  split_ifs <;> omega

/-- Order-reversing involution identity $d_{2l + 1 - i} = 4l + 1 - d_i$ on `Fin (2 * l + 2)`. -/
lemma cantorvalDigit_rev (l : ℕ) (i : Fin (2 * l + 2)) :
    cantorvalDigit l i.rev = 4 * l + 1 - cantorvalDigit l i := by
  simp only [cantorvalDigit_def, Fin.val_rev]
  split_ifs <;> omega

/-- The digit map `Papers.arxiv_2603_07575.cantorvalDigit l` is strictly increasing on
`Fin (2 * l + 2)`. -/
theorem strictMono_cantorvalDigit (l : ℕ) : StrictMono (cantorvalDigit l) := by
  intro i j hij
  change i.1 < j.1 at hij
  simp only [cantorvalDigit_def]
  split_ifs <;> omega

/-- The digit map `Papers.arxiv_2603_07575.cantorvalDigit l` is injective. -/
theorem injective_cantorvalDigit (l : ℕ) : Function.Injective (cantorvalDigit l) :=
  (strictMono_cantorvalDigit l).injective

/-- The finite digit set $T_l = \{0, 2, 4, \dots, 2l, 2l + 1, 2l + 3, \dots, 4l + 1\}$ of
cardinality $2l + 2$. -/
@[expose] def cantorvalDigitFinset (l : ℕ) : Finset ℕ :=
  Finset.univ.image (cantorvalDigit l)

lemma cantorvalDigitFinset_def (l : ℕ) :
    cantorvalDigitFinset l = Finset.univ.image (cantorvalDigit l) := rfl

lemma cantorvalDigit_mem_cantorvalDigitFinset (l : ℕ) (i : Fin (2 * l + 2)) :
    cantorvalDigit l i ∈ cantorvalDigitFinset l :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The digit set $T_l$ has exact cardinality $2l + 2$. -/
@[simp]
theorem card_cantorvalDigitFinset (l : ℕ) :
    (cantorvalDigitFinset l).card = 2 * l + 2 := by
  rw [cantorvalDigitFinset_def, Finset.card_image_of_injective _ (injective_cantorvalDigit l),
    Finset.card_fin]

/-- Exact parity-interval characterization of membership in
`Papers.arxiv_2603_07575.cantorvalDigitFinset`: $d \in T_l$ if and only if either $d \le 2l$ is
even or $2l + 1 \le d \le 4l + 1$ is odd. -/
@[simp, grind =]
theorem mem_cantorvalDigitFinset_iff {l d : ℕ} :
    d ∈ cantorvalDigitFinset l ↔
      (d ≤ 2 * l ∧ Even d) ∨ (2 * l + 1 ≤ d ∧ d ≤ 4 * l + 1 ∧ Odd d) := by
  rw [cantorvalDigitFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases hi : i.1 ≤ l
    · left
      rw [cantorvalDigit_of_le hi]
      exact ⟨by omega, even_two_mul i.1⟩
    · right
      have hi' : l + 1 ≤ i.1 := by omega
      have hsub : 2 * i.1 - 1 = 2 * (i.1 - 1) + 1 := by omega
      rw [cantorvalDigit_of_gt (by omega), hsub]
      exact ⟨by omega, by omega, odd_two_mul_add_one (i.1 - 1)⟩
  · rintro (⟨hd, k, rfl⟩ | ⟨hd1, hd2, k, rfl⟩)
    · refine ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [cantorvalDigit_of_le (by dsimp; omega)]
      dsimp
      omega
    · refine ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [cantorvalDigit_of_gt (by dsimp; omega)]
      dsimp
      omega

lemma zero_mem_cantorvalDigitFinset (l : ℕ) : 0 ∈ cantorvalDigitFinset l := by
  simp

lemma two_mul_mem_cantorvalDigitFinset (l : ℕ) : 2 * l ∈ cantorvalDigitFinset l := by
  simp

lemma two_mul_add_one_mem_cantorvalDigitFinset (l : ℕ) :
    2 * l + 1 ∈ cantorvalDigitFinset l := by
  rw [mem_cantorvalDigitFinset_iff]
  exact Or.inr ⟨le_rfl, by omega, odd_two_mul_add_one l⟩

lemma four_mul_add_one_mem_cantorvalDigitFinset (l : ℕ) :
    4 * l + 1 ∈ cantorvalDigitFinset l := by
  rw [mem_cantorvalDigitFinset_iff]
  exact Or.inr ⟨by omega, le_rfl, ⟨2 * l, by omega⟩⟩

lemma le_of_mem_cantorvalDigitFinset {l d : ℕ} (hd : d ∈ cantorvalDigitFinset l) :
    d ≤ 4 * l + 1 := by
  rcases mem_cantorvalDigitFinset_iff.mp hd with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

/-- Complement symmetry of $T_l$: if $d \in T_l$, then $4l + 1 - d \in T_l$. -/
theorem sub_mem_cantorvalDigitFinset {l d : ℕ} (hd : d ∈ cantorvalDigitFinset l) :
    4 * l + 1 - d ∈ cantorvalDigitFinset l := by
  rw [cantorvalDigitFinset_def, Finset.mem_image] at hd ⊢
  rcases hd with ⟨i, -, rfl⟩
  exact ⟨i.rev, Finset.mem_univ _, cantorvalDigit_rev l i⟩

/-- For $l = 1$ (the Guthrie--Nymann family), the digit set $T_1$ equals $\{0, 2, 3, 5\}$. -/
theorem cantorvalDigitFinset_one : cantorvalDigitFinset 1 = {0, 2, 3, 5} := by
  decide

end DigitSet

/-! ### Section 2: Homogeneous Iterated Function System $\Psi_l$ -/

section IFS

/-- The $i$-th branch $\psi_i(x) = (x + d_i) / (2l + 2)$ of the homogeneous iterated function
system $\Psi_l$ on $\mathbb{R}$, where $d_i$ is
`Papers.arxiv_2603_07575.cantorvalDigit l i`. -/
noncomputable def cantorvalIFS (l : ℕ) (i : Fin (2 * l + 2)) (x : ℝ) : ℝ :=
  (x + (cantorvalDigit l i : ℝ)) / (2 * l + 2 : ℝ)

lemma cantorvalIFS_def (l : ℕ) (i : Fin (2 * l + 2)) (x : ℝ) :
    cantorvalIFS l i x = (x + (cantorvalDigit l i : ℝ)) / (2 * l + 2 : ℝ) := by
  rfl

@[simp, grind =]
lemma cantorvalIFS_apply (l : ℕ) (i : Fin (2 * l + 2)) (x : ℝ) :
    cantorvalIFS l i x = (x + (cantorvalDigit l i : ℝ)) / (2 * l + 2 : ℝ) := by
  rfl

/-- Evaluation of $\psi_i(x)$ in $1$-based index form $(x + (2(i + 1) - 2)) / (2l + 2)$ for
$i \le l$ ($1 \le i + 1 \le l + 1$). -/
theorem cantorvalIFS_of_le {l : ℕ} {i : Fin (2 * l + 2)} (hi : i.1 ≤ l) (x : ℝ) :
    cantorvalIFS l i x = (x + (2 * (i.1 + 1 : ℝ) - 2)) / (2 * l + 2 : ℝ) := by
  rw [cantorvalIFS_apply, cantorvalDigit_of_le hi]
  push_cast
  ring

/-- Evaluation of $\psi_i(x)$ in $1$-based index form $(x + (2(i + 1) - 3)) / (2l + 2)$ for
$l + 1 \le i$ ($l + 2 \le i + 1 \le 2l + 2$). -/
theorem cantorvalIFS_of_ge {l : ℕ} {i : Fin (2 * l + 2)} (hi : l + 1 ≤ i.1) (x : ℝ) :
    cantorvalIFS l i x = (x + (2 * (i.1 + 1 : ℝ) - 3)) / (2 * l + 2 : ℝ) := by
  have h1 : 1 ≤ 2 * i.1 := by omega
  rw [cantorvalIFS_apply, cantorvalDigit_of_gt (by omega), Nat.cast_sub h1]
  push_cast
  ring

/-- Representation of `Papers.arxiv_2603_07575.cantorvalIFS l` via `Dynamics.affineSimIFS`. -/
theorem cantorvalIFS_eq_affineSimIFS (l : ℕ) :
    cantorvalIFS l =
      affineSimIFS (fun _ : Fin (2 * l + 2) ↦ 1 / (2 * l + 2 : ℝ))
        (fun i : Fin (2 * l + 2) ↦ (cantorvalDigit l i : ℝ) / (2 * l + 2 : ℝ)) := by
  ext i x
  simp only [cantorvalIFS_apply, affineSimIFS_apply]
  ring

/-- Each branch of `Papers.arxiv_2603_07575.cantorvalIFS l` is a contracting similarity on
$\mathbb{R}$ with contraction ratio $1 / (2l + 2)$. -/
theorem isContractingSimilarity_cantorvalIFS (l : ℕ) (i : Fin (2 * l + 2)) :
    IsContractingSimilarity (1 / (2 * l + 2 : ℝ)) (cantorvalIFS l i) := by
  have hB : (2 : ℝ) ≤ (2 * l + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * l + 2)
  refine ⟨by positivity, div_lt_one (by positivity) |>.mpr (by linarith), fun x y ↦ ?_⟩
  rw [cantorvalIFS_apply, cantorvalIFS_apply, Real.dist_eq, Real.dist_eq,
    show (x + (cantorvalDigit l i : ℝ)) / (2 * l + 2 : ℝ) -
      (y + (cantorvalDigit l i : ℝ)) / (2 * l + 2 : ℝ) =
        (1 / (2 * l + 2 : ℝ)) * (x - y) by ring,
    abs_mul, abs_of_pos (by positivity)]

/-- `Papers.arxiv_2603_07575.cantorvalIFS l` is a hyperbolic iterated function system on
$\mathbb{R}$. -/
theorem isHyperbolicIFS_cantorvalIFS (l : ℕ) : IsHyperbolicIFS (cantorvalIFS l) :=
  isHyperbolicIFS_of_isContractingSimilarity (isContractingSimilarity_cantorvalIFS l)

/-- The sum of the contraction ratios of `Papers.arxiv_2603_07575.cantorvalIFS l` equals
$1$. -/
theorem sum_ratio_cantorvalIFS (l : ℕ) :
    ∑ _ : Fin (2 * l + 2), (1 / (2 * l + 2 : ℝ)) = 1 := by
  have hne : (2 * l + 2 : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, mul_one_div, div_self hne]

/-- The Moran similarity dimension of `Papers.arxiv_2603_07575.cantorvalIFS l` equals $1$. -/
theorem similarityDim_cantorvalIFS (l : ℕ) :
    similarityDim (fun _ : Fin (2 * l + 2) ↦ 1 / (2 * l + 2 : ℝ)) = 1 := by
  symm
  refine eq_similarityDim_of_sum_rpow_eq_one
    (fun i ↦ (isContractingSimilarity_cantorvalIFS l i).pos)
    (fun i ↦ (isContractingSimilarity_cantorvalIFS l i).lt_one) zero_le_one ?_
  simpa using sum_ratio_cantorvalIFS l

end IFS

/-! ### Section 3: Self-Similar Set $K_l$, Attractor Equivalence, and Core Intervals -/

section CantorvalSet

/-- The homogeneous self-similar set
$K_l = \left\{\sum_{n = 0}^{\infty} \varepsilon_n / (2l + 2)^{n + 1} :
(\varepsilon_n) \in T_l^{\mathbb{N}}\right\}$. -/
def cantorvalSet (l : ℕ) : Set ℝ :=
  {x : ℝ | ∃ ε : ℕ → ℕ, (∀ n, ε n ∈ cantorvalDigitFinset l) ∧
    x = ∑' n : ℕ, (ε n : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1))}

lemma cantorvalSet_def (l : ℕ) :
    cantorvalSet l =
      {x : ℝ | ∃ ε : ℕ → ℕ, (∀ n, ε n ∈ cantorvalDigitFinset l) ∧
        x = ∑' n : ℕ, (ε n : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1))} := by
  rfl

@[simp, grind =]
lemma mem_cantorvalSet_iff {l : ℕ} {x : ℝ} :
    x ∈ cantorvalSet l ↔ ∃ ε : ℕ → ℕ, (∀ n, ε n ∈ cantorvalDigitFinset l) ∧
      x = ∑' n : ℕ, (ε n : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1)) := Iff.rfl

/-- Every bounded digit sequence yields a summable $(2l + 2)$-adic series. -/
theorem summable_div_pow_two_mul_add_two (l : ℕ) {ε : ℕ → ℕ} {M : ℕ}
    (hε : ∀ n, ε n ≤ M) :
    Summable fun n : ℕ ↦ (ε n : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1)) := by
  have hB : (2 : ℝ) ≤ (2 * l + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * l + 2)
  have hr0 : (0 : ℝ) ≤ 1 / (2 * l + 2 : ℝ) := by positivity
  have hr1 : 1 / (2 * l + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity)
    (fun n ↦ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hε n)) (by positivity)).trans_eq ?_)
    (((summable_geometric_of_lt_one hr0 hr1).mul_left ((M : ℝ) / (2 * l + 2 : ℝ))))
  rw [pow_succ', ← div_div, one_div_pow, div_eq_mul_one_div]

lemma summable_of_mem_cantorvalDigitFinset {l : ℕ} {ε : ℕ → ℕ}
    (hε : ∀ n, ε n ∈ cantorvalDigitFinset l) :
    Summable fun n : ℕ ↦ (ε n : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1)) :=
  summable_div_pow_two_mul_add_two l fun n ↦ le_of_mem_cantorvalDigitFinset (hε n)

/-- Explicit $(2l + 2)$-adic series evaluation of `Dynamics.simCodingMap (cantorvalIFS l)`. -/
theorem simCodingMap_cantorvalIFS_apply (l : ℕ) (ω : ℕ → Fin (2 * l + 2)) :
    simCodingMap (cantorvalIFS l) ω =
      ∑' n : ℕ, (cantorvalDigit l (ω n) : ℝ) / ((2 * l + 2 : ℝ) ^ (n + 1)) := by
  have hr0 : ∀ _ : Fin (2 * l + 2), (0 : ℝ) < 1 / (2 * l + 2 : ℝ) :=
    fun i ↦ (isContractingSimilarity_cantorvalIFS l i).pos
  have hr1 : ∀ _ : Fin (2 * l + 2), 1 / (2 * l + 2 : ℝ) < 1 :=
    fun i ↦ (isContractingSimilarity_cantorvalIFS l i).lt_one
  have hne : (2 * l + 2 : ℝ) ≠ 0 := by positivity
  rw [cantorvalIFS_eq_affineSimIFS l, simCodingMap_affineSimIFS hr0 hr1, affineSimCodingMap_def]
  congr 1
  ext n
  rw [Finset.prod_const, Finset.card_range, one_div_pow, pow_succ']
  field_simp

/-- The $(2l + 2)$-adic set `Papers.arxiv_2603_07575.cantorvalSet l` equals the range of
`Dynamics.simCodingMap (cantorvalIFS l)`. -/
theorem cantorvalSet_eq_range_simCodingMap (l : ℕ) :
    cantorvalSet l = Set.range (simCodingMap (cantorvalIFS l)) := by
  ext x
  simp only [mem_cantorvalSet_iff, mem_range, simCodingMap_cantorvalIFS_apply]
  constructor
  · rintro ⟨ε, hε, rfl⟩
    have hex : ∀ n, ∃ i : Fin (2 * l + 2), cantorvalDigit l i = ε n := fun n ↦ by
      simpa [cantorvalDigitFinset_def] using hε n
    choose ω hω using hex
    exact ⟨ω, by simp_rw [hω]⟩
  · rintro ⟨ω, rfl⟩
    exact ⟨fun n ↦ cantorvalDigit l (ω n),
      fun n ↦ cantorvalDigit_mem_cantorvalDigitFinset l (ω n), rfl⟩

/-- `Papers.arxiv_2603_07575.cantorvalSet l` coincides with the Hutchinson--Barnsley attractor
of `Papers.arxiv_2603_07575.cantorvalIFS l`. -/
theorem cantorvalSet_eq_attractor (l : ℕ) :
    cantorvalSet l =
      ((isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_cantorvalIFS l)).attractor : Set ℝ) := by
  rw [cantorvalSet_eq_range_simCodingMap,
    range_simCodingMap_eq_attractor (isContractingSimilarity_cantorvalIFS l)]

/-- Self-similarity equation $K_l = \bigcup_{i = 0}^{2l + 1} \psi_i(K_l)$. -/
theorem iUnion_image_cantorvalIFS (l : ℕ) :
    (⋃ i : Fin (2 * l + 2), cantorvalIFS l i '' cantorvalSet l) = cantorvalSet l := by
  rw [cantorvalSet_eq_attractor l, IsHyperbolicIFSWith.attractor_eq]
  exact iUnion_image_attractor _

/-- Forward invariance $\psi_i(K_l) \subseteq K_l$ under each branch of $\Psi_l$. -/
lemma image_cantorvalIFS_subset (l : ℕ) (i : Fin (2 * l + 2)) :
    cantorvalIFS l i '' cantorvalSet l ⊆ cantorvalSet l := by
  conv_rhs => rw [← iUnion_image_cantorvalIFS l]
  exact subset_iUnion (fun j ↦ cantorvalIFS l j '' cantorvalSet l) i

/-- `Papers.arxiv_2603_07575.cantorvalSet l` is compact. -/
theorem isCompact_cantorvalSet (l : ℕ) : IsCompact (cantorvalSet l) := by
  rw [cantorvalSet_eq_attractor l]
  exact (isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_cantorvalIFS l)).attractor.isCompact

/-- `Papers.arxiv_2603_07575.cantorvalSet l` is closed in $\mathbb{R}$. -/
theorem isClosed_cantorvalSet (l : ℕ) : IsClosed (cantorvalSet l) :=
  (isCompact_cantorvalSet l).isClosed

/-- `Papers.arxiv_2603_07575.cantorvalSet l` is nonempty. -/
theorem nonempty_cantorvalSet (l : ℕ) : (cantorvalSet l).Nonempty := by
  rw [cantorvalSet_eq_attractor l]
  exact (isHyperbolicIFSWith_of_isContractingSimilarity
    (isContractingSimilarity_cantorvalIFS l)).attractor.nonempty

/-- The $0$-indexed multigeometric sequence $(z_n)_{n \in \mathbb{N}}$ whose blocks of length
$l + 1$ at scale $q = \lfloor n / (l + 1) \rfloor$ consist of one term
$(2l + 1) / (2l + 2)^{q + 1}$ followed by $l$ terms equal to $2 / (2l + 2)^{q + 1}$. -/
noncomputable def cantorvalSeries (l : ℕ) (n : ℕ) : ℝ :=
  (if n % (l + 1) = 0 then (2 * l + 1 : ℝ) else 2) / ((2 * l + 2 : ℝ) ^ (n / (l + 1) + 1))

lemma cantorvalSeries_def (l : ℕ) (n : ℕ) :
    cantorvalSeries l n =
      (if n % (l + 1) = 0 then (2 * l + 1 : ℝ) else 2) /
        ((2 * l + 2 : ℝ) ^ (n / (l + 1) + 1)) := by
  rfl

@[grind =]
lemma cantorvalSeries_apply (l : ℕ) (n : ℕ) :
    cantorvalSeries l n =
      (if n % (l + 1) = 0 then (2 * l + 1 : ℝ) else 2) /
        ((2 * l + 2 : ℝ) ^ (n / (l + 1) + 1)) := by
  rfl

lemma cantorvalSeries_mul_add_of_lt (l q : ℕ) {r : ℕ} (hr : r < l + 1) :
    cantorvalSeries l (q * (l + 1) + r) =
      (if r = 0 then (2 * l + 1 : ℝ) else 2) / ((2 * l + 2 : ℝ) ^ (q + 1)) := by
  have hpos : 0 < l + 1 := Nat.succ_pos l
  have hdiv : (q * (l + 1) + r) / (l + 1) = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (q * (l + 1) + r) % (l + 1) = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [cantorvalSeries_apply, hdiv, hmod]

/-- The convex hull interval $H_l = [0, (4l + 1) / (2l + 1)]$ of
`Papers.arxiv_2603_07575.cantorvalSet l`. -/
noncomputable def cantorvalHull (l : ℕ) : Set ℝ :=
  Set.Icc 0 ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ))

lemma cantorvalHull_def (l : ℕ) :
    cantorvalHull l = Set.Icc 0 ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ)) := by
  rfl

@[simp, grind =]
lemma mem_cantorvalHull_iff {l : ℕ} {x : ℝ} :
    x ∈ cantorvalHull l ↔ 0 ≤ x ∧ x ≤ (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) := Iff.rfl

/-- The central interval $I_l = [2l / (2l + 1), 1]$. -/
noncomputable def cantorvalCoreInterval (l : ℕ) : Set ℝ :=
  Set.Icc ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1

lemma cantorvalCoreInterval_def (l : ℕ) :
    cantorvalCoreInterval l = Set.Icc ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1 := by
  rfl

@[simp, grind =]
lemma mem_cantorvalCoreInterval_iff {l : ℕ} {x : ℝ} :
    x ∈ cantorvalCoreInterval l ↔ (2 * l : ℝ) / (2 * l + 1 : ℝ) ≤ x ∧ x ≤ 1 := Iff.rfl

lemma cantorvalCoreInterval_subset_cantorvalHull (l : ℕ) :
    cantorvalCoreInterval l ⊆ cantorvalHull l := by
  intro x hx
  rw [mem_cantorvalCoreInterval_iff] at hx
  rw [mem_cantorvalHull_iff]
  have hden : (0 : ℝ) < 2 * l + 1 := by positivity
  refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
  rw [le_div_iff₀ hden]
  linarith

end CantorvalSet

end Papers.arxiv_2603_07575
