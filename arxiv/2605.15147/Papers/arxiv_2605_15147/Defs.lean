module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Miyazaki, Eion Mulrenin, Cosmin
   Pohoata, Michael Zheng, "Improved Ramsey bounds for generalized Schur equations",
   arXiv:2605.15147, https://arxiv.org/abs/2605.15147v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurNumbers
public import Mathlib.Basic.Real.Basic
import PaperLib.Combinatorics.Ramsey.SingleEqCounting

/-!
# Generalized Schur Equations and Schur-Type Ramsey Numbers

This module formalizes the foundational definitions, Rado non-emptiness guarantees, least-element
characterizations, padding operations, and classical Schur-number specializations for the paper
*Improved Ramsey bounds for generalized Schur equations* (`arXiv:2605.15147`) by Rafael Miyazaki,
Eion Mulrenin, Cosmin Pohoata, and Michael Zheng.

All definitions and theorems are proved under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2605_15147.HasSchurEqSolution` and
  `Papers.arxiv_2605_15147.HasBalancedSchurSolution`: solvability of the generalized Schur
  equations $\sum_{i=1}^a x_i = \sum_{j=1}^b y_j$ and $\sum_{i=1}^{m+1} x_i = \sum_{j=1}^m y_j$
  with entries in a subset $A \subseteq \mathbb{N}$.
* `Papers.arxiv_2605_15147.HasSchurEqSolution.pad`: padding a solution of length $(u, v)$ into
  one of length $(u t + w, v t + w)$ for $u \ge 1$ and $t \ge 1$.
* `Papers.arxiv_2605_15147.colorClass`, `Papers.arxiv_2605_15147.HasMonoSchurEq`,
  `Papers.arxiv_2605_15147.HasMonoBalancedSchur`, `Papers.arxiv_2605_15147.ForcesMonoSchurEq`,
  and `Papers.arxiv_2605_15147.ForcesMonoBalancedSchur`: $r$-colorings of
  $[N] = \{1, \dots, N\}$ and monochromatic solutions.
* `Papers.arxiv_2605_15147.generalSchurNumber` ($S_{a,b}(r)$) and
  `Papers.arxiv_2605_15147.balancedSchurNumber` ($S_m(r)$), together with Rado finiteness
  (`exists_forcesMonoSchurEq`), complete `IsLeast` characterizations, real upper-bound
  equivalences (`generalSchurNumber_cast_le_add_one_iff`,
  `balancedSchurNumber_cast_le_add_one_iff`), antitonicity in $m$ (`balancedSchurNumber_anti`),
  and agreement at $m = 1$ with classical Schur numbers
  (`balancedSchurNumber_one_eq_schurNumber`).

## Source correspondence

* Equation `(1)`: `HasBalancedSchurSolution`, `HasMonoBalancedSchur`,
  `ForcesMonoBalancedSchur`, `balancedSchurNumber`.
* Equation `(2)`: `HasSchurEqSolution`, `HasMonoSchurEq`,
  `ForcesMonoSchurEq`, `generalSchurNumber`.
* Section 1 monotonicity $S_i(r) \le S_j(r)$ for $i \ge j$: `balancedSchurNumber_anti`.
* Section 1 classical specialization $S_1(r) = S(r)$: `balancedSchurNumber_one_eq_schurNumber`.
* Lemma 3.1: `HasSchurEqSolution.pad`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15147

/-! ### Generalized Schur equations in subsets of `ℕ` -/

/-- `HasSchurEqSolution A a b` holds when there exist tuples `x : Fin a → ℕ` and `y : Fin b → ℕ`
with all entries in `A` satisfying `∑ i, x i = ∑ j, y j`. -/
@[nolint defsWithUnderscore]
def HasSchurEqSolution (A : Set ℕ) (a b : ℕ) : Prop :=
  ∃ (x : Fin a → ℕ) (y : Fin b → ℕ), (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ A) ∧ ∑ i, x i = ∑ j, y j

/-- Definitional equality for `HasSchurEqSolution`. -/
lemma hasSchurEqSolution_def (A : Set ℕ) (a b : ℕ) :
    HasSchurEqSolution A a b =
      (∃ (x : Fin a → ℕ) (y : Fin b → ℕ),
        (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ A) ∧ ∑ i, x i = ∑ j, y j) := by rfl

/-- Unfolded characterization of `HasSchurEqSolution`. -/
@[simp, grind =]
lemma hasSchurEqSolution_iff {A : Set ℕ} {a b : ℕ} :
    HasSchurEqSolution A a b ↔
      ∃ (x : Fin a → ℕ) (y : Fin b → ℕ),
        (∀ i, x i ∈ A) ∧ (∀ j, y j ∈ A) ∧ ∑ i, x i = ∑ j, y j := by rfl

/-- Subset monotonicity of `HasSchurEqSolution`. -/
theorem HasSchurEqSolution.mono {A B : Set ℕ} {a b : ℕ}
    (h : HasSchurEqSolution A a b) (hAB : A ⊆ B) :
    HasSchurEqSolution B a b := by
  obtain ⟨x, y, hx, hy, hsum⟩ := h
  exact ⟨x, y, fun i ↦ hAB (hx i), fun j ↦ hAB (hy j), hsum⟩

/-- Symmetry of `HasSchurEqSolution` in the tuple lengths `a` and `b`. -/
theorem HasSchurEqSolution.symm {A : Set ℕ} {a b : ℕ}
    (h : HasSchurEqSolution A a b) :
    HasSchurEqSolution A b a := by
  obtain ⟨x, y, hx, hy, hsum⟩ := h
  exact ⟨y, x, hy, hx, hsum.symm⟩

/-- Scaling a solution in `B` by a factor `d` into `A`. -/
theorem HasSchurEqSolution.of_mul_mem {A B : Set ℕ} {a b : ℕ}
    (h : HasSchurEqSolution B a b) {d : ℕ} (hd : ∀ z ∈ B, d * z ∈ A) :
    HasSchurEqSolution A a b := by
  obtain ⟨x, y, hx, hy, hsum⟩ := h
  refine ⟨fun i ↦ d * x i, fun j ↦ d * y j, fun i ↦ hd _ (hx i), fun j ↦ hd _ (hy j), ?_⟩
  simp only [← Finset.mul_sum, hsum]

/-- Concatenation of two generalized Schur solutions over the same set `A`. -/
theorem HasSchurEqSolution.add {A : Set ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : HasSchurEqSolution A a₁ b₁) (h₂ : HasSchurEqSolution A a₂ b₂) :
    HasSchurEqSolution A (a₁ + a₂) (b₁ + b₂) := by
  obtain ⟨x₁, y₁, hx₁, hy₁, hsum₁⟩ := h₁
  obtain ⟨x₂, y₂, hx₂, hy₂, hsum₂⟩ := h₂
  refine ⟨Fin.addCases x₁ x₂, Fin.addCases y₁ y₂,
    Fin.addCases (fun i ↦ by simpa using hx₁ i) (fun i ↦ by simpa using hx₂ i),
    Fin.addCases (fun j ↦ by simpa using hy₁ j) (fun j ↦ by simpa using hy₂ j), ?_⟩
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp [hsum₁, hsum₂]

private lemma hasSchurEqSolution_const {A : Set ℕ} {x₀ : ℕ} (hx₀ : x₀ ∈ A) (w : ℕ) :
    HasSchurEqSolution A w w :=
  ⟨fun _ ↦ x₀, fun _ ↦ x₀, fun _ ↦ hx₀, fun _ ↦ hx₀, rfl⟩

/-- Padding property for generalized Schur equations: if `A` contains a solution of length
`(u, v)` with `1 ≤ u`, then for all `1 ≤ t` and `w : ℕ`, `A` contains a solution of length
`(u * t + w, v * t + w)` obtained by repeating each variable `t` times and appending `w` copies
of the first left-hand variable to both sides. -/
theorem HasSchurEqSolution.pad {A : Set ℕ} {u v : ℕ}
    (h : HasSchurEqSolution A u v) (hu : 1 ≤ u) {t w : ℕ} (ht : 1 ≤ t) :
    HasSchurEqSolution A (u * t + w) (v * t + w) := by
  have hmul : HasSchurEqSolution A (u * t) (v * t) := by
    refine Nat.le_induction ?_ ?_ t ht
    · simpa using h
    · intro k _ ih
      simpa [Nat.mul_add] using ih.add h
  obtain ⟨x, _, hx, _, _⟩ := h
  exact hmul.add (hasSchurEqSolution_const (hx ⟨0, hu⟩) w)

/-- `HasBalancedSchurSolution A m` holds when `A` contains a solution to the `(m + 1, m)` Schur
equation `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m`. -/
@[nolint defsWithUnderscore]
def HasBalancedSchurSolution (A : Set ℕ) (m : ℕ) : Prop :=
  HasSchurEqSolution A (m + 1) m

/-- Definitional equality for `HasBalancedSchurSolution`. -/
lemma hasBalancedSchurSolution_def (A : Set ℕ) (m : ℕ) :
    HasBalancedSchurSolution A m = HasSchurEqSolution A (m + 1) m := by rfl

/-- Reduction of `HasBalancedSchurSolution` to `HasSchurEqSolution`. -/
@[simp, grind =]
lemma hasBalancedSchurSolution_iff {A : Set ℕ} {m : ℕ} :
    HasBalancedSchurSolution A m ↔ HasSchurEqSolution A (m + 1) m := by rfl

/-- Subset monotonicity of `HasBalancedSchurSolution`. -/
theorem HasBalancedSchurSolution.mono {A B : Set ℕ} {m : ℕ}
    (h : HasBalancedSchurSolution A m) (hAB : A ⊆ B) :
    HasBalancedSchurSolution B m :=
  HasSchurEqSolution.mono h hAB

/-- Scaling a balanced Schur solution in `B` by a factor `d` into `A`. -/
theorem HasBalancedSchurSolution.of_mul_mem {A B : Set ℕ} {m : ℕ}
    (h : HasBalancedSchurSolution B m) {d : ℕ} (hd : ∀ z ∈ B, d * z ∈ A) :
    HasBalancedSchurSolution A m :=
  HasSchurEqSolution.of_mul_mem h hd

/-- Parameter monotonicity for balanced Schur equations: a solution for `m₁` pads to a solution
for any `m₂ ≥ m₁`. -/
theorem HasBalancedSchurSolution.mono_param {A : Set ℕ} {m₁ m₂ : ℕ}
    (h : HasBalancedSchurSolution A m₁) (hm : m₁ ≤ m₂) :
    HasBalancedSchurSolution A m₂ := by
  rw [hasBalancedSchurSolution_iff] at h ⊢
  have hpad := h.pad (Nat.le_add_left 1 m₁) (t := 1) (w := m₂ - m₁) le_rfl
  have h1 : (m₁ + 1) * 1 + (m₂ - m₁) = m₂ + 1 := by omega
  have h2 : m₁ * 1 + (m₂ - m₁) = m₂ := by omega
  rwa [h1, h2] at hpad

/-! ### Interval colorings and monochromatic Schur solutions -/

/-- The `j`-th color class in `ℕ` associated with an `r`-coloring `c` of `[N] = Finset.Icc 1 N`.
-/
@[nolint defsWithUnderscore]
def colorClass {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (j : Fin r) : Set ℕ :=
  {n : ℕ | ∃ hn : n ∈ Finset.Icc 1 N, c ⟨n, hn⟩ = j}

/-- Definitional equality for `colorClass`. -/
lemma colorClass_def {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (j : Fin r) :
    colorClass c j = {n : ℕ | ∃ hn : n ∈ Finset.Icc 1 N, c ⟨n, hn⟩ = j} := by rfl

/-- Membership characterization for `colorClass`. -/
@[simp, grind =]
lemma mem_colorClass_iff {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {j : Fin r} {n : ℕ} :
    n ∈ colorClass c j ↔ ∃ hn : n ∈ Finset.Icc 1 N, c ⟨n, hn⟩ = j := by rfl

/-- Membership of a coerced element of `Finset.Icc 1 N` in `colorClass c j`. -/
lemma coe_mem_colorClass_iff {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {j : Fin r}
    (x : ↥(Finset.Icc 1 N)) :
    (x : ℕ) ∈ colorClass c j ↔ c x = j := by
  simp [x.2]

/-- Every color class of `c : ↥(Finset.Icc 1 N) → Fin r` is contained in `Finset.Icc 1 N`. -/
theorem colorClass_subset_Icc {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (j : Fin r) :
    colorClass c j ⊆ (Finset.Icc 1 N : Set ℕ) := by
  rintro n ⟨hn, _⟩
  exact hn

/-- Every color class of `c : ↥(Finset.Icc 1 N) → Fin r` is finite. -/
theorem colorClass_finite {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (j : Fin r) :
    (colorClass c j).Finite :=
  (Finset.finite_toSet (Finset.Icc 1 N)).subset (colorClass_subset_Icc c j)

/-- Every element of `colorClass c j` is at least `1`. -/
theorem pos_of_mem_colorClass {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {j : Fin r} {n : ℕ}
    (hn : n ∈ colorClass c j) : 1 ≤ n := by
  obtain ⟨hmem, _⟩ := hn
  exact (Finset.mem_Icc.mp hmem).1

/-- Every element of `colorClass c j` is at most `N`. -/
theorem le_of_mem_colorClass {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {j : Fin r} {n : ℕ}
    (hn : n ∈ colorClass c j) : n ≤ N := by
  obtain ⟨hmem, _⟩ := hn
  exact (Finset.mem_Icc.mp hmem).2

/-- `HasMonoSchurEq c a b` holds when some color class of `c` contains a solution to the `(a, b)`
generalized Schur equation. -/
@[nolint defsWithUnderscore]
def HasMonoSchurEq {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (a b : ℕ) : Prop :=
  ∃ j : Fin r, HasSchurEqSolution (colorClass c j) a b

/-- Definitional equality for `HasMonoSchurEq`. -/
lemma hasMonoSchurEq_def {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (a b : ℕ) :
    HasMonoSchurEq c a b = (∃ j : Fin r, HasSchurEqSolution (colorClass c j) a b) := by rfl

/-- Characterization of `HasMonoSchurEq` via color classes. -/
@[simp, grind =]
lemma hasMonoSchurEq_iff {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {a b : ℕ} :
    HasMonoSchurEq c a b ↔ ∃ j : Fin r, HasSchurEqSolution (colorClass c j) a b := by rfl

/-- Tuple characterization of `HasMonoSchurEq` directly on `↥(Finset.Icc 1 N)`. -/
theorem hasMonoSchurEq_iff_tuple {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {a b : ℕ} :
    HasMonoSchurEq c a b ↔
      ∃ (j : Fin r) (x : Fin a → ↥(Finset.Icc 1 N)) (y : Fin b → ↥(Finset.Icc 1 N)),
        (∀ i, c (x i) = j) ∧ (∀ k, c (y k) = j) ∧ ∑ i, (x i : ℕ) = ∑ k, (y k : ℕ) := by
  constructor
  · rintro ⟨j, x', y', hx', hy', hsum⟩
    have hx_mem : ∀ i, x' i ∈ Finset.Icc 1 N := fun i ↦ by
      obtain ⟨hmem, _⟩ := hx' i
      exact hmem
    have hy_mem : ∀ k, y' k ∈ Finset.Icc 1 N := fun k ↦ by
      obtain ⟨hmem, _⟩ := hy' k
      exact hmem
    refine ⟨j, fun i ↦ ⟨x' i, hx_mem i⟩, fun k ↦ ⟨y' k, hy_mem k⟩, ?_, ?_, hsum⟩
    · intro i
      obtain ⟨_, hci⟩ := hx' i
      exact hci
    · intro k
      obtain ⟨_, hck⟩ := hy' k
      exact hck
  · rintro ⟨j, x, y, hx, hy, hsum⟩
    exact ⟨j, fun i ↦ (x i : ℕ), fun k ↦ (y k : ℕ),
      fun i ↦ ⟨(x i).2, hx i⟩, fun k ↦ ⟨(y k).2, hy k⟩, hsum⟩

/-- Symmetry of `HasMonoSchurEq` in `a` and `b`. -/
theorem HasMonoSchurEq.symm {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {a b : ℕ}
    (h : HasMonoSchurEq c a b) : HasMonoSchurEq c b a := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.symm⟩

/-- Padding property for monochromatic generalized Schur solutions. -/
theorem HasMonoSchurEq.pad {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {u v : ℕ}
    (h : HasMonoSchurEq c u v) (hu : 1 ≤ u) {t w : ℕ} (ht : 1 ≤ t) :
    HasMonoSchurEq c (u * t + w) (v * t + w) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.pad hu ht⟩

/-- `HasMonoBalancedSchur c m` holds when `c` admits a monochromatic solution to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m`. -/
@[nolint defsWithUnderscore]
def HasMonoBalancedSchur {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (m : ℕ) : Prop :=
  HasMonoSchurEq c (m + 1) m

/-- Definitional equality for `HasMonoBalancedSchur`. -/
lemma hasMonoBalancedSchur_def {N r : ℕ} (c : ↥(Finset.Icc 1 N) → Fin r) (m : ℕ) :
    HasMonoBalancedSchur c m = HasMonoSchurEq c (m + 1) m := by rfl

/-- Reduction of `HasMonoBalancedSchur` to `HasMonoSchurEq`. -/
@[simp, grind =]
lemma hasMonoBalancedSchur_iff {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {m : ℕ} :
    HasMonoBalancedSchur c m ↔ HasMonoSchurEq c (m + 1) m := by rfl

/-- Parameter monotonicity for `HasMonoBalancedSchur`: a monochromatic `m₁`-solution pads to a
monochromatic `m₂`-solution for any `m₂ ≥ m₁`. -/
theorem HasMonoBalancedSchur.mono_param {N r : ℕ} {c : ↥(Finset.Icc 1 N) → Fin r} {m₁ m₂ : ℕ}
    (h : HasMonoBalancedSchur c m₁) (hm : m₁ ≤ m₂) :
    HasMonoBalancedSchur c m₂ := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, HasBalancedSchurSolution.mono_param hj hm⟩

/-- `ForcesMonoSchurEq a b r N` holds when every `r`-coloring of `[N]` contains a monochromatic
solution to the `(a, b)` generalized Schur equation. -/
@[nolint defsWithUnderscore]
def ForcesMonoSchurEq (a b r N : ℕ) : Prop :=
  ∀ c : ↥(Finset.Icc 1 N) → Fin r, HasMonoSchurEq c a b

/-- Definitional equality for `ForcesMonoSchurEq`. -/
lemma forcesMonoSchurEq_def (a b r N : ℕ) :
    ForcesMonoSchurEq a b r N = (∀ c : ↥(Finset.Icc 1 N) → Fin r, HasMonoSchurEq c a b) := by rfl

/-- Characterization of `ForcesMonoSchurEq`. -/
@[simp, grind =]
lemma forcesMonoSchurEq_iff {a b r N : ℕ} :
    ForcesMonoSchurEq a b r N ↔ ∀ c : ↥(Finset.Icc 1 N) → Fin r, HasMonoSchurEq c a b := by rfl

/-- Monotonicity of `ForcesMonoSchurEq` in the interval length `N`. -/
theorem ForcesMonoSchurEq.mono {a b r N M : ℕ}
    (h : ForcesMonoSchurEq a b r N) (hNM : N ≤ M) :
    ForcesMonoSchurEq a b r M := by
  intro c
  let c' : ↥(Finset.Icc 1 N) → Fin r :=
    fun x ↦ c ⟨x.1, Finset.Icc_subset_Icc_right hNM x.2⟩
  obtain ⟨j, hj⟩ := h c'
  refine ⟨j, hj.mono ?_⟩
  rintro n ⟨hn, hcn⟩
  exact ⟨Finset.Icc_subset_Icc_right hNM hn, hcn⟩

/-- Symmetry of `ForcesMonoSchurEq` in `a` and `b`. -/
theorem ForcesMonoSchurEq.symm {a b r N : ℕ}
    (h : ForcesMonoSchurEq a b r N) : ForcesMonoSchurEq b a r N :=
  fun c ↦ (h c).symm

/-- Equivalence between `ForcesMonoSchurEq a b r N` (for `1 ≤ N`) and monochromatic solvability in
`Finset.Icc 1 N` under arbitrary colorings `c : ℕ → Fin r`. -/
theorem forcesMonoSchurEq_iff_forall_nat_coloring {a b r N : ℕ} (hN : 1 ≤ N) :
    ForcesMonoSchurEq a b r N ↔
      ∀ c : ℕ → Fin r, ∃ (j : Fin r) (x : Fin a → ℕ) (y : Fin b → ℕ),
        (∀ i, x i ∈ Finset.Icc 1 N ∧ c (x i) = j) ∧
        (∀ k, y k ∈ Finset.Icc 1 N ∧ c (y k) = j) ∧
        ∑ i, x i = ∑ k, y k := by
  constructor
  · intro h c
    obtain ⟨j, x, y, hx, hy, hsum⟩ := h (fun x ↦ c x.1)
    refine ⟨j, x, y, ?_, ?_, hsum⟩
    · intro i
      obtain ⟨hmem, hcol⟩ := hx i
      exact ⟨hmem, hcol⟩
    · intro k
      obtain ⟨hmem, hcol⟩ := hy k
      exact ⟨hmem, hcol⟩
  · intro h c'
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    let d : Fin r := c' ⟨1, h1⟩
    let c : ℕ → Fin r := fun n ↦ if hn : n ∈ Finset.Icc 1 N then c' ⟨n, hn⟩ else d
    obtain ⟨j, x, y, hx, hy, hsum⟩ := h c
    refine ⟨j, x, y, ?_, ?_, hsum⟩
    · intro i
      obtain ⟨hmem, hcol⟩ := hx i
      refine ⟨hmem, ?_⟩
      simpa only [c, hmem, ↓reduceDIte] using hcol
    · intro k
      obtain ⟨hmem, hcol⟩ := hy k
      refine ⟨hmem, ?_⟩
      simpa only [c, hmem, ↓reduceDIte] using hcol

/-- `ForcesMonoBalancedSchur m r N` holds when every `r`-coloring of `[N]` contains a
monochromatic solution to `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m`. -/
@[nolint defsWithUnderscore]
def ForcesMonoBalancedSchur (m r N : ℕ) : Prop :=
  ForcesMonoSchurEq (m + 1) m r N

/-- Definitional equality for `ForcesMonoBalancedSchur`. -/
lemma forcesMonoBalancedSchur_def (m r N : ℕ) :
    ForcesMonoBalancedSchur m r N = ForcesMonoSchurEq (m + 1) m r N := by rfl

/-- Reduction of `ForcesMonoBalancedSchur` to `ForcesMonoSchurEq`. -/
@[simp, grind =]
lemma forcesMonoBalancedSchur_iff {m r N : ℕ} :
    ForcesMonoBalancedSchur m r N ↔ ForcesMonoSchurEq (m + 1) m r N := by rfl

/-- Monotonicity of `ForcesMonoBalancedSchur` in `N`. -/
theorem ForcesMonoBalancedSchur.mono {m r N M : ℕ}
    (h : ForcesMonoBalancedSchur m r N) (hNM : N ≤ M) :
    ForcesMonoBalancedSchur m r M :=
  ForcesMonoSchurEq.mono h hNM

/-- Parameter monotonicity for `ForcesMonoBalancedSchur`: forcing an `m₁`-solution forces an
`m₂`-solution for all `m₂ ≥ m₁`. -/
theorem ForcesMonoBalancedSchur.mono_param {m₁ m₂ r N : ℕ}
    (h : ForcesMonoBalancedSchur m₁ r N) (hm : m₁ ≤ m₂) :
    ForcesMonoBalancedSchur m₂ r N :=
  fun c ↦ HasMonoBalancedSchur.mono_param (h c) hm

/-! ### Generalized Schur numbers `S_{a,b}(r)` and `S_m(r)` -/

/-- The generalized Schur number `S_{a,b}(r)`: the least `N : ℕ` such that every `r`-coloring of
`[N]` contains a monochromatic solution to `x₁ + ⋯ + x_a = y₁ + ⋯ + y_b`. -/
@[nolint defsWithUnderscore]
noncomputable def generalSchurNumber (a b r : ℕ) : ℕ :=
  sInf {N : ℕ | ForcesMonoSchurEq a b r N}

/-- Definitional equality for `generalSchurNumber`. -/
lemma generalSchurNumber_def (a b r : ℕ) :
    generalSchurNumber a b r = sInf {N : ℕ | ForcesMonoSchurEq a b r N} := by rfl

/-- The balanced generalized Schur number `S_m(r)`: the least `N : ℕ` such that every `r`-coloring
of `[N]` contains a monochromatic solution to `x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m`. -/
@[nolint defsWithUnderscore]
noncomputable def balancedSchurNumber (m r : ℕ) : ℕ :=
  generalSchurNumber (m + 1) m r

/-- Definitional equality for `balancedSchurNumber`. -/
lemma balancedSchurNumber_def (m r : ℕ) :
    balancedSchurNumber m r = generalSchurNumber (m + 1) m r := by rfl

/-- Infimum characterization of `balancedSchurNumber`. -/
lemma balancedSchurNumber_eq_sInf (m r : ℕ) :
    balancedSchurNumber m r = sInf {N : ℕ | ForcesMonoBalancedSchur m r N} := by rfl

/-- **Rado finiteness for generalized Schur equations**: for all `1 ≤ a`, `1 ≤ b`, and `r : ℕ`,
there exists `N : ℕ` such that every `r`-coloring of `[N]` contains a monochromatic solution to
`x₁ + ⋯ + x_a = y₁ + ⋯ + y_b`. -/
theorem exists_forcesMonoSchurEq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (r : ℕ) :
    ∃ N : ℕ, ForcesMonoSchurEq a b r N := by
  classical
  rcases eq_or_ne r 0 with rfl | hr_ne
  · refine ⟨1, fun c ↦ Fin.elim0 (c ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)⟩
  · have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr_ne
    let coeff : Fin (a + b) → ℤ := Fin.addCases (fun _ ↦ 1) (fun _ ↦ -1)
    have hcoeff : ∀ i : Fin (a + b), coeff i ≠ 0 :=
      Fin.addCases (fun _ ↦ by norm_num [coeff]) (fun _ ↦ by norm_num [coeff])
    let i₀ : Fin (a + b) := Fin.castAdd b ⟨0, ha⟩
    let j₀ : Fin (a + b) := Fin.natAdd a ⟨0, hb⟩
    have hij_ne : i₀ ≠ j₀ := by
      intro h_eq
      have hval := congrArg Fin.val h_eq
      simp only [i₀, j₀, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have hI : ∃ I : Finset (Fin (a + b)), I.Nonempty ∧ ∑ i ∈ I, coeff i = 0 := by
      refine ⟨{i₀, j₀}, ⟨i₀, by simp⟩, ?_⟩
      rw [Finset.sum_pair hij_ne]
      dsimp only [coeff, i₀, j₀]
      rw [Fin.addCases_left, Fin.addCases_right]
      norm_num
    obtain ⟨N₀, δ, hδ, hcount⟩ := Nat.exists_card_mono_singleEq_ge coeff hcoeff hI hr
    let N : ℕ := max N₀ 1
    have hN₀ : N₀ ≤ N := le_max_left N₀ 1
    have hN_pos : 1 ≤ N := le_max_right N₀ 1
    refine ⟨N, fun c ↦ ?_⟩
    have hz_toNat_mem : ∀ {z : ℤ}, z ∈ Finset.Icc 1 (N : ℤ) → z.toNat ∈ Finset.Icc 1 N := by
      intro z hz
      rw [Finset.mem_Icc] at hz ⊢
      omega
    let χ : {z : ℤ // z ∈ Finset.Icc 1 (N : ℤ)} → Fin r :=
      fun z ↦ c ⟨z.1.toNat, hz_toNat_mem z.2⟩
    obtain ⟨j, hj_card⟩ := hcount N hN₀ χ
    have hpos_lhs : 0 < δ * (N : ℝ) ^ (a + b - 1) := by
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      exact mul_pos hδ (pow_pos hN_real _)
    have hcard_pos : 0 < (((Fintype.piFinset fun _ : Fin (a + b) ↦ Finset.Icc (1 : ℤ) N).filter
        fun z ↦ (∀ i : Fin (a + b), ∃ h : z i ∈ Finset.Icc 1 (N : ℤ), χ ⟨z i, h⟩ = j) ∧
          ∑ i : Fin (a + b), coeff i * z i = 0).card) := by
      exact_mod_cast lt_of_lt_of_le hpos_lhs hj_card
    obtain ⟨z, hz_filt⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨_, hcol, hsum⟩ := Finset.mem_filter.mp hz_filt
    let x : Fin a → ℕ := fun i ↦ (z (Fin.castAdd b i)).toNat
    let y : Fin b → ℕ := fun k ↦ (z (Fin.natAdd a k)).toNat
    refine ⟨j, x, y, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hzi, hχi⟩ := hcol (Fin.castAdd b i)
      exact ⟨hz_toNat_mem hzi, hχi⟩
    · intro k
      obtain ⟨hzk, hχk⟩ := hcol (Fin.natAdd a k)
      exact ⟨hz_toNat_mem hzk, hχk⟩
    · have hx_cast : ∀ i : Fin a, (x i : ℤ) = z (Fin.castAdd b i) := by
        intro i
        obtain ⟨hzi, _⟩ := hcol (Fin.castAdd b i)
        have h1 : 1 ≤ z (Fin.castAdd b i) := (Finset.mem_Icc.mp hzi).1
        exact Int.toNat_of_nonneg (by omega)
      have hy_cast : ∀ k : Fin b, (y k : ℤ) = z (Fin.natAdd a k) := by
        intro k
        obtain ⟨hzk, _⟩ := hcol (Fin.natAdd a k)
        have h1 : 1 ≤ z (Fin.natAdd a k) := (Finset.mem_Icc.mp hzk).1
        exact Int.toNat_of_nonneg (by omega)
      rw [Fin.sum_univ_add] at hsum
      simp only [coeff, Fin.addCases_left, Fin.addCases_right, one_mul, neg_one_mul,
        Finset.sum_neg_distrib, ← hx_cast, ← hy_cast] at hsum
      have hcast_eq : (∑ i : Fin a, (x i : ℤ)) = ∑ k : Fin b, (y k : ℤ) := by omega
      exact_mod_cast hcast_eq

/-- Attainment: `generalSchurNumber a b r` forces a monochromatic `(a, b)` Schur solution when
`1 ≤ a` and `1 ≤ b`. -/
theorem forcesMonoSchurEq_generalSchurNumber {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (r : ℕ) :
    ForcesMonoSchurEq a b r (generalSchurNumber a b r) :=
  Nat.sInf_mem (show {N : ℕ | ForcesMonoSchurEq a b r N}.Nonempty from
    exists_forcesMonoSchurEq ha hb r)

/-- `generalSchurNumber a b r` is the least `N` satisfying `ForcesMonoSchurEq a b r N`. -/
theorem isLeast_generalSchurNumber {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (r : ℕ) :
    IsLeast {N : ℕ | ForcesMonoSchurEq a b r N} (generalSchurNumber a b r) :=
  ⟨forcesMonoSchurEq_generalSchurNumber ha hb r, fun _ hN ↦ Nat.sInf_le hN⟩

/-- Threshold characterization of `generalSchurNumber`. -/
theorem generalSchurNumber_le_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {r N : ℕ} :
    generalSchurNumber a b r ≤ N ↔ ForcesMonoSchurEq a b r N :=
  ⟨fun h ↦ (forcesMonoSchurEq_generalSchurNumber ha hb r).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `generalSchurNumber`. -/
theorem lt_generalSchurNumber_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {r N : ℕ} :
    N < generalSchurNumber a b r ↔ ¬ ForcesMonoSchurEq a b r N := by
  rw [← not_le, generalSchurNumber_le_iff ha hb]

/-- Symmetry of `generalSchurNumber` in `a` and `b`. -/
theorem generalSchurNumber_comm (a b r : ℕ) :
    generalSchurNumber a b r = generalSchurNumber b a r := by
  rw [generalSchurNumber_def, generalSchurNumber_def]
  congr 1
  ext N
  exact ⟨ForcesMonoSchurEq.symm, ForcesMonoSchurEq.symm⟩

/-- On the empty interval `[0]`, `ForcesMonoSchurEq a b r 0` fails whenever `1 ≤ a`. -/
theorem not_forcesMonoSchurEq_zero {a b : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    ¬ ForcesMonoSchurEq a b r 0 := by
  intro h
  let c : ↥(Finset.Icc 1 0) → Fin r := fun ⟨_, hn⟩ ↦ by simp at hn
  obtain ⟨_, x, _, hx, _, _⟩ := h c
  obtain ⟨hn, _⟩ := hx ⟨0, ha⟩
  simp at hn

/-- Every generalized Schur number with `1 ≤ a` and `1 ≤ b` is at least `1`. -/
theorem one_le_generalSchurNumber {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (r : ℕ) :
    1 ≤ generalSchurNumber a b r := by
  have h0 : 0 < generalSchurNumber a b r :=
    (lt_generalSchurNumber_iff ha hb).mpr (not_forcesMonoSchurEq_zero ha r)
  omega

/-- With `0` colors, `generalSchurNumber a b 0 = 1` whenever `1 ≤ a` and `1 ≤ b`. -/
theorem generalSchurNumber_zero_right {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    generalSchurNumber a b 0 = 1 := by
  apply le_antisymm
  · rw [generalSchurNumber_le_iff ha hb]
    exact fun c ↦ Fin.elim0 (c ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)
  · exact one_le_generalSchurNumber ha hb 0

/-- Rado finiteness specialized to `ForcesMonoBalancedSchur` for `1 ≤ m`. -/
theorem exists_forcesMonoBalancedSchur {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∃ N : ℕ, ForcesMonoBalancedSchur m r N :=
  exists_forcesMonoSchurEq (Nat.le_add_left 1 m) hm r

/-- Attainment: `balancedSchurNumber m r` forces a monochromatic `m`-balanced Schur solution when
`1 ≤ m`. -/
theorem forcesMonoBalancedSchur_balancedSchurNumber {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ForcesMonoBalancedSchur m r (balancedSchurNumber m r) :=
  forcesMonoSchurEq_generalSchurNumber (Nat.le_add_left 1 m) hm r

/-- `balancedSchurNumber m r` is the least `N` satisfying `ForcesMonoBalancedSchur m r N`. -/
theorem isLeast_balancedSchurNumber {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    IsLeast {N : ℕ | ForcesMonoBalancedSchur m r N} (balancedSchurNumber m r) :=
  isLeast_generalSchurNumber (Nat.le_add_left 1 m) hm r

/-- Threshold characterization of `balancedSchurNumber`. -/
theorem balancedSchurNumber_le_iff {m : ℕ} (hm : 1 ≤ m) {r N : ℕ} :
    balancedSchurNumber m r ≤ N ↔ ForcesMonoBalancedSchur m r N :=
  generalSchurNumber_le_iff (Nat.le_add_left 1 m) hm

/-- Strict lower-bound characterization of `balancedSchurNumber`. -/
theorem lt_balancedSchurNumber_iff {m : ℕ} (hm : 1 ≤ m) {r N : ℕ} :
    N < balancedSchurNumber m r ↔ ¬ ForcesMonoBalancedSchur m r N :=
  lt_generalSchurNumber_iff (Nat.le_add_left 1 m) hm

/-- Positivity of `balancedSchurNumber m r` for `1 ≤ m`. -/
theorem one_le_balancedSchurNumber {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    1 ≤ balancedSchurNumber m r :=
  one_le_generalSchurNumber (Nat.le_add_left 1 m) hm r

/-- On `[1] = {1}`, no `r`-coloring (for `1 ≤ r`) can contain a monochromatic solution to
`x₁ + ⋯ + x_{m+1} = y₁ + ⋯ + y_m`, since `(m + 1) * 1 ≠ m * 1`. -/
theorem not_forcesMonoBalancedSchur_one (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ¬ ForcesMonoBalancedSchur m r 1 := by
  intro h
  let c : ↥(Finset.Icc 1 1) → Fin r := fun _ ↦ ⟨0, hr⟩
  obtain ⟨j, x, y, hx, hy, hsum⟩ := h c
  have hx1 : ∀ i : Fin (m + 1), x i = 1 := by
    intro i
    have hge := pos_of_mem_colorClass (hx i)
    have hle := le_of_mem_colorClass (hx i)
    omega
  have hy1 : ∀ k : Fin m, y k = 1 := by
    intro k
    have hge := pos_of_mem_colorClass (hy k)
    have hle := le_of_mem_colorClass (hy k)
    omega
  simp only [hx1, hy1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  omega

/-- For `1 ≤ m` and `1 ≤ r`, `2 ≤ balancedSchurNumber m r`. -/
theorem two_le_balancedSchurNumber {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    2 ≤ balancedSchurNumber m r := by
  have h1 : 1 < balancedSchurNumber m r :=
    (lt_balancedSchurNumber_iff hm).mpr (not_forcesMonoBalancedSchur_one m hr)
  omega

/-- Real upper-bound reformulation for `generalSchurNumber`: `(S_{a,b}(r) : ℝ) ≤ B + 1` holds if
and only if every `N : ℕ` admitting an `r`-coloring of `[N]` without a monochromatic `(a, b)`
solution satisfies `(N : ℝ) ≤ B`. -/
theorem generalSchurNumber_cast_le_add_one_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {r : ℕ} {B : ℝ} :
    (generalSchurNumber a b r : ℝ) ≤ B + 1 ↔
      ∀ N : ℕ, (∃ c : ↥(Finset.Icc 1 N) → Fin r, ¬ HasMonoSchurEq c a b) → (N : ℝ) ≤ B := by
  constructor
  · intro hB N ⟨c, hc⟩
    have hnot : ¬ ForcesMonoSchurEq a b r N := fun h ↦ hc (h c)
    have hlt : N < generalSchurNumber a b r := (lt_generalSchurNumber_iff ha hb).mpr hnot
    have hle_nat : N + 1 ≤ generalSchurNumber a b r := hlt
    have hcast : ((N + 1 : ℕ) : ℝ) ≤ (generalSchurNumber a b r : ℝ) := Nat.cast_le.mpr hle_nat
    push_cast at hcast
    linarith
  · intro h
    have h1 : 1 ≤ generalSchurNumber a b r := one_le_generalSchurNumber ha hb r
    let N : ℕ := generalSchurNumber a b r - 1
    have hlt : N < generalSchurNumber a b r := by omega
    have hnot : ¬ ForcesMonoSchurEq a b r N := (lt_generalSchurNumber_iff ha hb).mp hlt
    rw [forcesMonoSchurEq_iff] at hnot
    push Not at hnot
    have hN : (N : ℝ) ≤ B := h N hnot
    have hsub : (N : ℝ) = (generalSchurNumber a b r : ℝ) - 1 := by
      dsimp [N]
      simpa using Nat.cast_sub (R := ℝ) h1
    linarith

/-- Real upper-bound reformulation for `balancedSchurNumber`: `(S_m(r) : ℝ) ≤ B + 1` holds if and
only if every `N : ℕ` admitting an `r`-coloring of `[N]` without a monochromatic `m`-balanced
Schur solution satisfies `(N : ℝ) ≤ B`. -/
theorem balancedSchurNumber_cast_le_add_one_iff {m : ℕ} (hm : 1 ≤ m) {r : ℕ} {B : ℝ} :
    (balancedSchurNumber m r : ℝ) ≤ B + 1 ↔
      ∀ N : ℕ, (∃ c : ↥(Finset.Icc 1 N) → Fin r, ¬ HasMonoBalancedSchur c m) → (N : ℝ) ≤ B :=
  generalSchurNumber_cast_le_add_one_iff (Nat.le_add_left 1 m) hm

/-- Antitonicity of balanced Schur numbers in the parameter `m`: if `1 ≤ j ≤ i`, then
`S_i(r) ≤ S_j(r)`. -/
theorem balancedSchurNumber_anti {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) (r : ℕ) :
    balancedSchurNumber i r ≤ balancedSchurNumber j r := by
  rw [balancedSchurNumber_le_iff (le_trans hj hij)]
  exact (forcesMonoBalancedSchur_balancedSchurNumber hj r).mono_param hij

/-- Equivalence between `ForcesMonoBalancedSchur 1 r N` and `Nat.IsSchurRamsey N r`. -/
theorem forcesMonoBalancedSchur_one_iff_isSchurRamsey (r N : ℕ) :
    ForcesMonoBalancedSchur 1 r N ↔ Nat.IsSchurRamsey N r := by
  rcases eq_or_ne N 0 with rfl | hN_ne
  · rw [forcesMonoBalancedSchur_iff]
    exact ⟨fun h ↦ (not_forcesMonoSchurEq_zero (by omega : 1 ≤ 2) r h).elim,
      fun h ↦ (Nat.lt_irrefl 0 (Nat.isSchurRamsey_iff.mp h).1).elim⟩
  · have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN_ne
    have hN_pos : 0 < N := hN
    rw [forcesMonoBalancedSchur_iff, forcesMonoSchurEq_iff_forall_nat_coloring hN,
      Nat.isSchurRamsey_iff]
    refine ⟨fun h ↦ ⟨hN_pos, fun c ↦ ?_⟩, fun ⟨_, h⟩ c ↦ ?_⟩
    · obtain ⟨j, u, v, hu, hv, hsum⟩ := h c
      rw [Fin.sum_univ_two, Fin.sum_univ_one] at hsum
      exact ⟨u 0, u 1, v 0, (hu 0).1, (hu 1).1, (hv 0).1, hsum,
        (hu 0).2.trans (hu 1).2.symm, (hu 1).2.trans (hv 0).2.symm⟩
    · obtain ⟨x, y, z, hx, hy, hz, hxyz, hcxy, hcyz⟩ := h c
      let u : Fin 2 → ℕ := fun i ↦ if i = 0 then x else y
      let v : Fin 1 → ℕ := fun _ ↦ z
      refine ⟨c z, u, v, ?_, fun _ ↦ ⟨hz, rfl⟩, ?_⟩
      · intro i
        fin_cases i
        · exact ⟨hx, hcxy.trans hcyz⟩
        · exact ⟨hy, hcyz⟩
      · simpa [u, v, Fin.sum_univ_two, Fin.sum_univ_one] using hxyz

/-- At `m = 1`, `balancedSchurNumber 1 r` coincides with the classical Schur number
`Nat.schurNumber r`. -/
theorem balancedSchurNumber_one_eq_schurNumber (r : ℕ) :
    balancedSchurNumber 1 r = Nat.schurNumber r := by
  rw [balancedSchurNumber_eq_sInf, Nat.schurNumber_def]
  congr 1
  ext N
  exact forcesMonoBalancedSchur_one_iff_isSchurRamsey r N

end Papers.arxiv_2605_15147

end
