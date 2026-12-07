module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anton Herrmann, "Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of
Variables", arXiv:2608.17818 (v1), https://arxiv.org/abs/2608.17818. Original paper copyright
(c) 2026 Anton Herrmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2608_17818.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choice Constraints and Secant Envelope of the Standard Parabola

Formalizes the first half of Section 2 ("Choice Constraints", Claims 1 and 2, Figure 1, and
Lemma 1) of Anton Herrmann, *Integer Quadratic Programming is W[1]-Hard Parameterized by the
Number of Variables* (`arXiv:2608.17818v1`, `main.tex`
lines 156--274):

For an Independent Set instance $(G, k)$ on vertex set $\{1, \dots, n\}$, the reduction introduces
$2k$ integer variables $x_1, \dots, x_k, y_1, \dots, y_k$ with separable concave objective
$$f(x_1, \dots, x_k, y_1, \dots, y_k) = \sum_{i=1}^k (y_i - x_i^2)$$
(`indepSetIQPObj`) and choice constraints:
- Constraint (1) (`SatisfiesXBounds`): $1 \le x_i \le n$ for all $i \in [k]$;
- Constraint (2) (`SatisfiesYLower`): $y_i \ge h_r(x_i) := (2r + 1)x_i - r(r+1)$ for all
  $i \in [k]$ and $r \in [1, n]$.

## Main results

- **Secant function and Figure 1** (`secantFun`, `secantFun_self`, `secantFun_add_one`,
  `secantFun_one`, `secantFun_two`, `secantFun_fig1_intersections`): the linear function
  $h_r(x) = (2r+1)x - r(r+1)$ passes through $(r, r^2)$ and $(r+1, (r+1)^2)$, specializing for
  $r = 1, 2$ to the secants $3x - 2$ and $5x - 6$ of $y = x^2$ through $(1,1)$, $(2,4)$, $(3,9)$
  depicted in Figure 1.
- **Claim 1** (`sq_le_of_choiceConstraints_at`, `sq_le_of_choiceConstraints`):
  Constraints (1) and (2) imply $y_i \ge x_i^2$ for every
  $i \in [k]$.
- **Claim 2** (`sub_secantFun_eq_mul`, `zero_le_mul_sub_one`, `secantFun_le_sq`,
  `choiceConstraints_at_of_sq`, `choiceConstraints_of_sq`):
  $t^2 - h_r(t) = (t - r)(t - r - 1) \ge 0$ for all integers $t, r \in \mathbb{Z}$, so any
  pair $(x_i, y_i) = (t_i, t_i^2)$ with $t_i \in [1, n]$ satisfies Constraints (1) and (2).
- **Lemma 1** (`indepSetIQPObj_nonneg_of_choiceConstraints`, `indepSetIQPObj_eq_zero_iff_sq`,
  `indepSetIQPObj_le_zero_iff_sq`, `isLeast_indepSetIQPObj`, `isLeast_indepSetIQPObj_iff`,
  `isLeast_indepSetIQPObj_of_pos`, `not_isLeast_indepSetIQPObj_zero_of_pos`):
  the minimum of $f(x, y) = \sum_{i=1}^k (y_i - x_i^2)$ subject to Constraints (1) and (2) is $0$
  if and only if $k = 0$ or $n \ge 1$ (since Constraint (1) is unsatisfiable when $n = 0$ and
  $k \ge 1$), and $f(x, y) = 0$ (equivalently $f(x, y) \le 0$) under Constraints (1) and (2) if
  and only if each pair $(x_i, y_i)$ has the form $(t_i, t_i^2)$ with $t_i \in [1, n]$.

## Source correspondence

- `main.tex`, Section 2, lines 156--274:
  objective $f$ (line 163), Constraints (1) (line 175) and (2) (line 176),
  secant $h_r$ (line 179), Figure 1 (lines 182--229),
  Claim 1 (lines 232--243), Claim 2 (lines 250--266),
  and Lemma 1 (lines 270--273).
-/

public section

namespace Papers.arxiv_2608_17818

/-! ### Section 1: Objective Function and Secant Lines of the Standard Parabola -/

/-- The quadratic objective function
$$f(x_1, \dots, x_k, y_1, \dots, y_k) = \sum_{i=1}^k (y_i - x_i^2)$$
of the IQP instance constructed in Section 2 (`main.tex` line 163). -/
@[expose] def indepSetIQPObj {k : ℕ} (x y : Fin k → ℤ) : ℤ :=
  ∑ i : Fin k, (y i - (x i) ^ 2)

lemma indepSetIQPObj_def {k : ℕ} (x y : Fin k → ℤ) :
    indepSetIQPObj x y = ∑ i : Fin k, (y i - (x i) ^ 2) := rfl

@[grind =]
lemma indepSetIQPObj_apply {k : ℕ} (x y : Fin k → ℤ) :
    indepSetIQPObj x y = ∑ i : Fin k, (y i - (x i) ^ 2) := rfl

/-- When $y_i = x_i^2$ for every $i \in [k]$, the objective function `indepSetIQPObj x y` attains
value $0$ (`main.tex` line 165). -/
@[simp, grind =]
theorem indepSetIQPObj_sq {k : ℕ} (x : Fin k → ℤ) :
    indepSetIQPObj x (fun i ↦ (x i) ^ 2) = 0 := by
  simp [indepSetIQPObj]

/-- The secant linear function $h_r(x) := (2r + 1)x - r(r + 1)$ appearing on the right-hand side
of Constraint (2) (`main.tex` line 179). -/
@[expose] def secantFun (r x : ℤ) : ℤ :=
  (2 * r + 1) * x - r * (r + 1)

lemma secantFun_def (r x : ℤ) :
    secantFun r x = (2 * r + 1) * x - r * (r + 1) := rfl

@[grind =]
lemma secantFun_apply (r x : ℤ) :
    secantFun r x = (2 * r + 1) * x - r * (r + 1) := rfl

/-- The secant line $h_r$ passes through the parabola point $(r, r^2)$ (`main.tex` line 180). -/
@[simp, grind =]
theorem secantFun_self (r : ℤ) : secantFun r r = r ^ 2 := by
  dsimp [secantFun]; ring

/-- The secant line $h_r$ passes through the consecutive parabola point $(r + 1, (r + 1)^2)$
(`main.tex` line 180). -/
@[simp, grind =]
theorem secantFun_add_one (r : ℤ) : secantFun r (r + 1) = (r + 1) ^ 2 := by
  dsimp [secantFun]; ring

/-- For $r = 1$, $h_1(x) = 3x - 2$ is the blue dashed secant line plotted in Figure 1
(`main.tex` line 203). -/
theorem secantFun_one (x : ℤ) : secantFun 1 x = 3 * x - 2 := by
  unfold secantFun; ring

/-- For $r = 2$, $h_2(x) = 5x - 6$ is the red dashed secant line plotted in Figure 1
(`main.tex` line 206). -/
theorem secantFun_two (x : ℤ) : secantFun 2 x = 5 * x - 6 := by
  unfold secantFun; ring

/-- The two secant lines $h_1(x) = 3x - 2$ and $h_2(x) = 5x - 6$ in Figure 1
(`main.tex` lines 209--223) pass through the marked parabola points
$(1, 1)$, $(2, 4)$, and $(3, 9)$. -/
theorem secantFun_fig1_intersections :
    secantFun 1 1 = 1 ∧ secantFun 1 2 = 4 ∧ secantFun 2 2 = 4 ∧ secantFun 2 3 = 9 := by
  decide

/-! ### Section 2: Choice Constraints (1) and (2) -/

/-- **Constraint (1)** (`main.tex` line 175):
for every $i \in [k]$, the variable $x_i$ satisfies $1 \le x_i \le n$. -/
@[expose] def SatisfiesXBounds {k : ℕ} (n : ℕ) (x : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, 1 ≤ x i ∧ x i ≤ (n : ℤ)

lemma satisfiesXBounds_def {k : ℕ} (n : ℕ) (x : Fin k → ℤ) :
    SatisfiesXBounds n x = (∀ i : Fin k, 1 ≤ x i ∧ x i ≤ (n : ℤ)) := rfl

@[simp, grind =]
lemma satisfiesXBounds_iff {k : ℕ} {n : ℕ} {x : Fin k → ℤ} :
    SatisfiesXBounds n x ↔ ∀ i : Fin k, 1 ≤ x i ∧ x i ≤ (n : ℤ) := Iff.rfl

instance instDecidablePredSatisfiesXBounds {k : ℕ} (n : ℕ) :
    DecidablePred (@SatisfiesXBounds k n) :=
  fun x ↦ inferInstanceAs (Decidable (∀ i : Fin k, 1 ≤ x i ∧ x i ≤ (n : ℤ)))

lemma mem_Icc_of_satisfiesXBounds {k n : ℕ} {x : Fin k → ℤ}
    (hx : SatisfiesXBounds n x) (i : Fin k) :
    x i ∈ Finset.Icc (1 : ℤ) (n : ℤ) :=
  Finset.mem_Icc.mpr (hx i)

/-- **Constraint (2)** (`main.tex` line 176):
for every $i \in [k]$ and every integer $r \in [1, n]$,
$$y_i \ge h_r(x_i) = (2r + 1)x_i - r(r + 1).$$ -/
@[expose] def SatisfiesYLower {k : ℕ} (n : ℕ) (x y : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, ∀ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), secantFun r (x i) ≤ y i

lemma satisfiesYLower_def {k : ℕ} (n : ℕ) (x y : Fin k → ℤ) :
    SatisfiesYLower n x y =
      (∀ i : Fin k, ∀ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), secantFun r (x i) ≤ y i) := rfl

@[simp, grind =]
lemma satisfiesYLower_iff {k : ℕ} {n : ℕ} {x y : Fin k → ℤ} :
    SatisfiesYLower n x y ↔
      ∀ i : Fin k, ∀ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), secantFun r (x i) ≤ y i := Iff.rfl

/-- Combined **Choice Constraints** (Constraints (1) and (2),
`main.tex` lines 174--177): $1 \le x_i \le n$ and $y_i \ge h_r(x_i)$ for all $i \in [k]$ and
$r \in [1, n]$. -/
@[expose] def SatisfiesChoiceConstraints {k : ℕ} (n : ℕ) (x y : Fin k → ℤ) : Prop :=
  SatisfiesXBounds n x ∧ SatisfiesYLower n x y

lemma satisfiesChoiceConstraints_def {k : ℕ} (n : ℕ) (x y : Fin k → ℤ) :
    SatisfiesChoiceConstraints n x y = (SatisfiesXBounds n x ∧ SatisfiesYLower n x y) := rfl

@[simp, grind =]
lemma satisfiesChoiceConstraints_iff {k : ℕ} {n : ℕ} {x y : Fin k → ℤ} :
    SatisfiesChoiceConstraints n x y ↔ SatisfiesXBounds n x ∧ SatisfiesYLower n x y := Iff.rfl

/-! ### Section 3: Claim 1, Claim 2, and Lemma 1 -/

/-- **Claim 1 (single-pair form)** (`main.tex` lines 232--243):
if $1 \le t \le n$ and $y \ge h_r(t)$ for all $r \in [1, n]$, then evaluating at $r = t$ yields
$y \ge h_t(t) = t^2$. -/
theorem sq_le_of_choiceConstraints_at {n : ℕ} {t y : ℤ}
    (ht : 1 ≤ t ∧ t ≤ (n : ℤ))
    (hy : ∀ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), secantFun r t ≤ y) :
    t ^ 2 ≤ y := by
  have h := hy t (Finset.mem_Icc.mpr ht)
  rwa [secantFun_self] at h

/-- **Claim 1** (`main.tex` lines 232--243):
Constraints (1) and (2) ensure $y_i \ge x_i^2$ for every $i \in [k]$. -/
theorem sq_le_of_choiceConstraints {k n : ℕ} {x y : Fin k → ℤ}
    (h : SatisfiesChoiceConstraints n x y) (i : Fin k) :
    (x i) ^ 2 ≤ y i :=
  sq_le_of_choiceConstraints_at (h.1 i) (h.2 i)

/-- Under the choice constraints, every summand $y_i - x_i^2$ of the objective function $f$ is
nonnegative (`main.tex` line 245). -/
theorem sub_sq_nonneg_of_choiceConstraints {k n : ℕ} {x y : Fin k → ℤ}
    (h : SatisfiesChoiceConstraints n x y) (i : Fin k) :
    0 ≤ y i - (x i) ^ 2 :=
  sub_nonneg.mpr (sq_le_of_choiceConstraints h i)

/-- Algebraic factorization from the proof of Claim 2 (`main.tex` lines 260--263):
$$t^2 - h_r(t) = t^2 - ((2r + 1)t - r(r + 1)) = (t - r)(t - r - 1).$$ -/
theorem sub_secantFun_eq_mul (t r : ℤ) :
    t ^ 2 - secantFun r t = (t - r) * (t - r - 1) := by
  dsimp [secantFun]; ring

/-- The product $z(z - 1)$ of two consecutive integers is nonnegative for every $z \in \mathbb{Z}$
(`main.tex` line 264). -/
theorem zero_le_mul_sub_one (z : ℤ) : 0 ≤ z * (z - 1) := by
  rcases le_or_gt z 0 with hz | hz
  · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- For all integers $r, t \in \mathbb{Z}$, the secant value $h_r(t)$ lies below the parabola
value $t^2$: $h_r(t) \le t^2$ (`main.tex` lines 260--265). -/
theorem secantFun_le_sq (r t : ℤ) : secantFun r t ≤ t ^ 2 := by
  have h := zero_le_mul_sub_one (t - r)
  rw [← sub_secantFun_eq_mul] at h
  linarith

/-- **Claim 2 (single-pair form)** (`main.tex` lines 250--266):
if $(x_i, y_i) = (t, t^2)$ for some $t \in [1, n]$, then Constraints (1) and
(2) hold for $(x_i, y_i)$. -/
theorem choiceConstraints_at_of_sq {n : ℕ} {t y : ℤ}
    (ht : 1 ≤ t ∧ t ≤ (n : ℤ)) (hy : y = t ^ 2) :
    (1 ≤ t ∧ t ≤ (n : ℤ)) ∧ ∀ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), secantFun r t ≤ y := by
  refine ⟨ht, fun r _ ↦ ?_⟩
  rw [hy]
  exact secantFun_le_sq r t

/-- **Claim 2** (`main.tex` lines 250--266):
if for every $i \in [k]$ we have $1 \le x_i \le n$ and $y_i = x_i^2$, then Constraints
(1) and (2) are satisfied. -/
theorem choiceConstraints_of_sq {k n : ℕ} {x y : Fin k → ℤ}
    (hx : ∀ i : Fin k, 1 ≤ x i ∧ x i ≤ (n : ℤ))
    (hy : ∀ i : Fin k, y i = (x i) ^ 2) :
    SatisfiesChoiceConstraints n x y := by
  refine ⟨hx, fun i r _ ↦ ?_⟩
  rw [hy i]
  exact secantFun_le_sq r (x i)

/-- **Lemma 1, part 1 (nonnegativity)** (`main.tex` lines 270--273):
for every pair of vectors $(x, y)$ satisfying Constraints (1) and
(2), the objective value $f(x, y) = \sum_{i=1}^k (y_i - x_i^2)$ is at least $0$. -/
theorem indepSetIQPObj_nonneg_of_choiceConstraints {k n : ℕ} {x y : Fin k → ℤ}
    (h : SatisfiesChoiceConstraints n x y) :
    0 ≤ indepSetIQPObj x y :=
  Finset.sum_nonneg fun i _ ↦ sub_sq_nonneg_of_choiceConstraints h i

/-- **Lemma 1, part 2 (zero-attainment equivalence)** (`main.tex`
lines 270--273):
$(x, y)$ satisfies Constraints (1) and (2) and attains objective
value $f(x, y) = 0$ if and only if for every $i \in [k]$, $x_i \in [1, n]$ and $y_i = x_i^2$. -/
theorem indepSetIQPObj_eq_zero_iff_sq {k n : ℕ} {x y : Fin k → ℤ} :
    (SatisfiesChoiceConstraints n x y ∧ indepSetIQPObj x y = 0) ↔
      ∀ i : Fin k, (1 ≤ x i ∧ x i ≤ (n : ℤ)) ∧ y i = (x i) ^ 2 := by
  constructor
  · rintro ⟨hchoice, hsum⟩
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin k)), y i - (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_sq_nonneg_of_choiceConstraints hchoice i).mp hsum
    intro i
    exact ⟨hchoice.1 i, sub_eq_zero.mp (hzero i (Finset.mem_univ i))⟩
  · intro h
    refine ⟨choiceConstraints_of_sq (fun i ↦ (h i).1) (fun i ↦ (h i).2), ?_⟩
    rw [indepSetIQPObj_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(h i).2, sub_self]

/-- **Lemma 1, part 3 ($\le 0$ attainment equivalence)** (`main.tex`
lines 270--273):
$(x, y)$ satisfies Constraints (1) and (2) and attains objective
value $f(x, y) \le 0$ if and only if for every $i \in [k]$, $x_i \in [1, n]$ and $y_i = x_i^2$. -/
theorem indepSetIQPObj_le_zero_iff_sq {k n : ℕ} {x y : Fin k → ℤ} :
    (SatisfiesChoiceConstraints n x y ∧ indepSetIQPObj x y ≤ 0) ↔
      ∀ i : Fin k, (1 ≤ x i ∧ x i ≤ (n : ℤ)) ∧ y i = (x i) ^ 2 := by
  rw [← indepSetIQPObj_eq_zero_iff_sq]
  constructor
  · rintro ⟨hchoice, hle⟩
    exact ⟨hchoice, le_antisymm hle (indepSetIQPObj_nonneg_of_choiceConstraints hchoice)⟩
  · rintro ⟨hchoice, heq⟩
    exact ⟨hchoice, le_of_eq heq⟩

/-- **Counterexample for $n = 0$ and $k \ge 1$**: when the graph is empty ($n = 0$) and $k \ge 1$,
Constraint (1) requires $1 \le x_0 \le 0$, so the feasible set is empty and
$0$ is not the minimum over feasible pairs $(x, y)$. -/
theorem not_isLeast_indepSetIQPObj_zero_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsLeast
      ((fun p : (Fin k → ℤ) × (Fin k → ℤ) ↦ indepSetIQPObj p.1 p.2) ''
        {p | SatisfiesChoiceConstraints 0 p.1 p.2})
      0 := by
  rintro ⟨⟨⟨x, y⟩, hchoice, _⟩, _⟩
  have hx := hchoice.1 ⟨0, hk⟩
  omega

/-- **Lemma 1, part 4 (sharp characterization of minimum $0$)** (`main.tex` lines 270--273):
the minimum value of $f(x, y)$ over all integer vectors
$(x, y) \in \mathbb{Z}^k \times \mathbb{Z}^k$ satisfying Constraints (1) and
(2) is $0$ whenever $k = 0$ or $n \ge 1$. -/
theorem isLeast_indepSetIQPObj {k n : ℕ} (h : k = 0 ∨ 1 ≤ n) :
    IsLeast
      ((fun p : (Fin k → ℤ) × (Fin k → ℤ) ↦ indepSetIQPObj p.1 p.2) ''
        {p | SatisfiesChoiceConstraints n p.1 p.2})
      0 := by
  refine ⟨?_, ?_⟩
  · refine ⟨(fun _ ↦ 1, fun _ ↦ 1), ?_, ?_⟩
    · refine choiceConstraints_of_sq ?_ (fun _ ↦ by norm_num)
      intro i
      rcases h with rfl | hn
      · exact Fin.elim0 i
      · exact ⟨le_rfl, by dsimp; exact_mod_cast hn⟩
    · simp [indepSetIQPObj]
  · rintro _ ⟨⟨x, y⟩, hchoice, rfl⟩
    exact indepSetIQPObj_nonneg_of_choiceConstraints hchoice

/-- **Lemma 1, part 4 (exact equivalence)**: $0$ is the minimum value of $f(x, y)$ subject to
Constraints (1) and (2) if and only if $k = 0$ or $n \ge 1$. -/
theorem isLeast_indepSetIQPObj_iff {k n : ℕ} :
    IsLeast
      ((fun p : (Fin k → ℤ) × (Fin k → ℤ) ↦ indepSetIQPObj p.1 p.2) ''
        {p | SatisfiesChoiceConstraints n p.1 p.2})
      0 ↔ k = 0 ∨ 1 ≤ n := by
  constructor
  · intro hleast
    by_cases hk : k = 0
    · exact Or.inl hk
    · refine Or.inr ?_
      by_contra hn
      have hn0 : n = 0 := by omega
      subst hn0
      exact not_isLeast_indepSetIQPObj_zero_of_pos (Nat.pos_of_ne_zero hk) hleast
  · exact isLeast_indepSetIQPObj

/-- **Lemma 1, part 4 (minimum value is $0$)** (`main.tex` lines 270--273):
whenever $n \ge 1$, the minimum value of the objective function $f(x, y)$ over all integer vectors
$(x, y) \in \mathbb{Z}^k \times \mathbb{Z}^k$ satisfying Constraints (1) and
(2) is $0$. -/
theorem isLeast_indepSetIQPObj_of_pos {k n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      ((fun p : (Fin k → ℤ) × (Fin k → ℤ) ↦ indepSetIQPObj p.1 p.2) ''
        {p | SatisfiesChoiceConstraints n p.1 p.2})
      0 :=
  isLeast_indepSetIQPObj (Or.inr hn)

end Papers.arxiv_2608_17818
