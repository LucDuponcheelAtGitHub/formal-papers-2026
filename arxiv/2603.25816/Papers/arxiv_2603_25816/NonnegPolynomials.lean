module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Time-Varying Reach-Avoid Control Certificates for Stochastic Systems",
   arXiv:2603.25816 (v1), https://arxiv.org/abs/2603.25816. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Preliminaries: Non-negative and Sum-of-Squares Polynomials

This module formalizes Section 3 ("Preliminaries: Non-negative Polynomials") of Mazouz,
Laurenti, and Lahijanian (`arXiv:2603.25816v1`) on canonical multivariate polynomials
`MvPolynomial (Fin n) ℝ`, the sum-of-squares predicate `IsSumSq`, basic closed semialgebraic
loci `MvPolynomial.basicClosedSet`, and `TauCeti.IsSemialgebraic`.

## Main declarations

- `Papers.arxiv_2603_25816.isSumSq_iff_exists_fin_sum_sq`,
  `Papers.arxiv_2603_25816.isSumSq_iff_exists_pos_fin_sum_sq`,
  `Papers.arxiv_2603_25816.sos_eval_nonneg`: equivalence of `IsSumSq` on
  `MvPolynomial (Fin n) ℝ` with finite sums of squared polynomials (`r : ℕ` and `1 ≤ r`) and
  global pointwise non-negativity on `Fin n → ℝ`.
- `Papers.arxiv_2603_25816.sosDot`,
  `Papers.arxiv_2603_25816.basicClosedSet_range_eq`,
  `Papers.arxiv_2603_25816.mem_basicClosedSet_range_iff`,
  `Papers.arxiv_2603_25816.isSemialgebraic_basicClosedSet_range`,
  `Papers.arxiv_2603_25816.measurableSet_basicClosedSet_range`: multiplier inner product
  `∑ i : Fin l, L i * h i`, pointwise membership characterization, and semialgebraic and
  Borel-measurability bridges for basic closed semialgebraic sets
  `{x : Fin n → ℝ | ∀ i : Fin l, 0 ≤ MvPolynomial.eval x (h i)}`.
- `Papers.arxiv_2603_25816.eval_nonneg_of_sos_multiplier_decomp`,
  `Papers.arxiv_2603_25816.eval_nonneg_of_exists_sos_multiplier_decomp`,
  `Papers.arxiv_2603_25816.isCompact_image_and_eval_nonneg_of_sos_multiplier_decomp`:
  SOS multiplier non-negativity certificate on basic closed semialgebraic sets.
- `Papers.arxiv_2603_25816.eval_nonneg_of_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.eval_le_eval_of_neg_add_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.eval_le_of_neg_add_C_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.le_eval_of_sub_C_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.mem_quadraticModuleClosure_range_iff_exists_sosDot`,
  `Papers.arxiv_2603_25816.exists_sosDot_isSumSq_of_forall_eval_pos`,
  `Papers.arxiv_2603_25816.counterexample_cor_sosp1`: repaired SOS subtraction sufficiency
  certificates, quadratic-module characterization, Putinar strict-positivity converse, and an
  explicit univariate counterexample on `[-1, 1]` refuting literal necessity under weak
  non-negativity.

## Source correspondence

Corresponds to `TAC/sections/3_prelims.tex`
(`arXiv:2603.25816v1`):
- Definition 2 (`TAC/sections/3_prelims.tex:12-17`):
  `Papers.arxiv_2603_25816.isSumSq_iff_exists_fin_sum_sq`,
  `Papers.arxiv_2603_25816.isSumSq_iff_exists_pos_fin_sum_sq`,
  `Papers.arxiv_2603_25816.sos_eval_nonneg`.
- Section 3 basic closed semialgebraic sets and multiplier notation
  (`TAC/sections/3_prelims.tex:19-32`):
  `Papers.arxiv_2603_25816.sosDot`,
  `Papers.arxiv_2603_25816.basicClosedSet_range_eq`,
  `Papers.arxiv_2603_25816.mem_basicClosedSet_range_iff`,
  `Papers.arxiv_2603_25816.isSemialgebraic_basicClosedSet_range`,
  `Papers.arxiv_2603_25816.measurableSet_basicClosedSet_range`.
- Proposition 1 (`TAC/sections/3_prelims.tex:20-26`):
  `Papers.arxiv_2603_25816.eval_nonneg_of_sos_multiplier_decomp`,
  `Papers.arxiv_2603_25816.eval_nonneg_of_exists_sos_multiplier_decomp`,
  `Papers.arxiv_2603_25816.isCompact_image_and_eval_nonneg_of_sos_multiplier_decomp`.
- Corollary 2 (`TAC/sections/3_prelims.tex:28-33`):
  `Papers.arxiv_2603_25816.eval_nonneg_of_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.eval_le_eval_of_neg_add_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.eval_le_of_neg_add_C_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.le_eval_of_sub_C_sub_sosDot_isSumSq`,
  `Papers.arxiv_2603_25816.exists_sosDot_isSumSq_of_forall_eval_pos`,
  `Papers.arxiv_2603_25816.counterexample_cor_sosp1`.

## Formalization Notes

In `TAC/sections/3_prelims.tex:28-33` (`arXiv:2603.25816v1`), Corollary 2
states that if $\gamma(x)$ is non-negative on $X = \{x \in \mathbb{R}^n \mid h_i(x) \ge 0\}$
and $\mathcal{L}$ is a vector of SOS polynomials, then
$\gamma(x) - \mathcal{L}^\top h(x) \in \Lambda$. Downstream in Section 5
(`TAC/sections/5_sos.tex:54`), the paper invokes the sufficiency implication
(`eval_nonneg_of_sub_sosDot_isSumSq`): if $\mathcal{L}_i \in \Lambda$ and
$\gamma - \mathcal{L}^\top h \in \Lambda$, then $\gamma(x) \ge 0$ on $X$. Even under the
existential reading ($\exists \mathcal{L} \in \Lambda^l$ with
$\gamma - \mathcal{L}^\top h \in \Lambda$), weak non-negativity $\gamma \ge 0$ on a nonempty
compact basic closed semialgebraic set with an Archimedean quadratic module does not suffice:
`counterexample_cor_sosp1` proves that on $[-1, 1]$ defined by $h_0(x) = (1 - x_0)^3$ and
$h_1(x) = 1 + x_0$, the polynomial $\gamma(x) = 1 - x_0$ is non-negative on $X$ and the
generated quadratic module is Archimedean, yet no SOS multipliers $\mathcal{L}$ satisfy
$\gamma - \mathcal{L}^\top h \in \Lambda$. Under strict positivity $\gamma(x) > 0$ on $X$ and
the Archimedean hypothesis, Putinar's Positivstellensatz yields the converse
(`exists_sosDot_isSumSq_of_forall_eval_pos`).
-/

public section

namespace Papers.arxiv_2603_25816

open MvPolynomial

section SumOfSquaresPreliminaries

/-- A multivariate real polynomial `p : MvPolynomial (Fin n) ℝ` is a sum of squares (`IsSumSq`)
if and only if `p = ∑ i : Fin r, lam i ^ 2` for some `r : ℕ` and family
`lam : Fin r → MvPolynomial (Fin n) ℝ`. -/
theorem isSumSq_iff_exists_fin_sum_sq {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsSumSq p ↔
      ∃ (r : ℕ) (lam : Fin r → MvPolynomial (Fin n) ℝ), p = ∑ i : Fin r, lam i ^ 2 := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, lam, hp⟩ ↦ hp ▸ IsSumSq.sum_sq Finset.univ lam⟩
  induction hp with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add a _ ih =>
    obtain ⟨r, lam, rfl⟩ := ih
    exact ⟨r + 1, Fin.cons a lam, by rw [Fin.sum_univ_succ]; simp [sq]⟩

/-- Positive-length sum-of-squares characterization: `p : MvPolynomial (Fin n) ℝ` satisfies
`IsSumSq p` if and only if `p = ∑ i : Fin r, lam i ^ 2` for some `r ≥ 1` and polynomial family
`lam : Fin r → MvPolynomial (Fin n) ℝ`. -/
theorem isSumSq_iff_exists_pos_fin_sum_sq {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsSumSq p ↔ ∃ r : ℕ, 1 ≤ r ∧
      ∃ lam : Fin r → MvPolynomial (Fin n) ℝ, p = ∑ i : Fin r, lam i ^ 2 := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, _, lam, hp⟩ ↦ hp ▸ IsSumSq.sum_sq Finset.univ lam⟩
  obtain ⟨r, lam, rfl⟩ := isSumSq_iff_exists_fin_sum_sq.mp hp
  exact ⟨r + 1, Nat.le_add_left 1 r, Fin.cons 0 lam, by rw [Fin.sum_univ_succ]; simp⟩

/-- Every sum-of-squares polynomial `p : MvPolynomial (Fin n) ℝ` evaluates non-negatively at
every point `x : Fin n → ℝ`. -/
theorem sos_eval_nonneg {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : IsSumSq p)
    (x : Fin n → ℝ) : 0 ≤ eval x p :=
  isSumSq_eval_nonneg hp x

/-- Formal polynomial inner product `∑ i : Fin l, L i * h i` pairing a multiplier vector `L`
with a constraint polynomial vector `h`. -/
@[nolint defsWithUnderscore]
noncomputable def sosDot {n l : ℕ} (L h : Fin l → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin l, L i * h i

/-- Explicit definitional formula for `sosDot`. -/
theorem sosDot_def {n l : ℕ} (L h : Fin l → MvPolynomial (Fin n) ℝ) :
    sosDot L h = ∑ i : Fin l, L i * h i := by rfl

/-- Pointwise evaluation of `sosDot L h` at `x : Fin n → ℝ`. -/
@[simp, grind =]
theorem eval_sosDot {n l : ℕ} (L h : Fin l → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (sosDot L h) = ∑ i : Fin l, eval x (L i) * eval x (h i) := by
  simp [sosDot]

/-- Left zero law for `sosDot`. -/
@[simp]
theorem sosDot_zero_left {n l : ℕ} (h : Fin l → MvPolynomial (Fin n) ℝ) : sosDot 0 h = 0 := by
  simp [sosDot]

/-- Right zero law for `sosDot`. -/
@[simp]
theorem sosDot_zero_right {n l : ℕ} (L : Fin l → MvPolynomial (Fin n) ℝ) : sosDot L 0 = 0 := by
  simp [sosDot]

/-- Left additivity of `sosDot` in the multiplier family. -/
theorem sosDot_add_left {n l : ℕ} (L₁ L₂ h : Fin l → MvPolynomial (Fin n) ℝ) :
    sosDot (L₁ + L₂) h = sosDot L₁ h + sosDot L₂ h := by
  simp only [sosDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `sosDot` in the constraint family. -/
theorem sosDot_add_right {n l : ℕ} (L h₁ h₂ : Fin l → MvPolynomial (Fin n) ℝ) :
    sosDot L (h₁ + h₂) = sosDot L h₁ + sosDot L h₂ := by
  simp only [sosDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Factoring a common polynomial multiplier out of the left argument of `sosDot`. -/
theorem sosDot_mul_left {n l : ℕ} (q : MvPolynomial (Fin n) ℝ)
    (L h : Fin l → MvPolynomial (Fin n) ℝ) :
    sosDot (fun i ↦ q * L i) h = q * sosDot L h := by
  simp only [sosDot, Finset.mul_sum, mul_assoc]

/-- Symmetry of the polynomial inner product `sosDot`. -/
theorem sosDot_comm {n l : ℕ} (L h : Fin l → MvPolynomial (Fin n) ℝ) :
    sosDot L h = sosDot h L := by
  simp only [sosDot, mul_comm]

/-- The basic closed semialgebraic set generated by the range of
`h : Fin l → MvPolynomial (Fin n) ℝ` is `{x : Fin n → ℝ | ∀ i : Fin l, 0 ≤ eval x (h i)}`. -/
theorem basicClosedSet_range_eq {n l : ℕ} (h : Fin l → MvPolynomial (Fin n) ℝ) :
    basicClosedSet (Set.range h) = {x : Fin n → ℝ | ∀ i : Fin l, 0 ≤ eval x (h i)} := by
  ext x; simp [mem_basicClosedSet_iff]

/-- Pointwise membership criterion for `MvPolynomial.basicClosedSet (Set.range h)`. -/
theorem mem_basicClosedSet_range_iff {n l : ℕ} {h : Fin l → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ basicClosedSet (Set.range h) ↔ ∀ i : Fin l, 0 ≤ eval x (h i) := by
  simp [mem_basicClosedSet_iff]

/-- Every basic closed locus defined by finitely many polynomial inequalities `h i ≥ 0` is a
semialgebraic subset of `Fin n → ℝ`. -/
theorem isSemialgebraic_basicClosedSet_range {n l : ℕ}
    (h : Fin l → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic (basicClosedSet (Set.range h)) := by
  have heq : basicClosedSet (Set.range h) = ⋂ i : Fin l, {x : Fin n → ℝ | 0 ≤ eval x (h i)} := by
    ext x; simp [mem_basicClosedSet_iff]
  exact heq ▸ TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_nonneg (h i)

/-- Every basic closed semialgebraic locus `MvPolynomial.basicClosedSet (Set.range h)` is
topologically closed in `Fin n → ℝ`. -/
theorem isClosed_basicClosedSet_range {n l : ℕ} (h : Fin l → MvPolynomial (Fin n) ℝ) :
    IsClosed (basicClosedSet (Set.range h)) :=
  isClosed_basicClosedSet (Set.range h)

/-- Every basic closed semialgebraic locus `MvPolynomial.basicClosedSet (Set.range h)` is Borel
measurable in `Fin n → ℝ`. -/
theorem measurableSet_basicClosedSet_range {n l : ℕ} (h : Fin l → MvPolynomial (Fin n) ℝ) :
    MeasurableSet (basicClosedSet (Set.range h)) :=
  (isClosed_basicClosedSet_range h).measurableSet

/-- When every multiplier `L i` is a sum of squares, `sosDot L h` evaluates non-negatively at
every point of `MvPolynomial.basicClosedSet (Set.range h)`. -/
theorem eval_sosDot_nonneg_of_mem_basicClosedSet {n l : ℕ}
    {L h : Fin l → MvPolynomial (Fin n) ℝ} (hL : ∀ i : Fin l, IsSumSq (L i))
    {x : Fin n → ℝ} (hx : x ∈ basicClosedSet (Set.range h)) :
    0 ≤ eval x (sosDot L h) := by
  rw [eval_sosDot]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sos_eval_nonneg (hL i) x) (mem_basicClosedSet_range_iff.mp hx i)

end SumOfSquaresPreliminaries

section SemialgebraicNonnegativityCertificates

/-- Sufficiency of a sum-of-squares multiplier decomposition: if `γ = lam₀ + sosDot L h` where
`lam₀` and each `L i` are sums of squares, then `0 ≤ eval x γ` for all
`x ∈ MvPolynomial.basicClosedSet (Set.range h)`. -/
theorem eval_nonneg_of_sos_multiplier_decomp {n l : ℕ}
    {h L : Fin l → MvPolynomial (Fin n) ℝ} {lam₀ γ : MvPolynomial (Fin n) ℝ}
    (hlam₀ : IsSumSq lam₀) (hL : ∀ i : Fin l, IsSumSq (L i))
    (hγ : γ = lam₀ + sosDot L h) :
    ∀ x ∈ basicClosedSet (Set.range h), 0 ≤ eval x γ := by
  intro x hx
  rw [hγ, map_add]
  exact add_nonneg (sos_eval_nonneg hlam₀ x) (eval_sosDot_nonneg_of_mem_basicClosedSet hL hx)

/-- Existential form of the sum-of-squares multiplier certificate on a basic closed
semialgebraic set `MvPolynomial.basicClosedSet (Set.range h)`. -/
theorem eval_nonneg_of_exists_sos_multiplier_decomp {n l : ℕ}
    {h : Fin l → MvPolynomial (Fin n) ℝ} {γ : MvPolynomial (Fin n) ℝ}
    (hdecomp : ∃ (lam₀ : MvPolynomial (Fin n) ℝ) (L : Fin l → MvPolynomial (Fin n) ℝ),
      IsSumSq lam₀ ∧ (∀ i : Fin l, IsSumSq (L i)) ∧ γ = lam₀ + sosDot L h) :
    ∀ x ∈ basicClosedSet (Set.range h), 0 ≤ eval x γ := by
  obtain ⟨lam₀, L, hlam₀, hL, hγ⟩ := hdecomp
  exact eval_nonneg_of_sos_multiplier_decomp hlam₀ hL hγ

/-- On a compact basic closed semialgebraic set `MvPolynomial.basicClosedSet (Set.range h)`, any
polynomial admitting a sum-of-squares multiplier decomposition `γ = lam₀ + sosDot L h` has
compact non-negative image on that set. -/
theorem isCompact_image_and_eval_nonneg_of_sos_multiplier_decomp {n l : ℕ}
    {h L : Fin l → MvPolynomial (Fin n) ℝ} {lam₀ γ : MvPolynomial (Fin n) ℝ}
    (hK : IsCompact (basicClosedSet (Set.range h)))
    (hlam₀ : IsSumSq lam₀) (hL : ∀ i : Fin l, IsSumSq (L i))
    (hγ : γ = lam₀ + sosDot L h) :
    IsCompact ((fun x ↦ eval x γ) '' basicClosedSet (Set.range h)) ∧
      ∀ x ∈ basicClosedSet (Set.range h), 0 ≤ eval x γ :=
  ⟨hK.image (continuous_eval γ), eval_nonneg_of_sos_multiplier_decomp hlam₀ hL hγ⟩

/-- Subtraction-form sum-of-squares certificate: if each multiplier `L i` is a sum of squares
and `γ - sosDot L h` is a sum of squares, then `γ` is non-negative on
`MvPolynomial.basicClosedSet (Set.range h)`. -/
theorem eval_nonneg_of_sub_sosDot_isSumSq {n l : ℕ}
    {h L : Fin l → MvPolynomial (Fin n) ℝ} {γ : MvPolynomial (Fin n) ℝ}
    (hL : ∀ i : Fin l, IsSumSq (L i)) (hsub : IsSumSq (γ - sosDot L h)) :
    ∀ x ∈ basicClosedSet (Set.range h), 0 ≤ eval x γ :=
  eval_nonneg_of_sos_multiplier_decomp hsub hL (sub_add_cancel γ (sosDot L h)).symm

/-- Polynomial domination certificate on `MvPolynomial.basicClosedSet (Set.range h)`: if each
`L i` is a sum of squares and `-p + q - sosDot L h` is a sum of squares, then
`eval x p ≤ eval x q` for every `x` in the basic closed set. -/
theorem eval_le_eval_of_neg_add_sub_sosDot_isSumSq {n l : ℕ}
    {h L : Fin l → MvPolynomial (Fin n) ℝ} {p q : MvPolynomial (Fin n) ℝ}
    (hL : ∀ i : Fin l, IsSumSq (L i)) (hsos : IsSumSq (-p + q - sosDot L h)) :
    ∀ x ∈ basicClosedSet (Set.range h), eval x p ≤ eval x q := by
  intro x hx
  have h0 := eval_nonneg_of_sub_sosDot_isSumSq hL hsos x hx
  simp only [map_add, map_neg] at h0; linarith

/-- Constant upper-bound SOS certificate: if each `L i` is a sum of squares and
`-p + C c - sosDot L h` is a sum of squares, then `eval x p ≤ c` for all
`x ∈ MvPolynomial.basicClosedSet (Set.range h)`. -/
theorem eval_le_of_neg_add_C_sub_sosDot_isSumSq {n l : ℕ}
    {h L : Fin l → MvPolynomial (Fin n) ℝ} {p : MvPolynomial (Fin n) ℝ} {c : ℝ}
    (hL : ∀ i : Fin l, IsSumSq (L i)) (hsos : IsSumSq (-p + C c - sosDot L h)) :
    ∀ x ∈ basicClosedSet (Set.range h), eval x p ≤ c := fun x hx ↦ by
  simpa using eval_le_eval_of_neg_add_sub_sosDot_isSumSq hL hsos x hx

/-- Constant lower-bound SOS certificate: if each `L i` is a sum of squares and
`p - C c - sosDot L h` is a sum of squares, then `c ≤ eval x p` for all
`x ∈ MvPolynomial.basicClosedSet (Set.range h)`. -/
theorem le_eval_of_sub_C_sub_sosDot_isSumSq {n l : ℕ}
    {h L : Fin l → MvPolynomial (Fin n) ℝ} {p : MvPolynomial (Fin n) ℝ} {c : ℝ}
    (hL : ∀ i : Fin l, IsSumSq (L i)) (hsos : IsSumSq (p - C c - sosDot L h)) :
    ∀ x ∈ basicClosedSet (Set.range h), c ≤ eval x p := by
  intro x hx
  have h0 := eval_nonneg_of_sub_sosDot_isSumSq hL hsos x hx
  simp only [map_sub, eval_C] at h0; linarith

/-- Membership in `AddSubmonoid.quadraticModuleClosure (Set.range h)` is equivalent to admitting
sum-of-squares multipliers `L` such that `γ - sosDot L h` is a sum of squares. -/
theorem mem_quadraticModuleClosure_range_iff_exists_sosDot {n l : ℕ}
    {h : Fin l → MvPolynomial (Fin n) ℝ} {γ : MvPolynomial (Fin n) ℝ} :
    γ ∈ AddSubmonoid.quadraticModuleClosure (Set.range h) ↔
      ∃ L : Fin l → MvPolynomial (Fin n) ℝ,
        (∀ i : Fin l, IsSumSq (L i)) ∧ IsSumSq (γ - sosDot L h) := by
  classical
  refine ⟨fun hmem ↦ ?_, fun ⟨L, hL, hsub⟩ ↦ ?_⟩
  · let S : AddSubmonoid (MvPolynomial (Fin n) ℝ) :=
      { carrier := {q | ∃ L : Fin l → MvPolynomial (Fin n) ℝ,
          (∀ i : Fin l, IsSumSq (L i)) ∧ IsSumSq (q - sosDot L h)}
        zero_mem' := ⟨0, fun _ ↦ .zero, by simp⟩
        add_mem' := fun {q₁ q₂} ⟨L₁, hL₁, hs₁⟩ ⟨L₂, hL₂, hs₂⟩ ↦
          ⟨L₁ + L₂, fun i ↦ (hL₁ i).add (hL₂ i),
            (show q₁ + q₂ - sosDot (L₁ + L₂) h =
              (q₁ - sosDot L₁ h) + (q₂ - sosDot L₂ h) by rw [sosDot_add_left]; ring) ▸
              hs₁.add hs₂⟩ }
    have hS_qm : S.IsQuadraticModule := AddSubmonoid.isQuadraticModule_iff.mpr
      ⟨⟨0, fun _ ↦ .zero, by simp⟩, fun a q ⟨L, hL, hs⟩ ↦
        ⟨fun i ↦ a ^ 2 * L i, fun i ↦ (IsSquare.sq a).isSumSq.mul (hL i),
          (show a ^ 2 * q - sosDot (fun i ↦ a ^ 2 * L i) h = a ^ 2 * (q - sosDot L h) by
            rw [sosDot_mul_left, mul_sub]) ▸ (IsSquare.sq a).isSumSq.mul hs⟩⟩
    have hrange : Set.range h ⊆ (S : Set (MvPolynomial (Fin n) ℝ)) := by
      rintro _ ⟨i₀, rfl⟩
      refine ⟨Pi.single i₀ 1, fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i i₀ with rfl | hne <;> simp [*]
      · simp [sosDot, Pi.single_apply]
    exact (AddSubmonoid.quadraticModuleClosure_le_iff hS_qm).mpr hrange hmem
  · have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range h)
    have hdot_mem : sosDot L h ∈ AddSubmonoid.quadraticModuleClosure (Set.range h) := by
      rw [sosDot_def]
      exact sum_mem fun i _ ↦ hqm.isSumSq_mul_mem (hL i)
        (AddSubmonoid.subset_quadraticModuleClosure (Set.range h) ⟨i, rfl⟩)
    exact (sub_add_cancel γ (sosDot L h)) ▸
      AddSubmonoid.add_mem _ (hqm.mem_of_isSumSq hsub) hdot_mem

/-- Putinar Positivstellensatz converse: when
`AddSubmonoid.quadraticModuleClosure (Set.range h)` is Archimedean and `γ` is strictly positive
on `MvPolynomial.basicClosedSet (Set.range h)`, there exist sum-of-squares multipliers `L` such
that `γ - sosDot L h` is a sum of squares. -/
theorem exists_sosDot_isSumSq_of_forall_eval_pos {n l : ℕ}
    {h : Fin l → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range h)).IsArchimedeanQuadraticModule)
    {γ : MvPolynomial (Fin n) ℝ}
    (hγ : ∀ x ∈ basicClosedSet (Set.range h), 0 < eval x γ) :
    ∃ L : Fin l → MvPolynomial (Fin n) ℝ,
      (∀ i : Fin l, IsSumSq (L i)) ∧ IsSumSq (γ - sosDot L h) := by
  rw [← mem_quadraticModuleClosure_range_iff_exists_sosDot]
  refine mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch ?_
  rwa [basicClosedSet_quadraticModuleClosure]

end SemialgebraicNonnegativityCertificates

section Counterexample

private noncomputable def shiftAtOneHom : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun _ ↦ 1 - Polynomial.X)

private lemma shiftAtOneHom_X : shiftAtOneHom (X 0) = 1 - Polynomial.X :=
  eval₂Hom_X' Polynomial.C (fun _ ↦ 1 - Polynomial.X) 0

private lemma isSumSq_map_ringHom {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {p : R} (hp : IsSumSq p) : IsSumSq (φ p) := by
  induction hp with
  | zero => simp
  | sq_add a _ ih => rw [map_add, map_mul]; exact .sq_add (φ a) ih

private lemma poly_eval_zero_nonneg_of_isSumSq {P : Polynomial ℝ} (hP : IsSumSq P) :
    0 ≤ P.eval 0 := by
  induction hP with
  | zero => simp
  | sq_add A _ ih =>
    rw [Polynomial.eval_add, Polynomial.eval_mul]
    exact add_nonneg (mul_self_nonneg (A.eval 0)) ih

private lemma poly_coeff_zero_and_one_eq_zero_of_isSumSq {P : Polynomial ℝ} (hP : IsSumSq P)
    (hev : P.eval 0 = 0) : P.coeff 0 = 0 ∧ P.coeff 1 = 0 := by
  induction hP with
  | zero => simp
  | @sq_add A B hsB ih =>
    rw [Polynomial.eval_add, Polynomial.eval_mul] at hev
    have hB_nonneg := poly_eval_zero_nonneg_of_isSumSq hsB
    have hA_ev : A.eval 0 = 0 := mul_self_eq_zero.mp
      (by linarith [mul_self_nonneg (A.eval 0)])
    have hA0 : A.coeff 0 = 0 := Polynomial.coeff_zero_eq_eval_zero A ▸ hA_ev
    obtain ⟨hB0, hB1⟩ := ih (by linarith [mul_self_nonneg (A.eval 0)])
    have hAA0 : (A * A).coeff 0 = 0 := by rw [Polynomial.mul_coeff_zero, hA0, zero_mul]
    have hAA1 : (A * A).coeff 1 = 0 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero]; simp [hA0]
    exact ⟨by rw [Polynomial.coeff_add, hAA0, hB0, add_zero],
      by rw [Polynomial.coeff_add, hAA1, hB1, add_zero]⟩

/-- Counterexample on `n = 1, l = 2` with `h 0 = (1 - X 0) ^ 3`, `h 1 = 1 + X 0`, and
`γ = 1 - X 0`: the basic closed semialgebraic locus is `[-1, 1]` (nonempty and compact), the
generated quadratic module is Archimedean, and `γ` is non-negative on `[-1, 1]`, yet no
sum-of-squares multiplier family `L` makes `γ - sosDot L h` a sum of squares. -/
theorem counterexample_cor_sosp1 :
    let h : Fin 2 → MvPolynomial (Fin 1) ℝ := ![(1 - X 0) ^ 3, 1 + X 0]
    let γ : MvPolynomial (Fin 1) ℝ := 1 - X 0
    basicClosedSet (Set.range h) = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1} ∧
      (basicClosedSet (Set.range h)).Nonempty ∧
      IsCompact (basicClosedSet (Set.range h)) ∧
      (AddSubmonoid.quadraticModuleClosure (Set.range h)).IsArchimedeanQuadraticModule ∧
      (∀ x ∈ basicClosedSet (Set.range h), 0 ≤ eval x γ) ∧
      ¬ ∃ L : Fin 2 → MvPolynomial (Fin 1) ℝ,
          (∀ i : Fin 2, IsSumSq (L i)) ∧ IsSumSq (γ - sosDot L h) := by
  intro h γ
  have hset : basicClosedSet (Set.range h) = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
    ext x
    rw [mem_basicClosedSet_range_iff, Fin.forall_fin_two, Set.mem_ofPred_eq, Set.mem_Icc]
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_pow, map_sub, map_add, map_one, eval_X]
    refine ⟨fun ⟨hcube, hlin⟩ ↦ ⟨by linarith, ?_⟩,
      fun ⟨hlo, hhi⟩ ↦ ⟨pow_nonneg (by linarith) 3, by linarith⟩⟩
    by_contra! hgt
    nlinarith [sq_pos_of_neg (by linarith : 1 - x 0 < 0)]
  have hArch :
      (AddSubmonoid.quadraticModuleClosure (Set.range h)).IsArchimedeanQuadraticModule := by
    let M := AddSubmonoid.quadraticModuleClosure (Set.range h)
    have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range h)
    refine AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr ⟨hM, fun i ↦ ?_⟩
    fin_cases i; refine ⟨5, ?_⟩
    have hh0 : h 0 ∈ M := AddSubmonoid.subset_quadraticModuleClosure (Set.range h) ⟨0, rfl⟩
    have hh1 : h 1 ∈ M := AddSubmonoid.subset_quadraticModuleClosure (Set.range h) ⟨1, rfl⟩
    have hhalf_sq : (C (Real.sqrt (1 / 2)) : MvPolynomial (Fin 1) ℝ) ^ 2 = C (1 / 2) := by
      rw [← map_pow, Real.sq_sqrt (by positivity)]
    have hident : (5 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 =
        (C (Real.sqrt (1 / 2))) ^ 2 * h 0 +
          (C (Real.sqrt (1 / 2)) * (3 - X 0)) ^ 2 * h 1 := by
      have hmul : (C (Real.sqrt (1 / 2)) * (3 - X 0 : MvPolynomial (Fin 1) ℝ)) ^ 2 =
          C (1 / 2) * (3 - X 0) ^ 2 := by rw [mul_pow, hhalf_sq]
      rw [hhalf_sq, hmul]; dsimp [h]
      have hc5 : (5 : MvPolynomial (Fin 1) ℝ) = C (1 / 2) * 10 := by
        rw [← map_ofNat C 5, ← map_ofNat C 10, ← map_mul]; norm_num
      have hc1 : (1 : MvPolynomial (Fin 1) ℝ) = C (1 / 2) * 2 := by
        rw [← map_one C, ← map_ofNat C 2, ← map_mul]; norm_num
      calc (5 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2
          = C (1 / 2) * 10 - 1 * X 0 ^ 2 := by rw [hc5, one_mul]
        _ = C (1 / 2) * 10 - (C (1 / 2) * 2) * X 0 ^ 2 := by rw [hc1]
        _ = C (1 / 2) * (1 - X 0) ^ 3 + C (1 / 2) * (3 - X 0) ^ 2 * (1 + X 0) := by ring
    exact hident ▸ M.add_mem (hM.sq_mul_mem _ hh0) (hM.sq_mul_mem _ hh1)
  have hne : (basicClosedSet (Set.range h)).Nonempty := ⟨0, by rw [hset]; norm_num⟩
  have hK : IsCompact (basicClosedSet (Set.range h)) :=
    basicClosedSet_quadraticModuleClosure (Set.range h) ▸ hArch.isCompact_basicClosedSet
  have hnonneg : ∀ x ∈ basicClosedSet (Set.range h), 0 ≤ eval x γ := by
    intro x hx; rw [hset, Set.mem_ofPred_eq, Set.mem_Icc] at hx
    simp only [γ, map_sub, map_one, eval_X]; linarith
  refine ⟨hset, hne, hK, hArch, hnonneg, ?_⟩
  rintro ⟨L, hL, hs₀⟩
  let S₀ : Polynomial ℝ := shiftAtOneHom (γ - sosDot L h)
  let Q₀ : Polynomial ℝ := shiftAtOneHom (L 0)
  let Q₁ : Polynomial ℝ := shiftAtOneHom (L 1)
  have hS₀ : IsSumSq S₀ := isSumSq_map_ringHom shiftAtOneHom hs₀
  have hQ₁ : IsSumSq Q₁ := isSumSq_map_ringHom shiftAtOneHom (hL 1)
  have hpoly : (Polynomial.X : Polynomial ℝ) =
      S₀ + Q₀ * Polynomial.X ^ 3 + Q₁ * (2 - Polynomial.X) := by
    have hγ_eq : γ = (γ - sosDot L h) + (L 0 * h 0 + L 1 * h 1) := by
      rw [sosDot_def, Fin.sum_univ_two]; ring
    have hmap := congrArg shiftAtOneHom hγ_eq
    have hγ_map : shiftAtOneHom γ = Polynomial.X := by
      dsimp [γ]; rw [map_sub, map_one, shiftAtOneHom_X]; ring
    have hh0_map : shiftAtOneHom (h 0) = Polynomial.X ^ 3 := by
      simp only [h, Matrix.cons_val_zero, map_pow, map_sub, map_one, shiftAtOneHom_X]; ring
    have hh1_map : shiftAtOneHom (h 1) = 2 - Polynomial.X := by
      simp only [h, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_one,
        shiftAtOneHom_X]; ring
    rw [hγ_map, map_add, map_add, map_mul, map_mul, hh0_map, hh1_map] at hmap
    simpa [S₀, Q₀, Q₁, add_assoc] using hmap
  have hev0 : S₀.eval 0 + 2 * Q₁.eval 0 = 0 := by
    have h0 := congrArg (Polynomial.eval 0) hpoly; simp at h0; linarith
  have hS₀_nonneg := poly_eval_zero_nonneg_of_isSumSq hS₀
  have hQ₁_nonneg := poly_eval_zero_nonneg_of_isSumSq hQ₁
  obtain ⟨_, hS₀_c1⟩ := poly_coeff_zero_and_one_eq_zero_of_isSumSq hS₀ (by linarith)
  obtain ⟨hQ₁_c0, hQ₁_c1⟩ := poly_coeff_zero_and_one_eq_zero_of_isSumSq hQ₁ (by linarith)
  have hc1 := congrArg (fun P : Polynomial ℝ ↦ P.coeff 1) hpoly
  have hcube_c1 : (Q₀ * Polynomial.X ^ 3).coeff 1 = 0 := by
    have hrew : Q₀ * Polynomial.X ^ 3 = Q₀ * Polynomial.X * Polynomial.X * Polynomial.X := by
      ring
    rw [hrew, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero]
  have hlin_c1 : (Q₁ * (2 - Polynomial.X)).coeff 1 = 0 := by
    have hrew : Q₁ * (2 - Polynomial.X) = Polynomial.C 2 * Q₁ - Q₁ * Polynomial.X := by
      rw [Polynomial.C_ofNat]; ring
    rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      hQ₁_c1, hQ₁_c0, mul_zero, sub_self]
  rw [Polynomial.coeff_X_one, Polynomial.coeff_add, Polynomial.coeff_add,
    hS₀_c1, hcube_c1, hlin_c1] at hc1
  norm_num at hc1

end Counterexample

end Papers.arxiv_2603_25816

end
