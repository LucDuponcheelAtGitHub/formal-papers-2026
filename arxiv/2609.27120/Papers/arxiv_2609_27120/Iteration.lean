module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Razo and Eliahu Cohen, "Dual Boundary Condition Inference: A Two-Boundary Product Rule and Its
Implications", arXiv:2609.27120 (v1), https://arxiv.org/abs/2609.27120v1. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_27120.Operator

/-!
# Iterated Dual Boundary Condition Inference and Equal-Energy Fixed Points

This module formalizes the iteration dynamics of the Dual Boundary Condition Inference (DBCI)
operator with a fixed backward boundary weight $p_{\mathrm{bwd}}$ on a finite outcome space $X$:
the closed-form $k$-fold iterate $T^k[p_{\mathrm{fwd}}]$, its interpretation as annealing at
inverse temperature $k\beta$ under exponential-family backward weights, the exact fixed-point
characterization $T[p] = p \iff p_{\mathrm{bwd}}$ is constant on $\mathrm{supp}(p)$, level-set
stationarity when $p_{\mathrm{bwd}}$ varies globally, and convergence of $T^k[p_{\mathrm{fwd}}]$
to the equal-energy fixed point supported on the minimum-energy subset of
$\mathrm{supp}(p_{\mathrm{fwd}})$.

## Main declarations

- `Papers.arxiv_2609_27120.iterDBCI`: the one-step iterated DBCI map
  $T[p] = \mathrm{dbciOperator}(p, p_{\mathrm{bwd}})$.
- `Papers.arxiv_2609_27120.isProbDist_iterDBCI`,
  `Papers.arxiv_2609_27120.isProbDist_iterDBCI_iterate`,
  `Papers.arxiv_2609_27120.iterDBCI_iterate_eq`,
  `Papers.arxiv_2609_27120.iterDBCI_iterate_boltzmann`: preservation of
  `ProbabilityTheory.IsProbDist` and closed forms for $T^k[p_{\mathrm{fwd}}]$.
- `Papers.arxiv_2609_27120.iterDBCI_fixed_point_iff`,
  `Papers.arxiv_2609_27120.iterDBCI_fixed_point_iff_exists`: characterization of fixed points
  of `iterDBCI` by constancy of $p_{\mathrm{bwd}}$ on $\mathrm{supp}(p)$.
- `Papers.arxiv_2609_27120.iterDBCI_eq_of_eqOn_support`,
  `Papers.arxiv_2609_27120.iterDBCI_eq_self_of_support_subset_levelSet`,
  `Papers.arxiv_2609_27120.exists_isProbDist_restrict_levelSet_fixed_point`,
  `Papers.arxiv_2609_27120.exists_iterDBCI_fixed_point_nonconst_pbwd`: support-locality and
  level-set fixed points when $p_{\mathrm{bwd}}$ is not globally constant.
- `Papers.arxiv_2609_27120.minSupportEnergy`,
  `Papers.arxiv_2609_27120.minSupportEnergy_isLeast`,
  `Papers.arxiv_2609_27120.minEnergySupport`,
  `Papers.arxiv_2609_27120.iterLimitDist`: minimum backward energy on the forward support
  and the limiting equal-energy distribution $p_\infty$.
- `Papers.arxiv_2609_27120.isProbDist_iterLimitDist`,
  `Papers.arxiv_2609_27120.tendsto_iterDBCI_iterate_apply`,
  `Papers.arxiv_2609_27120.tendsto_iterDBCI_iterate`,
  `Papers.arxiv_2609_27120.iterDBCI_iterLimitDist`,
  `Papers.arxiv_2609_27120.support_iterLimitDist`,
  `Papers.arxiv_2609_27120.iterLimitDist_support`,
  `Papers.arxiv_2609_27120.iterLimitDist_ratio_eq`,
  `Papers.arxiv_2609_27120.iterLimitDist_add_const`: convergence to the equal-energy fixed
  point and division of labour between the forward and backward boundaries.
- `Papers.arxiv_2609_27120.exists_boltzmann_param_of_pos`,
  `Papers.arxiv_2609_27120.tendsto_iterDBCI_iterate_of_pos`: canonical Boltzmann
  parameterization $E(x) = -\log p_{\mathrm{bwd}}(x)$, $\beta = 1$, $c = 1$ for strictly positive
  $p_{\mathrm{bwd}}$.
- `Papers.arxiv_2609_27120.exists_iterLimitDist_fin_three_nonuniform_nonDirac`:
  non-vacuity witness on $\mathrm{Fin}\,3$ with a two-element minimum-energy support and unequal
  forward mass.

## Source correspondence

In `main.tex` (`arXiv:2609.27120v1`):
- Section 7: `iterDBCI`, `iterDBCI_def`,
  `iterDBCI_apply`, `isProbDist_iterDBCI`, `isProbDist_iterDBCI_iterate`, `iterDBCI_iterate_eq`,
  `iterDBCI_iterate_boltzmann`.
- Subsection 7.1, Proposition 18, and Appendix A:
  `iterDBCI_fixed_point_iff`, `iterDBCI_fixed_point_iff_exists`.
- Remark 19: `iterDBCI_eq_of_eqOn_support`,
  `iterDBCI_eq_self_of_support_subset_levelSet`,
  `exists_isProbDist_restrict_levelSet_fixed_point`,
  `exists_iterDBCI_fixed_point_nonconst_pbwd`.
- Subsection 7.2, Eq. (12), Proposition 20, and Appendix A:
  `minSupportEnergy`, `minSupportEnergy_def`, `minSupportEnergy_isLeast`, `minEnergySupport`,
  `minEnergySupport_def`, `mem_minEnergySupport`, `iterLimitDist`, `iterLimitDist_def`,
  `iterLimitDist_apply`, `isProbDist_iterLimitDist`, `tendsto_iterDBCI_iterate_apply`,
  `tendsto_iterDBCI_iterate`, `iterDBCI_iterLimitDist`, `support_iterLimitDist`,
  `iterLimitDist_support`, `exists_boltzmann_param_of_pos`, `tendsto_iterDBCI_iterate_of_pos`,
  `iterLimitDist_add_const`.
- Remark 21: `iterLimitDist_support`, `iterLimitDist_ratio_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_27120

open ProbabilityTheory
open scoped BigOperators

section IteratedOperator

variable {X : Type*}

/-- Iterated DBCI operator $T[p](x) = \frac{p(x)\,p_{\mathrm{bwd}}(x)}{\sum_y
p(y)\,p_{\mathrm{bwd}}(y)}$ holding the backward boundary weight $p_{\mathrm{bwd}}$ fixed. -/
@[expose]
def iterDBCI [Fintype X] (pbwd p : X → ℝ) : X → ℝ :=
  dbciOperator p pbwd

/-- Definitional unfolding of `iterDBCI`. -/
lemma iterDBCI_def [Fintype X] (pbwd p : X → ℝ) :
    iterDBCI pbwd p = dbciOperator p pbwd :=
  rfl

/-- Pointwise evaluation of `iterDBCI`. -/
@[simp, grind =]
lemma iterDBCI_apply [Fintype X] (pbwd p : X → ℝ) (x : X) :
    iterDBCI pbwd p x = p x * pbwd x / ∑ y : X, p y * pbwd y := by
  rw [iterDBCI_def, dbciOperator_apply]

private lemma sum_mul_pos_of_isProbDist_of_pos [Fintype X] {p w : X → ℝ}
    (hp : IsProbDist p) (hw : ∀ x, 0 < w x) :
    0 < ∑ y : X, p y * w y := by
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos
  exact (sum_mul_pos_iff_nonempty_inter_support hp.nonneg fun x ↦ (hw x).le).mpr
    ⟨x₀, hx₀.ne', (hw x₀).ne'⟩

/-- For a probability distribution `p` and strictly positive backward weight `pbwd`,
`iterDBCI pbwd p` is a probability distribution. -/
theorem isProbDist_iterDBCI [Fintype X] {pbwd p : X → ℝ}
    (hp : IsProbDist p) (hbwd : ∀ x, 0 < pbwd x) :
    IsProbDist (iterDBCI pbwd p) := by
  rw [iterDBCI_def]
  exact isProbDist_dbciOperator hp.nonneg (fun x ↦ (hbwd x).le)
    (sum_mul_pos_of_isProbDist_of_pos hp hbwd)

/-- Iterating `iterDBCI pbwd` any number of steps $k \in \mathbb{N}$ preserves
`ProbabilityTheory.IsProbDist` when `pbwd` is strictly positive. -/
theorem isProbDist_iterDBCI_iterate [Fintype X] {pbwd pfwd : X → ℝ}
    (hfwd : IsProbDist pfwd) (hbwd : ∀ x, 0 < pbwd x) (k : ℕ) :
    IsProbDist ((iterDBCI pbwd)^[k] pfwd) := by
  induction k with
  | zero => exact hfwd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isProbDist_iterDBCI ih hbwd

/-- Closed form for the $k$-fold iterate of `iterDBCI pbwd` on a probability distribution
`pfwd`: $T^k[p_{\mathrm{fwd}}](x) = p_{\mathrm{fwd}}(x)\,p_{\mathrm{bwd}}(x)^k /
\sum_y p_{\mathrm{fwd}}(y)\,p_{\mathrm{bwd}}(y)^k$. -/
theorem iterDBCI_iterate_eq [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : IsProbDist pfwd) (hbwd : ∀ x, 0 < pbwd x) (k : ℕ) (x : X) :
    (iterDBCI pbwd)^[k] pfwd x =
      pfwd x * pbwd x ^ k / ∑ y : X, pfwd y * pbwd y ^ k := by
  induction k generalizing x with
  | zero =>
    simp [hfwd.sum_eq_one]
  | succ k ih =>
    have hZk : ∑ y : X, pfwd y * pbwd y ^ k ≠ 0 :=
      (sum_mul_pos_of_isProbDist_of_pos hfwd fun y ↦ pow_pos (hbwd y) k).ne'
    rw [Function.iterate_succ_apply', iterDBCI_apply]
    simp_rw [ih]
    have hnum : pfwd x * pbwd x ^ k / (∑ y : X, pfwd y * pbwd y ^ k) * pbwd x =
        pfwd x * pbwd x ^ (k + 1) / ∑ y : X, pfwd y * pbwd y ^ k := by
      rw [pow_succ]
      ring
    have hden : (∑ y : X, pfwd y * pbwd y ^ k / (∑ z : X, pfwd z * pbwd z ^ k) * pbwd y) =
        (∑ y : X, pfwd y * pbwd y ^ (k + 1)) / ∑ z : X, pfwd z * pbwd z ^ k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pow_succ]
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hZk]

/-- Under an exponential-family backward weight $p_{\mathrm{bwd}}(x) = c\,e^{-\beta E(x)}$ with
$c > 0$, $k$-fold iteration of `iterDBCI pbwd` is annealing at inverse temperature $k\beta$:
$T^k[p_{\mathrm{fwd}}](x) = p_{\mathrm{fwd}}(x)\,e^{-(k\beta)E(x)} /
\sum_y p_{\mathrm{fwd}}(y)\,e^{-(k\beta)E(y)}$. -/
theorem iterDBCI_iterate_boltzmann [Fintype X] {pfwd pbwd E : X → ℝ} {β c : ℝ}
    (hfwd : IsProbDist pfwd) (hc : 0 < c) (hbwd : ∀ x, pbwd x = c * Real.exp (-β * E x))
    (k : ℕ) (x : X) :
    (iterDBCI pbwd)^[k] pfwd x =
      pfwd x * Real.exp (-(k * β) * E x) / ∑ y : X, pfwd y * Real.exp (-(k * β) * E y) := by
  have hbwd_pos : ∀ y, 0 < pbwd y := fun y ↦ by
    rw [hbwd y]
    exact mul_pos hc (Real.exp_pos _)
  have hpow : ∀ y, pbwd y ^ k = c ^ k * Real.exp (-(k * β) * E y) := fun y ↦ by
    rw [hbwd y, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [iterDBCI_iterate_eq hfwd hbwd_pos k x]
  simp_rw [hpow, ← mul_assoc, mul_comm (pfwd _) (c ^ k), mul_assoc (c ^ k), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero k hc.ne')

end IteratedOperator

section FixedPointCharacterization

variable {X : Type*}

/-- Existential constant form of the fixed-point characterization: for strictly positive `pbwd` and
a probability distribution `p`, `iterDBCI pbwd p = p` if and only if there exists $c \in \mathbb{R}$
such that `pbwd x = c` whenever `p x ≠ 0`. -/
theorem iterDBCI_fixed_point_iff_exists [Fintype X] {pbwd p : X → ℝ}
    (hbwd : ∀ x, 0 < pbwd x) (hp : IsProbDist p) :
    iterDBCI pbwd p = p ↔ ∃ c : ℝ, ∀ x, p x ≠ 0 → pbwd x = c := by
  have hZ : 0 < ∑ y : X, p y * pbwd y := sum_mul_pos_of_isProbDist_of_pos hp hbwd
  refine ⟨fun h ↦ ⟨∑ y : X, p y * pbwd y, fun x hx ↦ ?_⟩, ?_⟩
  · have hfx := congr_fun h x
    rw [iterDBCI_apply, div_eq_iff hZ.ne'] at hfx
    exact mul_left_cancel₀ hx hfx
  · rintro ⟨c, hc⟩
    obtain ⟨x₀, hx₀⟩ := hp.exists_pos
    have hc_pos : 0 < c := by
      rw [← hc x₀ hx₀.ne']
      exact hbwd x₀
    have hZ_eq : ∑ y : X, p y * pbwd y = c := by
      calc
        ∑ y : X, p y * pbwd y = ∑ y : X, p y * c := Finset.sum_congr rfl fun y _ ↦ by
          by_cases hy : p y = 0
          · simp [hy]
          · simp [hc y hy]
        _ = (∑ y : X, p y) * c := (Finset.sum_mul ..).symm
        _ = c := by rw [hp.sum_eq_one, one_mul]
    ext x
    rw [iterDBCI_apply, hZ_eq]
    by_cases hx : p x = 0
    · simp [hx]
    · rw [hc x hx, mul_div_cancel_right₀ _ hc_pos.ne']

/-- **Fixed-point characterization**: for strictly positive backward weight `pbwd` and a
probability distribution `p` on a finite space $X$, `iterDBCI pbwd p = p` if and only if `pbwd` is
constant on `Function.support p`. -/
theorem iterDBCI_fixed_point_iff [Fintype X] {pbwd p : X → ℝ}
    (hbwd : ∀ x, 0 < pbwd x) (hp : IsProbDist p) :
    iterDBCI pbwd p = p ↔
      ∀ x ∈ Function.support p, ∀ y ∈ Function.support p, pbwd x = pbwd y := by
  rw [iterDBCI_fixed_point_iff_exists hbwd hp]
  refine ⟨fun ⟨c, hc⟩ x hx y hy ↦ (hc x hx).trans (hc y hy).symm, fun hconst ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos
  exact ⟨pbwd x₀, fun x hx ↦ hconst x hx x₀ hx₀.ne'⟩

/-- `iterDBCI pbwd p` depends on `pbwd` only through its values on `Function.support p`. -/
theorem iterDBCI_eq_of_eqOn_support [Fintype X] {pbwd₁ pbwd₂ p : X → ℝ}
    (heq : Set.EqOn pbwd₁ pbwd₂ (Function.support p)) :
    iterDBCI pbwd₁ p = iterDBCI pbwd₂ p := by
  have hmul : ∀ x, p x * pbwd₁ x = p x * pbwd₂ x := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx]
    · rw [heq (Function.mem_support.mpr hx)]
  ext x
  simp only [iterDBCI_apply, hmul]

/-- If a probability distribution `p` is supported inside a level set $\{x \mid p_{\mathrm{bwd}}(x)
= c\}$ of a strictly positive backward weight `pbwd`, then `p` is a fixed point of `iterDBCI pbwd`,
regardless of how `pbwd` behaves outside that level set. -/
theorem iterDBCI_eq_self_of_support_subset_levelSet [Fintype X] {pbwd p : X → ℝ}
    (hbwd : ∀ x, 0 < pbwd x) (hp : IsProbDist p) {c : ℝ}
    (hsupp : Function.support p ⊆ {x : X | pbwd x = c}) :
    iterDBCI pbwd p = p :=
  (iterDBCI_fixed_point_iff_exists hbwd hp).mpr
    ⟨c, fun _ hx ↦ hsupp (Function.mem_support.mpr hx)⟩

/-- Restricting any nonnegative weight `q` to a level set $\{x \mid p_{\mathrm{bwd}}(x) = c\}$
that intersects `Function.support q` and normalizing yields a probability distribution supported on
`Function.support q ∩ {x | pbwd x = c}` that is fixed by `iterDBCI pbwd`, even when `pbwd` is
globally non-constant. -/
theorem exists_isProbDist_restrict_levelSet_fixed_point [Fintype X] {pbwd q : X → ℝ}
    (hbwd : ∀ x, 0 < pbwd x) (hq : ∀ x, 0 ≤ q x) {c : ℝ}
    (hne : ∃ x ∈ Function.support q, pbwd x = c) :
    ∃ p : X → ℝ, IsProbDist p ∧ Function.support p = Function.support q ∩ {x : X | pbwd x = c} ∧
      iterDBCI pbwd p = p := by
  let S : Set X := Function.support q ∩ {x : X | pbwd x = c}
  let p : X → ℝ := normalizeWeight (S.indicator q)
  have hS_nonneg : ∀ x, 0 ≤ S.indicator q x :=
    Set.indicator_nonneg fun x _ ↦ hq x
  obtain ⟨x₀, hx₀q, hx₀c⟩ := hne
  have hx₀S : x₀ ∈ S := ⟨hx₀q, hx₀c⟩
  have hx₀_pos : 0 < S.indicator q x₀ := by
    rw [Set.indicator_of_mem hx₀S]
    exact lt_of_le_of_ne (hq x₀) (Ne.symm (Function.mem_support.mp hx₀q))
  have hsum_pos : 0 < ∑ y : X, S.indicator q y :=
    Finset.sum_pos' (fun y _ ↦ hS_nonneg y) ⟨x₀, Finset.mem_univ x₀, hx₀_pos⟩
  have hp : IsProbDist p := isProbDist_normalizeWeight hS_nonneg hsum_pos
  have hsupp : Function.support p = S := by
    ext x
    dsimp only [p]
    rw [Function.mem_support, normalizeWeight_apply, div_ne_zero_iff, and_iff_left hsum_pos.ne']
    by_cases hxS : x ∈ S
    · simp [hxS, Function.mem_support.mp hxS.1]
    · simp [hxS]
  have hfix : iterDBCI pbwd p = p :=
    iterDBCI_eq_self_of_support_subset_levelSet hbwd hp fun x hx ↦ by
      rw [hsupp] at hx
      exact hx.2
  exact ⟨p, hp, hsupp, hfix⟩

end FixedPointCharacterization

section EqualEnergyFixedPoint

variable {X : Type*}

/-- Minimum backward energy attained on the support of `pfwd`:
$E_{\min}^{p_{\mathrm{fwd}}} = \inf \{E(x) : x \in \mathrm{supp}(p_{\mathrm{fwd}})\}$. -/
@[expose]
def minSupportEnergy (pfwd E : X → ℝ) : ℝ :=
  sInf (E '' Function.support pfwd)

/-- Definitional unfolding of `minSupportEnergy`. -/
lemma minSupportEnergy_def (pfwd E : X → ℝ) :
    minSupportEnergy pfwd E = sInf (E '' Function.support pfwd) :=
  rfl

/-- For a probability distribution `pfwd` on a finite space $X$, `minSupportEnergy pfwd E` is the
least element of `E '' Function.support pfwd`. -/
theorem minSupportEnergy_isLeast [Fintype X] {pfwd : X → ℝ} (hfwd : IsProbDist pfwd)
    (E : X → ℝ) :
    IsLeast (E '' Function.support pfwd) (minSupportEnergy pfwd E) := by
  obtain ⟨x₀, hx₀⟩ := hfwd.exists_pos
  have hne : (E '' Function.support pfwd).Nonempty :=
    ⟨E x₀, x₀, Function.mem_support.mpr hx₀.ne', rfl⟩
  exact hne.isLeast_csInf (Set.toFinite _)

/-- Every outcome in the support of `pfwd` has energy at least `minSupportEnergy pfwd E`. -/
lemma minSupportEnergy_le [Fintype X] {pfwd : X → ℝ} (hfwd : IsProbDist pfwd)
    (E : X → ℝ) {x : X} (hx : pfwd x ≠ 0) :
    minSupportEnergy pfwd E ≤ E x :=
  (minSupportEnergy_isLeast hfwd E).2 ⟨x, Function.mem_support.mpr hx, rfl⟩

/-- Minimum-energy subset of the forward support:
$M_{\min}^{p_{\mathrm{fwd}}} = \{x \in \mathrm{supp}(p_{\mathrm{fwd}}) :
E(x) = E_{\min}^{p_{\mathrm{fwd}}}\}$. -/
@[expose]
def minEnergySupport (pfwd E : X → ℝ) : Set X :=
  {x | x ∈ Function.support pfwd ∧ E x = minSupportEnergy pfwd E}

/-- Definitional unfolding of `minEnergySupport`. -/
lemma minEnergySupport_def (pfwd E : X → ℝ) :
    minEnergySupport pfwd E = {x | x ∈ Function.support pfwd ∧ E x = minSupportEnergy pfwd E} :=
  rfl

/-- Membership characterization for `minEnergySupport`. -/
@[simp, grind =]
lemma mem_minEnergySupport (pfwd E : X → ℝ) (x : X) :
    x ∈ minEnergySupport pfwd E ↔ pfwd x ≠ 0 ∧ E x = minSupportEnergy pfwd E := by
  simp [minEnergySupport_def]

/-- For a probability distribution `pfwd` on a finite space $X$, `minEnergySupport pfwd E` is
nonempty. -/
lemma minEnergySupport_nonempty [Fintype X] {pfwd : X → ℝ} (hfwd : IsProbDist pfwd)
    (E : X → ℝ) :
    (minEnergySupport pfwd E).Nonempty := by
  obtain ⟨x, hx, hEx⟩ := (minSupportEnergy_isLeast hfwd E).1
  exact ⟨x, Function.mem_support.mp hx, hEx⟩

/-- Limiting distribution $p_\infty$ obtained by iterating `iterDBCI` under a Boltzmann backward
weight with energy $E$: equal to $p_{\mathrm{fwd}}(x) / \sum_{y \in M_{\min}^{p_{\mathrm{fwd}}}}
p_{\mathrm{fwd}}(y)$ on `minEnergySupport pfwd E` and $0$ elsewhere. -/
@[expose]
def iterLimitDist [Fintype X] (pfwd E : X → ℝ) (x : X) : ℝ :=
  normalizeWeight ((minEnergySupport pfwd E).indicator pfwd) x

/-- Definitional unfolding of `iterLimitDist`. -/
lemma iterLimitDist_def [Fintype X] (pfwd E : X → ℝ) :
    iterLimitDist pfwd E = normalizeWeight ((minEnergySupport pfwd E).indicator pfwd) :=
  rfl

/-- Pointwise evaluation of `iterLimitDist`. -/
@[simp, grind =]
lemma iterLimitDist_apply [Fintype X] (pfwd E : X → ℝ) (x : X) :
    iterLimitDist pfwd E x =
      (minEnergySupport pfwd E).indicator pfwd x /
        ∑ y : X, (minEnergySupport pfwd E).indicator pfwd y := by
  rw [iterLimitDist_def, normalizeWeight_apply]

/-- Piecewise `if`-form of `iterLimitDist` for any decidable predicate matching
`minEnergySupport pfwd E`. -/
lemma iterLimitDist_eq_ite [Fintype X] (pfwd E : X → ℝ)
    [DecidablePred fun y : X ↦ pfwd y ≠ 0 ∧ E y = minSupportEnergy pfwd E] (x : X) :
    iterLimitDist pfwd E x =
      if pfwd x ≠ 0 ∧ E x = minSupportEnergy pfwd E then
        pfwd x / ∑ y with pfwd y ≠ 0 ∧ E y = minSupportEnergy pfwd E, pfwd y
      else 0 := by
  have hsum : (∑ y : X, (minEnergySupport pfwd E).indicator pfwd y) =
      ∑ y with pfwd y ≠ 0 ∧ E y = minSupportEnergy pfwd E, pfwd y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : pfwd y ≠ 0 ∧ E y = minSupportEnergy pfwd E
    · have hyM : y ∈ minEnergySupport pfwd E := (mem_minEnergySupport pfwd E y).mpr hy
      simp [hy, hyM]
    · have hyM : y ∉ minEnergySupport pfwd E := by simpa [mem_minEnergySupport] using hy
      simp [hy, hyM]
  rw [iterLimitDist_apply, hsum]
  by_cases hx : pfwd x ≠ 0 ∧ E x = minSupportEnergy pfwd E
  · have hxM : x ∈ minEnergySupport pfwd E := (mem_minEnergySupport pfwd E x).mpr hx
    simp [hx, hxM]
  · have hxM : x ∉ minEnergySupport pfwd E := by simpa [mem_minEnergySupport] using hx
    simp [hx, hxM]

private lemma sum_indicator_minEnergySupport_pos [Fintype X] {pfwd : X → ℝ}
    (hfwd : IsProbDist pfwd) (E : X → ℝ) :
    0 < ∑ y : X, (minEnergySupport pfwd E).indicator pfwd y := by
  obtain ⟨x₀, hx₀M⟩ := minEnergySupport_nonempty hfwd E
  have hx₀_ne : pfwd x₀ ≠ 0 := ((mem_minEnergySupport pfwd E x₀).mp hx₀M).1
  have hx₀_pos : 0 < (minEnergySupport pfwd E).indicator pfwd x₀ := by
    rw [Set.indicator_of_mem hx₀M]
    exact lt_of_le_of_ne (hfwd.nonneg x₀) (Ne.symm hx₀_ne)
  exact Finset.sum_pos'
    (fun y _ ↦ Set.indicator_nonneg (fun z _ ↦ hfwd.nonneg z) y)
    ⟨x₀, Finset.mem_univ x₀, hx₀_pos⟩

/-- For a probability distribution `pfwd` on a finite space $X$ and energy $E$,
`iterLimitDist pfwd E` is a probability distribution. -/
theorem isProbDist_iterLimitDist [Fintype X] {pfwd : X → ℝ} (hfwd : IsProbDist pfwd)
    (E : X → ℝ) :
    IsProbDist (iterLimitDist pfwd E) :=
  isProbDist_normalizeWeight (Set.indicator_nonneg fun x _ ↦ hfwd.nonneg x)
    (sum_indicator_minEnergySupport_pos hfwd E)

/-- Exact support of `iterLimitDist pfwd E` for a probability distribution `pfwd`: it coincides with
`minEnergySupport pfwd E`. -/
theorem support_iterLimitDist [Fintype X] {pfwd : X → ℝ} (hfwd : IsProbDist pfwd) (E : X → ℝ) :
    Function.support (iterLimitDist pfwd E) = minEnergySupport pfwd E := by
  have hsum_ne : (∑ y : X, (minEnergySupport pfwd E).indicator pfwd y) ≠ 0 :=
    (sum_indicator_minEnergySupport_pos hfwd E).ne'
  ext x
  rw [Function.mem_support, iterLimitDist_apply, div_ne_zero_iff, and_iff_left hsum_ne]
  by_cases hx : x ∈ minEnergySupport pfwd E
  · simp [hx, ((mem_minEnergySupport pfwd E x).mp hx).1]
  · simp [hx]

/-- Any outcome carrying nonzero probability under `iterLimitDist pfwd E` lies in
`minEnergySupport pfwd E`, and in particular has energy equal to `minSupportEnergy pfwd E`. -/
theorem iterLimitDist_support [Fintype X] (pfwd E : X → ℝ) {x : X}
    (hx : iterLimitDist pfwd E x ≠ 0) :
    E x = minSupportEnergy pfwd E := by
  rw [iterLimitDist_apply, div_ne_zero_iff] at hx
  by_cases hxM : x ∈ minEnergySupport pfwd E
  · exact ((mem_minEnergySupport pfwd E x).mp hxM).2
  · exfalso
    exact hx.1 (Set.indicator_of_notMem hxM pfwd)

/-- Pointwise convergence of the iterated DBCI operator under a Boltzmann backward weight
$p_{\mathrm{bwd}}(x) = c\,e^{-\beta E(x)}$ with $\beta > 0$ and $c > 0$ to
`iterLimitDist pfwd E`. -/
theorem tendsto_iterDBCI_iterate_apply [Fintype X] {pfwd pbwd E : X → ℝ} {β c : ℝ}
    (hfwd : IsProbDist pfwd) (hβ : 0 < β) (hc : 0 < c)
    (hbwd : ∀ x, pbwd x = c * Real.exp (-β * E x)) (x : X) :
    Filter.Tendsto (fun k : ℕ ↦ (iterDBCI pbwd)^[k] pfwd x)
      Filter.atTop (nhds (iterLimitDist pfwd E x)) := by
  let Emin : ℝ := minSupportEnergy pfwd E
  let r : X → ℝ := fun y ↦ Real.exp (-β * (E y - Emin))
  have hrewrite : ∀ (k : ℕ) (z : X),
      (iterDBCI pbwd)^[k] pfwd z =
        pfwd z * r z ^ k / ∑ y : X, pfwd y * r y ^ k := fun k z ↦ by
    rw [iterDBCI_iterate_boltzmann hfwd hc hbwd k z]
    have hscale : ∀ y : X,
        pfwd y * Real.exp (-(k * β) * E y) * Real.exp (k * β * Emin) =
          pfwd y * r y ^ k := fun y ↦ by
      rw [mul_assoc, ← Real.exp_add, show -(k * β) * E y + k * β * Emin =
          (k : ℝ) * (-β * (E y - Emin)) by ring, Real.exp_nat_mul]
    have hpos_scale : Real.exp (k * β * Emin) ≠ 0 := (Real.exp_pos _).ne'
    calc
      pfwd z * Real.exp (-(k * β) * E z) / ∑ y : X, pfwd y * Real.exp (-(k * β) * E y)
          = (pfwd z * Real.exp (-(k * β) * E z) * Real.exp (k * β * Emin)) /
              ((∑ y : X, pfwd y * Real.exp (-(k * β) * E y)) * Real.exp (k * β * Emin)) :=
            (mul_div_mul_right _ _ hpos_scale).symm
      _ = pfwd z * r z ^ k / ∑ y : X, pfwd y * r y ^ k := by
            rw [Finset.sum_mul]
            simp_rw [hscale]
  have hterm : ∀ y : X,
      Filter.Tendsto (fun k : ℕ ↦ pfwd y * r y ^ k) Filter.atTop
        (nhds ((minEnergySupport pfwd E).indicator pfwd y)) := fun y ↦ by
    by_cases hy0 : pfwd y = 0
    · simp [hy0]
    · have hle : Emin ≤ E y := minSupportEnergy_le hfwd E hy0
      rcases eq_or_lt_of_le hle with hEq | hLt
      · have hyM : y ∈ minEnergySupport pfwd E :=
          (mem_minEnergySupport pfwd E y).mpr ⟨hy0, hEq.symm⟩
        have hry : r y = 1 := by simp [r, hEq]
        simp [hyM, hry]
      · have hyM : y ∉ minEnergySupport pfwd E := fun h ↦
          hLt.ne' ((mem_minEnergySupport pfwd E y).mp h).2
        have hr_lt : r y < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
          (neg_lt_zero.mpr hβ) (sub_pos.mpr hLt))
        have hr_pow : Filter.Tendsto (fun k : ℕ ↦ r y ^ k) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr_lt
        have hmul : Filter.Tendsto (fun k : ℕ ↦ pfwd y * r y ^ k) Filter.atTop
            (nhds (pfwd y * 0)) :=
          tendsto_const_nhds.mul hr_pow
        simpa [hyM] using hmul
  have hden : Filter.Tendsto (fun k : ℕ ↦ ∑ y : X, pfwd y * r y ^ k) Filter.atTop
      (nhds (∑ y : X, (minEnergySupport pfwd E).indicator pfwd y)) :=
    tendsto_finsetSum Finset.univ fun y _ ↦ hterm y
  have hden_ne : (∑ y : X, (minEnergySupport pfwd E).indicator pfwd y) ≠ 0 :=
    (sum_indicator_minEnergySupport_pos hfwd E).ne'
  simp_rw [hrewrite]
  rw [iterLimitDist_apply]
  exact (hterm x).div hden hden_ne

/-- Convergence in the product topology on $X \to \mathbb{R}$ of $(T^k[p_{\mathrm{fwd}}])_{k \ge 0}$
to `iterLimitDist pfwd E` under a Boltzmann backward weight with $\beta > 0$ and $c > 0$. -/
theorem tendsto_iterDBCI_iterate [Fintype X] {pfwd pbwd E : X → ℝ} {β c : ℝ}
    (hfwd : IsProbDist pfwd) (hβ : 0 < β) (hc : 0 < c)
    (hbwd : ∀ x, pbwd x = c * Real.exp (-β * E x)) :
    Filter.Tendsto (fun k : ℕ ↦ (iterDBCI pbwd)^[k] pfwd)
      Filter.atTop (nhds (iterLimitDist pfwd E)) :=
  tendsto_pi_nhds.mpr (tendsto_iterDBCI_iterate_apply hfwd hβ hc hbwd)

/-- The limiting equal-energy distribution `iterLimitDist pfwd E` is a fixed point of
`iterDBCI pbwd`. -/
theorem iterDBCI_iterLimitDist [Fintype X] {pfwd pbwd E : X → ℝ} {β c : ℝ}
    (hfwd : IsProbDist pfwd) (hc : 0 < c)
    (hbwd : ∀ x, pbwd x = c * Real.exp (-β * E x)) :
    iterDBCI pbwd (iterLimitDist pfwd E) = iterLimitDist pfwd E := by
  have hbwd_pos : ∀ x, 0 < pbwd x := fun x ↦ by
    rw [hbwd x]
    exact mul_pos hc (Real.exp_pos _)
  refine iterDBCI_eq_self_of_support_subset_levelSet hbwd_pos (isProbDist_iterLimitDist hfwd E)
    (c := c * Real.exp (-β * minSupportEnergy pfwd E)) fun x hx ↦ ?_
  rw [support_iterLimitDist hfwd E, mem_minEnergySupport] at hx
  exact (hbwd x).trans (congrArg (fun t ↦ c * Real.exp (-β * t)) hx.2)

/-- Division of labour within the minimum-energy manifold: on `minEnergySupport pfwd E`,
`iterLimitDist pfwd E` preserves the exact forward probability ratios. -/
theorem iterLimitDist_ratio_eq [Fintype X] {pfwd : X → ℝ} (hfwd : IsProbDist pfwd)
    (E : X → ℝ) {x y : X} (hx : x ∈ minEnergySupport pfwd E) (hy : y ∈ minEnergySupport pfwd E) :
    iterLimitDist pfwd E x / iterLimitDist pfwd E y = pfwd x / pfwd y := by
  have hZ : (∑ z : X, (minEnergySupport pfwd E).indicator pfwd z) ≠ 0 :=
    (sum_indicator_minEnergySupport_pos hfwd E).ne'
  rw [iterLimitDist_apply, iterLimitDist_apply, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
    div_div_div_cancel_right₀ hZ]

/-- Shifting the backward energy $E$ by a constant $a \in \mathbb{R}$ leaves `iterLimitDist`
unchanged. -/
theorem iterLimitDist_add_const [Fintype X] {pfwd : X → ℝ} (hfwd : IsProbDist pfwd)
    (E : X → ℝ) (a : ℝ) :
    iterLimitDist pfwd (fun x ↦ E x + a) = iterLimitDist pfwd E := by
  have hmin : minSupportEnergy pfwd (fun x ↦ E x + a) = minSupportEnergy pfwd E + a := by
    have h1 := minSupportEnergy_isLeast hfwd (fun x ↦ E x + a)
    have h2 := minSupportEnergy_isLeast hfwd E
    obtain ⟨x₁, hx₁, hEx₁⟩ := h1.1
    obtain ⟨x₂, hx₂, hEx₂⟩ := h2.1
    have hle1 : minSupportEnergy pfwd E + a ≤ minSupportEnergy pfwd (fun x ↦ E x + a) := by
      have hmem := h2.2 ⟨x₁, hx₁, rfl⟩
      linarith
    have hle2 : minSupportEnergy pfwd (fun x ↦ E x + a) ≤ minSupportEnergy pfwd E + a := by
      have hmem := h1.2 ⟨x₂, hx₂, rfl⟩
      linarith
    exact le_antisymm hle2 hle1
  have hsupp : minEnergySupport pfwd (fun x ↦ E x + a) = minEnergySupport pfwd E := by
    ext x
    simp only [mem_minEnergySupport, hmin, add_right_cancel_iff]
  ext x
  simp only [iterLimitDist_apply, hsupp]

/-- Any strictly positive backward weight `pbwd` admits the Boltzmann exponential-family
parameterization $p_{\mathrm{bwd}}(x) = c\,e^{-\beta E(x)}$ with $c = 1$, $\beta = 1$, and
backward energy $E(x) = -\log p_{\mathrm{bwd}}(x)$. -/
theorem exists_boltzmann_param_of_pos {pbwd : X → ℝ} (hbwd : ∀ x, 0 < pbwd x) :
    ∃ (E : X → ℝ) (β c : ℝ), 0 < β ∧ 0 < c ∧
      (∀ x, E x = -Real.log (pbwd x)) ∧ (∀ x, pbwd x = c * Real.exp (-β * E x)) :=
  ⟨fun x ↦ -Real.log (pbwd x), 1, 1, zero_lt_one, zero_lt_one, fun _ ↦ rfl, fun x ↦ by
    simp [Real.exp_log (hbwd x)]⟩

/-- For any strictly positive backward weight `pbwd` and probability distribution `pfwd`,
the iterated sequence $(T^k[p_{\mathrm{fwd}}])_{k \ge 0}$ converges to
`iterLimitDist pfwd (fun x ↦ -Real.log (pbwd x))`, which is a fixed point of `iterDBCI pbwd`. -/
theorem tendsto_iterDBCI_iterate_of_pos [Fintype X] {pfwd pbwd : X → ℝ}
    (hfwd : IsProbDist pfwd) (hbwd : ∀ x, 0 < pbwd x) :
    Filter.Tendsto (fun k : ℕ ↦ (iterDBCI pbwd)^[k] pfwd)
        Filter.atTop (nhds (iterLimitDist pfwd (fun x ↦ -Real.log (pbwd x)))) ∧
      iterDBCI pbwd (iterLimitDist pfwd (fun x ↦ -Real.log (pbwd x))) =
        iterLimitDist pfwd (fun x ↦ -Real.log (pbwd x)) := by
  obtain ⟨E, β, c, hβ, hc, hE, hrep⟩ := exists_boltzmann_param_of_pos hbwd
  have hEfun : E = fun x ↦ -Real.log (pbwd x) := funext hE
  subst hEfun
  exact ⟨tendsto_iterDBCI_iterate hfwd hβ hc hrep, iterDBCI_iterLimitDist hfwd hc hrep⟩

end EqualEnergyFixedPoint

section Witnesses

/-- Non-vacuity witness for level-set fixed points on $\mathrm{Fin}\,3$: there exist a strictly
positive backward weight `pbwd` that is not globally constant and a non-Dirac probability
distribution `p` supported on two outcomes such that `iterDBCI pbwd p = p`. -/
theorem exists_iterDBCI_fixed_point_nonconst_pbwd :
    ∃ (pbwd p : Fin 3 → ℝ),
      (∀ x, 0 < pbwd x) ∧ (∃ x y, pbwd x ≠ pbwd y) ∧
        IsProbDist p ∧ p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ iterDBCI pbwd p = p := by
  let pbwd : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 4]
  let p : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]
  have hbwd_pos : ∀ x, 0 < pbwd x := fun x ↦ by fin_cases x <;> norm_num [pbwd]
  have hp : IsProbDist p := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ by fin_cases x <;> norm_num [p], by norm_num [p]⟩
  have hfix : iterDBCI pbwd p = p :=
    iterDBCI_eq_self_of_support_subset_levelSet hbwd_pos hp (c := 1 / 2) fun x hx ↦ by
      fin_cases x
      · norm_num [pbwd]
      · norm_num [pbwd]
      · exfalso
        exact Function.mem_support.mp hx (by norm_num [p])
  refine ⟨pbwd, p, hbwd_pos, ⟨0, 2, by norm_num [pbwd]⟩, hp, by norm_num [p], by norm_num [p],
    hfix⟩

/-- Non-vacuity witness on $\mathrm{Fin}\,3$ for the equal-energy fixed point: `minEnergySupport`
has two elements ($0$ and $1$), `pfwd` splits mass unequally across them ($1/2$ vs. $1/4$), and
`iterLimitDist pfwd E` converges from `pfwd`, is fixed by `iterDBCI pbwd`, differs from `pfwd`,
is non-uniform, and is non-Dirac. -/
theorem exists_iterLimitDist_fin_three_nonuniform_nonDirac :
    ∃ (pfwd pbwd E : Fin 3 → ℝ),
      IsProbDist pfwd ∧ (∀ x, 0 < pbwd x) ∧ (∀ x, pbwd x = Real.exp (-E x)) ∧
        minEnergySupport pfwd E = {0, 1} ∧
        iterLimitDist pfwd E = ![2 / 3, 1 / 3, 0] ∧
        iterLimitDist pfwd E 0 ≠ iterLimitDist pfwd E 1 ∧
        iterLimitDist pfwd E ≠ uniformWeight (Fin 3) ∧
        (∀ x₀ : Fin 3, iterLimitDist pfwd E ≠ Pi.single x₀ 1) ∧
        iterLimitDist pfwd E ≠ pfwd ∧
        Filter.Tendsto (fun k : ℕ ↦ (iterDBCI pbwd)^[k] pfwd)
          Filter.atTop (nhds (iterLimitDist pfwd E)) ∧
        iterDBCI pbwd (iterLimitDist pfwd E) = iterLimitDist pfwd E := by
  let pfwd : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let E : Fin 3 → ℝ := ![0, 0, 1]
  let pbwd : Fin 3 → ℝ := fun x ↦ Real.exp (-E x)
  have hfwd_pos : ∀ x, 0 < pfwd x := fun x ↦ by fin_cases x <;> norm_num [pfwd]
  have hfwd : IsProbDist pfwd := by
    rw [isProbDist_iff, Fin.sum_univ_three]
    exact ⟨fun x ↦ (hfwd_pos x).le, by norm_num [pfwd]⟩
  have hbwd_pos : ∀ x, 0 < pbwd x := fun x ↦ Real.exp_pos _
  have hbwd_rep : ∀ x, pbwd x = 1 * Real.exp (-(1 : ℝ) * E x) := fun x ↦ by simp [pbwd]
  have hmin : minSupportEnergy pfwd E = 0 := by
    have hle : minSupportEnergy pfwd E ≤ 0 :=
      minSupportEnergy_le hfwd E (x := 0) (by norm_num [pfwd])
    have hge : 0 ≤ minSupportEnergy pfwd E := by
      obtain ⟨x, _, hEx⟩ := (minSupportEnergy_isLeast hfwd E).1
      rw [← hEx]
      fin_cases x <;> norm_num [E]
    exact le_antisymm hle hge
  have hsupp : minEnergySupport pfwd E = {0, 1} := by
    ext x
    simp only [mem_minEnergySupport, hmin, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> norm_num [pfwd, E]
  have hlim : iterLimitDist pfwd E = ![2 / 3, 1 / 3, 0] := by
    have hsum : (∑ y : Fin 3, (minEnergySupport pfwd E).indicator pfwd y) = 3 / 4 := by
      rw [Fin.sum_univ_three, hsupp]
      simp [pfwd]
      norm_num
    ext x
    rw [iterLimitDist_apply, hsum, hsupp]
    fin_cases x <;> simp [pfwd] <;> norm_num
  have hne_01 : iterLimitDist pfwd E 0 ≠ iterLimitDist pfwd E 1 := by
    rw [hlim]
    norm_num
  have hne_unif : iterLimitDist pfwd E ≠ uniformWeight (Fin 3) := fun h ↦ by
    have h0 := congr_fun h 0
    rw [hlim, uniformWeight_apply, Fintype.card_fin] at h0
    norm_num at h0
  have hne_dirac : ∀ x₀ : Fin 3, iterLimitDist pfwd E ≠ Pi.single x₀ 1 := fun x₀ h ↦ by
    fin_cases x₀
    · have h1 := congr_fun h 1
      rw [hlim] at h1
      norm_num at h1
    · have h0 := congr_fun h 0
      rw [hlim] at h0
      norm_num at h0
    · have h0 := congr_fun h 0
      rw [hlim] at h0
      norm_num at h0
  have hne_fwd : iterLimitDist pfwd E ≠ pfwd := fun h ↦ by
    have h2 := congr_fun h 2
    rw [hlim] at h2
    norm_num [pfwd] at h2
  refine ⟨pfwd, pbwd, E, hfwd, hbwd_pos, fun x ↦ rfl, hsupp, hlim, hne_01, hne_unif,
    hne_dirac, hne_fwd, tendsto_iterDBCI_iterate hfwd zero_lt_one zero_lt_one hbwd_rep,
    iterDBCI_iterLimitDist hfwd zero_lt_one hbwd_rep⟩

end Witnesses

end Papers.arxiv_2609_27120
