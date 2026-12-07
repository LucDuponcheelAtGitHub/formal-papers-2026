module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2605_05860.FacetDuality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Frontier Assumption Check and Free Lunch Characterization

This module formalizes Section 5 of Hori and Sekitani (`arXiv:2605.05860v1`):
- the dual weight set $W$ and the normalized trade-off multiplier simplex, together with the
  coordinate weight linear program minima $v_i^*$ and $u_r^*$;
- the dual half-space representation of the polyhedral superset $P$ in terms of $W$, and the
  linear-programming sufficient condition $v_i^* > 0$, $u_r^* > 0$ ensuring
  $\partial^s(P) = \partial^w(P)$;
- the free-lunch feasible set $\{d^+ \in \mathbb{R}^s_+ \mid (0, d^+) \in P\}$, its closedness,
  boundedness, and compactness under $u_r^* > 0$, and the equivalence between a strictly positive
  optimal free-lunch objective value and the existence of a free-lunch production point
  $(0, y) \in T_{\mathrm{VRS\text{-}TO}}$ with $y \in \bar{\mathbb{R}}^s_+$.

## Main declarations

- `Papers.«arxiv-2605.05860».dualWeightSet`, `Papers.«arxiv-2605.05860».multiplierSimplex`,
  `Papers.«arxiv-2605.05860».optInputWeight`, `Papers.«arxiv-2605.05860».optOutputWeight`.
- `Papers.«arxiv-2605.05860».isCompact_multiplierSimplex`,
  `Papers.«arxiv-2605.05860».dualWeightSet_nonempty_iff_multiplierSimplex_nonempty`,
  `Papers.«arxiv-2605.05860».isLeast_optInputWeight`,
  `Papers.«arxiv-2605.05860».isLeast_optOutputWeight`.
- `Papers.«arxiv-2605.05860».polyhedralPPS_eq_dualWeightSet`,
  `Papers.«arxiv-2605.05860».polyhedralPPS_ne_univ_iff_multiplierSimplex_nonempty`,
  `Papers.«arxiv-2605.05860».strongEffFrontier_eq_weakEffFrontier_of_pos_optWeights`.
- `Papers.«arxiv-2605.05860».freeLunchFeasible`,
  `Papers.«arxiv-2605.05860».isClosed_freeLunchFeasible`,
  `Papers.«arxiv-2605.05860».isBounded_freeLunchFeasible`,
  `Papers.«arxiv-2605.05860».isCompact_freeLunchFeasible`,
  `Papers.«arxiv-2605.05860».exists_isGreatest_freeLunch_of_zero_mem`,
  `Papers.«arxiv-2605.05860».exists_pos_isGreatest_freeLunch_iff`.

## Source correspondence

- Section 5 (Frontier Assumption Check and Free Lunch Issue):
  - Dual weight set $W$ and trade-off multiplier simplex (Theorem 5.1):
    `vecMul_sub_vecMul_nonneg_iff`, `dualWeightSet`, `multiplierSimplex`,
    `convex_multiplierSimplex`, `isCompact_multiplierSimplex`,
    `dualWeightSet_nonempty_iff_multiplierSimplex_nonempty`, `optInputWeight`, `optOutputWeight`,
    `isLeast_optInputWeight`, `isLeast_optOutputWeight`, `optInputWeight_le_of_mem`,
    `optOutputWeight_le_of_mem`.
  - Dual representation of $P$ and LP sufficient condition for $\partial^s(P) = \partial^w(P)$
    (Theorem 5.1): `FacetPresentation.normalized_mem_dualWeightSet`,
    `polyhedralPPS_eq_dualWeightSet`, `polyhedralPPS_ne_univ_iff_multiplierSimplex_nonempty`,
    `polyhedralPPS_ne_univ_of_multiplierSimplex_nonempty`,
    `strongEffFrontier_eq_weakEffFrontier_of_pos_optWeights`.
  - Free lunch characterization (Theorem 5.2, program `(Free)`): `freeLunchFeasible`,
    `isClosed_freeLunchFeasible`, `isBounded_freeLunchFeasible`, `isCompact_freeLunchFeasible`,
    `exists_isGreatest_freeLunch_of_zero_mem`, `exists_pos_isGreatest_freeLunch_iff`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_05860

/-! ### Dual weight set, trade-off multiplier simplex, and optimal coordinate weights -/

/-- Columnwise characterization of the dual trade-off inequality $v R^- - u R^+ \ge 0$. -/
theorem vecMul_sub_vecMul_nonneg_iff {m s K : ℕ}
    {v : Fin m → ℝ} {u : Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ} :
    0 ≤ v ᵥ* Rminus - u ᵥ* Rplus ↔
      ∀ t, u ⬝ᵥ (fun r ↦ Rplus r t) ≤ v ⬝ᵥ (fun i ↦ Rminus i t) := by
  rw [Pi.le_def]
  refine forall_congr' fun t ↦ ?_
  simp only [Pi.zero_apply, Pi.sub_apply, Matrix.vecMul, sub_nonneg]

/-- The dual weight set $W$ of triples $(v, u, \sigma) \in \mathbb{R}^m \times \mathbb{R}^s \times
\mathbb{R}$ with $v \cdot \bm{1}_m + u \cdot \bm{1}_s = 1$, $v \cdot X_j - u \cdot Y_j - \sigma
\ge 0$ for all $j$, $v R^- - u R^+ \ge 0$, and $(v, u) \in \mathbb{R}^m_+ \times
\mathbb{R}^s_+$. -/
def dualWeightSet {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Set ((Fin m → ℝ) × (Fin s → ℝ) × ℝ) :=
  {w | w.1 ⬝ᵥ onesVec m + w.2.1 ⬝ᵥ onesVec s = 1 ∧
    (∀ j, w.1 ⬝ᵥ X j - w.2.1 ⬝ᵥ Y j - w.2.2 ≥ 0) ∧
    0 ≤ w.1 ᵥ* Rminus - w.2.1 ᵥ* Rplus ∧
    w.1 ∈ nonnegOrthant m ∧ w.2.1 ∈ nonnegOrthant s}

/-- Definitional expansion of `dualWeightSet`. -/
theorem dualWeightSet_def {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    dualWeightSet X Y Rminus Rplus =
      {w | w.1 ⬝ᵥ onesVec m + w.2.1 ⬝ᵥ onesVec s = 1 ∧
        (∀ j, w.1 ⬝ᵥ X j - w.2.1 ⬝ᵥ Y j - w.2.2 ≥ 0) ∧
        0 ≤ w.1 ᵥ* Rminus - w.2.1 ᵥ* Rplus ∧
        w.1 ∈ nonnegOrthant m ∧ w.2.1 ∈ nonnegOrthant s} := by rfl

@[simp, grind =]
theorem mem_dualWeightSet_iff {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {w : (Fin m → ℝ) × (Fin s → ℝ) × ℝ} :
    w ∈ dualWeightSet X Y Rminus Rplus ↔
      w.1 ⬝ᵥ onesVec m + w.2.1 ⬝ᵥ onesVec s = 1 ∧
      (∀ j, w.1 ⬝ᵥ X j - w.2.1 ⬝ᵥ Y j - w.2.2 ≥ 0) ∧
      0 ≤ w.1 ᵥ* Rminus - w.2.1 ᵥ* Rplus ∧
      w.1 ∈ nonnegOrthant m ∧ w.2.1 ∈ nonnegOrthant s := by rfl

/-- The dual weight set $W$ is convex. -/
theorem convex_dualWeightSet {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Convex ℝ (dualWeightSet X Y Rminus Rplus) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_dualWeightSet_iff] at hw₁ hw₂ ⊢
  refine ⟨?_, fun j ↦ ?_, ?_,
    convex_nonnegOrthant m hw₁.2.2.2.1 hw₂.2.2.2.1 ha hb hab,
    convex_nonnegOrthant s hw₁.2.2.2.2 hw₂.2.2.2.2 ha hb hab⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    calc a * w₁.1 ⬝ᵥ onesVec m + b * w₂.1 ⬝ᵥ onesVec m +
          (a * w₁.2.1 ⬝ᵥ onesVec s + b * w₂.2.1 ⬝ᵥ onesVec s)
        = a * (w₁.1 ⬝ᵥ onesVec m + w₁.2.1 ⬝ᵥ onesVec s) +
            b * (w₂.1 ⬝ᵥ onesVec m + w₂.2.1 ⬝ᵥ onesVec s) := by ring
      _ = 1 := by rw [hw₁.1, hw₂.1]; linarith
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    have h₁ : 0 ≤ a * (w₁.1 ⬝ᵥ X j - w₁.2.1 ⬝ᵥ Y j - w₁.2.2) := mul_nonneg ha (hw₁.2.1 j)
    have h₂ : 0 ≤ b * (w₂.1 ⬝ᵥ X j - w₂.2.1 ⬝ᵥ Y j - w₂.2.2) := mul_nonneg hb (hw₂.2.1 j)
    linarith
  · rw [vecMul_sub_vecMul_nonneg_iff] at hw₁ hw₂ ⊢
    intro t
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (hw₁.2.2.1 t) ha
    have h₂ := mul_le_mul_of_nonneg_left (hw₂.2.2.1 t) hb
    linarith

/-- The trade-off multiplier simplex of pairs $(v, u) \in \mathbb{R}^m_+ \times \mathbb{R}^s_+$
satisfying $v \cdot \bm{1}_m + u \cdot \bm{1}_s = 1$ and $v R^- - u R^+ \ge 0$. -/
def multiplierSimplex {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {vu | vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1 ∧
    0 ≤ vu.1 ᵥ* Rminus - vu.2 ᵥ* Rplus ∧
    vu.1 ∈ nonnegOrthant m ∧ vu.2 ∈ nonnegOrthant s}

/-- Definitional expansion of `multiplierSimplex`. -/
theorem multiplierSimplex_def {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    multiplierSimplex Rminus Rplus =
      {vu | vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1 ∧
        0 ≤ vu.1 ᵥ* Rminus - vu.2 ᵥ* Rplus ∧
        vu.1 ∈ nonnegOrthant m ∧ vu.2 ∈ nonnegOrthant s} := by rfl

@[simp, grind =]
theorem mem_multiplierSimplex_iff {m s K : ℕ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {vu : (Fin m → ℝ) × (Fin s → ℝ)} :
    vu ∈ multiplierSimplex Rminus Rplus ↔
      vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1 ∧
      0 ≤ vu.1 ᵥ* Rminus - vu.2 ᵥ* Rplus ∧
      vu.1 ∈ nonnegOrthant m ∧ vu.2 ∈ nonnegOrthant s := by rfl

/-- Projecting $(v, u, \sigma) \in W$ onto $(v, u)$ lands in `multiplierSimplex`. -/
theorem mem_multiplierSimplex_of_mem_dualWeightSet {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {w : (Fin m → ℝ) × (Fin s → ℝ) × ℝ} (hw : w ∈ dualWeightSet X Y Rminus Rplus) :
    (w.1, w.2.1) ∈ multiplierSimplex Rminus Rplus :=
  ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

/-- Lifting $(v, u)$ in `multiplierSimplex` by setting
$\sigma = \min_j (v \cdot X_j - u \cdot Y_j)$ produces an element of `dualWeightSet`. -/
theorem mem_dualWeightSet_inf' {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {vu : (Fin m → ℝ) × (Fin s → ℝ)} (hvu : vu ∈ multiplierSimplex Rminus Rplus) :
    (vu.1, vu.2, Finset.univ.inf' Finset.univ_nonempty fun j ↦ vu.1 ⬝ᵥ X j - vu.2 ⬝ᵥ Y j) ∈
      dualWeightSet X Y Rminus Rplus := by
  refine ⟨hvu.1, fun j ↦ ?_, hvu.2.1, hvu.2.2.1, hvu.2.2.2⟩
  exact sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ j))

/-- For `[NeZero n]`, the dual weight set $W$ is nonempty if and only if the trade-off multiplier
simplex is nonempty. -/
theorem dualWeightSet_nonempty_iff_multiplierSimplex_nonempty {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    (dualWeightSet X Y Rminus Rplus).Nonempty ↔
      (multiplierSimplex Rminus Rplus).Nonempty :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨(w.1, w.2.1), mem_multiplierSimplex_of_mem_dualWeightSet hw⟩,
    fun ⟨_, hvu⟩ ↦ ⟨_, mem_dualWeightSet_inf' X Y hvu⟩⟩

/-- The trade-off multiplier simplex is convex. -/
theorem convex_multiplierSimplex {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Convex ℝ (multiplierSimplex Rminus Rplus) := by
  intro vu₁ h₁ vu₂ h₂ a b ha hb hab
  rw [mem_multiplierSimplex_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_,
    convex_nonnegOrthant m h₁.2.2.1 h₂.2.2.1 ha hb hab,
    convex_nonnegOrthant s h₁.2.2.2 h₂.2.2.2 ha hb hab⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    calc a * vu₁.1 ⬝ᵥ onesVec m + b * vu₂.1 ⬝ᵥ onesVec m +
          (a * vu₁.2 ⬝ᵥ onesVec s + b * vu₂.2 ⬝ᵥ onesVec s)
        = a * (vu₁.1 ⬝ᵥ onesVec m + vu₁.2 ⬝ᵥ onesVec s) +
            b * (vu₂.1 ⬝ᵥ onesVec m + vu₂.2 ⬝ᵥ onesVec s) := by ring
      _ = 1 := by rw [h₁.1, h₂.1]; linarith
  · rw [vecMul_sub_vecMul_nonneg_iff] at h₁ h₂ ⊢
    intro t
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    have ht₁ := mul_le_mul_of_nonneg_left (h₁.2.1 t) ha
    have ht₂ := mul_le_mul_of_nonneg_left (h₂.2.1 t) hb
    linarith

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f : Fin d → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i, f i x := by
  classical
  have h : ∀ s : Finset (Fin d), Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
        funext fun _ ↦ Finset.sum_insert ha
      exact heq ▸ (hf a).add ih
  exact h Finset.univ

private lemma continuous_dotProduct_left {d : ℕ} (c : Fin d → ℝ) :
    Continuous fun z : Fin d → ℝ ↦ z ⬝ᵥ c :=
  continuous_sum_fin fun i ↦ Continuous.mul (continuous_apply i) continuous_const

private lemma continuous_dotProduct_right {d : ℕ} (c : Fin d → ℝ) :
    Continuous fun z : Fin d → ℝ ↦ c ⬝ᵥ z :=
  continuous_sum_fin fun i ↦ Continuous.mul continuous_const (continuous_apply i)

/-- The trade-off multiplier simplex is closed in $\mathbb{R}^m \times \mathbb{R}^s$. -/
theorem isClosed_multiplierSimplex {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    IsClosed (multiplierSimplex Rminus Rplus) := by
  have heq : multiplierSimplex Rminus Rplus =
      {vu : (Fin m → ℝ) × (Fin s → ℝ) | vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1} ∩
      (⋂ t : Fin K, {vu : (Fin m → ℝ) × (Fin s → ℝ) |
        vu.2 ⬝ᵥ (fun r ↦ Rplus r t) ≤ vu.1 ⬝ᵥ (fun i ↦ Rminus i t)}) ∩
      ((⋂ i : Fin m, {vu : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ vu.1 i}) ∩
        ⋂ r : Fin s, {vu : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ vu.2 r}) := by
    ext vu
    simp [mem_multiplierSimplex_iff, vecMul_sub_vecMul_nonneg_iff, and_assoc]
  rw [heq]
  have hc₁ : IsClosed {vu : (Fin m → ℝ) × (Fin s → ℝ) |
      vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1} :=
    isClosed_eq (((continuous_dotProduct_left _).comp continuous_fst).add
      ((continuous_dotProduct_left _).comp continuous_snd)) continuous_const
  have hc₂ : IsClosed (⋂ t : Fin K, {vu : (Fin m → ℝ) × (Fin s → ℝ) |
      vu.2 ⬝ᵥ (fun r ↦ Rplus r t) ≤ vu.1 ⬝ᵥ (fun i ↦ Rminus i t)}) :=
    isClosed_iInter fun t ↦ isClosed_le
      ((continuous_dotProduct_left _).comp continuous_snd)
      ((continuous_dotProduct_left _).comp continuous_fst)
  have hc₃ : IsClosed (⋂ i : Fin m, {vu : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ vu.1 i}) :=
    isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  have hc₄ : IsClosed (⋂ r : Fin s, {vu : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ vu.2 r}) :=
    isClosed_iInter fun r ↦ isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)
  exact (hc₁.inter hc₂).inter (hc₃.inter hc₄)

/-- The trade-off multiplier simplex is compact in $\mathbb{R}^m \times \mathbb{R}^s$. -/
theorem isCompact_multiplierSimplex {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    IsCompact (multiplierSimplex Rminus Rplus) := by
  let box : Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
    (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : Fin s ↦ Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_multiplierSimplex Rminus Rplus) fun vu hvu ↦ ?_
  obtain ⟨hsum, _, hv0, hu0⟩ := mem_multiplierSimplex_iff.mp hvu
  replace hv0 := mem_nonnegOrthant_iff.mp hv0
  replace hu0 := mem_nonnegOrthant_iff.mp hu0
  rw [dotProduct_onesVec, dotProduct_onesVec] at hsum
  have hv_sum_nonneg : 0 ≤ ∑ i : Fin m, vu.1 i := Finset.sum_nonneg fun i _ ↦ hv0 i
  have hu_sum_nonneg : 0 ≤ ∑ r : Fin s, vu.2 r := Finset.sum_nonneg fun r _ ↦ hu0 r
  refine ⟨fun i _ ↦ ⟨hv0 i, ?_⟩, fun r _ ↦ ⟨hu0 r, ?_⟩⟩
  · have hle := Finset.single_le_sum (fun i' _ ↦ hv0 i') (Finset.mem_univ i)
    linarith
  · have hle := Finset.single_le_sum (fun r' _ ↦ hu0 r') (Finset.mem_univ r)
    linarith

/-- Optimal value $v_i^*$ of minimizing the $i$-th input weight $v_i$ over
`multiplierSimplex Rminus Rplus`. -/
noncomputable def optInputWeight {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) (i : Fin m) : ℝ :=
  sInf ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.1 i) '' multiplierSimplex Rminus Rplus)

/-- Definitional expansion of `optInputWeight`. -/
theorem optInputWeight_def {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) (i : Fin m) :
    optInputWeight Rminus Rplus i =
      sInf ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.1 i) ''
        multiplierSimplex Rminus Rplus) := by rfl

/-- Optimal value $u_r^*$ of minimizing the $r$-th output weight $u_r$ over
`multiplierSimplex Rminus Rplus`. -/
noncomputable def optOutputWeight {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) (r : Fin s) : ℝ :=
  sInf ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.2 r) '' multiplierSimplex Rminus Rplus)

/-- Definitional expansion of `optOutputWeight`. -/
theorem optOutputWeight_def {m s K : ℕ}
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) (r : Fin s) :
    optOutputWeight Rminus Rplus r =
      sInf ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.2 r) ''
        multiplierSimplex Rminus Rplus) := by rfl

/-- When `multiplierSimplex Rminus Rplus` is nonempty, `optInputWeight Rminus Rplus i` is the
attained minimum of $v_i$ over `multiplierSimplex Rminus Rplus`. -/
theorem isLeast_optInputWeight {m s K : ℕ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty) (i : Fin m) :
    IsLeast ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.1 i) ''
      multiplierSimplex Rminus Rplus) (optInputWeight Rminus Rplus i) := by
  have hcomp : IsCompact ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.1 i) ''
      multiplierSimplex Rminus Rplus) :=
    (isCompact_multiplierSimplex Rminus Rplus).image ((continuous_apply i).comp continuous_fst)
  obtain ⟨val, hval⟩ := hcomp.exists_isLeast (hFeas.image _)
  have heq : optInputWeight Rminus Rplus i = val := by
    rw [optInputWeight_def]
    exact le_antisymm (csInf_le hval.bddBelow hval.1)
      (le_csInf ⟨val, hval.1⟩ fun y hy ↦ hval.2 hy)
  exact heq ▸ hval

/-- When `multiplierSimplex Rminus Rplus` is nonempty, `optOutputWeight Rminus Rplus r` is the
attained minimum of $u_r$ over `multiplierSimplex Rminus Rplus`. -/
theorem isLeast_optOutputWeight {m s K : ℕ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty) (r : Fin s) :
    IsLeast ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.2 r) ''
      multiplierSimplex Rminus Rplus) (optOutputWeight Rminus Rplus r) := by
  have hcomp : IsCompact ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.2 r) ''
      multiplierSimplex Rminus Rplus) :=
    (isCompact_multiplierSimplex Rminus Rplus).image ((continuous_apply r).comp continuous_snd)
  obtain ⟨val, hval⟩ := hcomp.exists_isLeast (hFeas.image _)
  have heq : optOutputWeight Rminus Rplus r = val := by
    rw [optOutputWeight_def]
    exact le_antisymm (csInf_le hval.bddBelow hval.1)
      (le_csInf ⟨val, hval.1⟩ fun y hy ↦ hval.2 hy)
  exact heq ▸ hval

/-- Every pair $(v, u)$ in `multiplierSimplex Rminus Rplus` satisfies $v_i^* \le v_i$. -/
theorem optInputWeight_le_of_mem {m s K : ℕ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {vu : (Fin m → ℝ) × (Fin s → ℝ)}
    (hvu : vu ∈ multiplierSimplex Rminus Rplus) (i : Fin m) :
    optInputWeight Rminus Rplus i ≤ vu.1 i :=
  (isLeast_optInputWeight ⟨vu, hvu⟩ i).2 ⟨vu, hvu, rfl⟩

/-- Every pair $(v, u)$ in `multiplierSimplex Rminus Rplus` satisfies $u_r^* \le u_r$. -/
theorem optOutputWeight_le_of_mem {m s K : ℕ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {vu : (Fin m → ℝ) × (Fin s → ℝ)}
    (hvu : vu ∈ multiplierSimplex Rminus Rplus) (r : Fin s) :
    optOutputWeight Rminus Rplus r ≤ vu.2 r :=
  (isLeast_optOutputWeight ⟨vu, hvu⟩ r).2 ⟨vu, hvu, rfl⟩

/-- When `multiplierSimplex Rminus Rplus` is nonempty, every optimal input weight $v_i^*$ is
nonnegative. -/
theorem optInputWeight_nonneg {m s K : ℕ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty) (i : Fin m) :
    0 ≤ optInputWeight Rminus Rplus i := by
  obtain ⟨vu, hvu, hval⟩ := (isLeast_optInputWeight hFeas i).1
  exact hval ▸ mem_nonnegOrthant_iff.mp hvu.2.2.1 i

/-- When `multiplierSimplex Rminus Rplus` is nonempty, every optimal output weight $u_r^*$ is
nonnegative. -/
theorem optOutputWeight_nonneg {m s K : ℕ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty) (r : Fin s) :
    0 ≤ optOutputWeight Rminus Rplus r := by
  obtain ⟨vu, hvu, hval⟩ := (isLeast_optOutputWeight hFeas r).1
  exact hval ▸ mem_nonnegOrthant_iff.mp hvu.2.2.2 r

/-! ### Dual half-space characterization of $P$ and LP frontier condition -/

private lemma mulVec_single_one_apply {d K : ℕ} (R : Matrix (Fin d) (Fin K) ℝ)
    (t : Fin K) (k : Fin d) :
    (R *ᵥ Pi.single t 1) k = R k t := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_eq_single t]
  · simp
  · intro t' hne; simp [Pi.single_eq_of_ne hne]

/-- Normalizing any facet $(v^l, u^l, \sigma^l)$ of `polyhedralPPS` by
$S_l = v^l \cdot \bm{1}_m + u^l \cdot \bm{1}_s > 0$ yields an element of `dualWeightSet`. -/
theorem FacetPresentation.normalized_mem_dualWeightSet {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) (l : Fin F.numFacets) :
    let S := F.inputNormal l ⬝ᵥ onesVec m + F.outputNormal l ⬝ᵥ onesVec s
    (S⁻¹ • F.inputNormal l, S⁻¹ • F.outputNormal l, S⁻¹ * F.intercept l) ∈
      dualWeightSet X Y Rminus Rplus := by
  intro S
  have hS : 0 < S := F.normal_sum_pos l
  have hS_inv : 0 ≤ S⁻¹ := inv_nonneg.mpr hS.le
  obtain ⟨hv_nn, hu_nn⟩ := F.normal_nonneg l
  rw [mem_dualWeightSet_iff]
  refine ⟨?_, fun j ↦ ?_, vecMul_sub_vecMul_nonneg_iff.mpr fun t ↦ ?_,
    mem_nonnegOrthant_iff.mpr fun i ↦ mul_nonneg hS_inv (mem_nonnegOrthant_iff.mp hv_nn i),
    mem_nonnegOrthant_iff.mpr fun r ↦ mul_nonneg hS_inv (mem_nonnegOrthant_iff.mp hu_nn r)⟩
  · simp only [smul_dotProduct, smul_eq_mul]
    rw [← mul_add, inv_mul_cancel₀ hS.ne']
  · have hobs := F.eval_nonneg (mem_polyhedralPPS_observed X Y Rminus Rplus j) l
    simp only [smul_dotProduct, smul_eq_mul]
    have hmul := mul_nonneg hS_inv hobs
    linarith
  · obtain ⟨z, hzP, hz_eq⟩ := (F.isLeast_intercept l).1
    have hpi : (0 : Fin K → ℝ) ≤ Pi.single t 1 := fun t' ↦ by
      rcases eq_or_ne t' t with rfl | hne <;> simp [*]
    have hz'_mem := add_mulVec_mem_polyhedralPPS hzP hpi
    have hz'_ge := F.eval_nonneg hz'_mem l
    have hRminus : Rminus *ᵥ Pi.single t 1 = fun i ↦ Rminus i t :=
      funext (mulVec_single_one_apply Rminus t)
    have hRplus : Rplus *ᵥ Pi.single t 1 = fun r ↦ Rplus r t :=
      funext (mulVec_single_one_apply Rplus t)
    rw [hRminus, hRplus, dotProduct_add, dotProduct_add] at hz'_ge
    have hcol : 0 ≤ F.inputNormal l ⬝ᵥ (fun i ↦ Rminus i t) -
        F.outputNormal l ⬝ᵥ (fun r ↦ Rplus r t) := by linarith
    simp only [smul_dotProduct, smul_eq_mul]
    have hmul := mul_nonneg hS_inv hcol
    linarith

/-- Normalizing the normal pair $(v^l, u^l)$ of any facet of `polyhedralPPS` yields a point in
`multiplierSimplex`. -/
theorem FacetPresentation.normalized_mem_multiplierSimplex {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (F : FacetPresentation (polyhedralPPS X Y Rminus Rplus)) (l : Fin F.numFacets) :
    let S := F.inputNormal l ⬝ᵥ onesVec m + F.outputNormal l ⬝ᵥ onesVec s
    (S⁻¹ • F.inputNormal l, S⁻¹ • F.outputNormal l) ∈ multiplierSimplex Rminus Rplus :=
  mem_multiplierSimplex_of_mem_dualWeightSet (F.normalized_mem_dualWeightSet l)

/-- Dual half-space characterization of the polyhedral superset $P$ (`[NeZero n]`):
$P = \{(x, y) \mid \forall (v, u, \sigma) \in W,\, \sigma \le v \cdot x - u \cdot y\}$. -/
theorem polyhedralPPS_eq_dualWeightSet {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    polyhedralPPS X Y Rminus Rplus =
      {p | ∀ w ∈ dualWeightSet X Y Rminus Rplus, w.2.2 ≤ w.1 ⬝ᵥ p.1 - w.2.1 ⬝ᵥ p.2} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp w hw
    obtain ⟨lam, pi, hlam0, hlam1, hpi0, hx, hy⟩ := mem_polyhedralPPS_iff.mp hp
    obtain ⟨_, hXY, hR, hv0, hu0⟩ := mem_dualWeightSet_iff.mp hw
    have hx_dot : w.1 ⬝ᵥ (∑ j, lam j • X j + Rminus *ᵥ pi) ≤ w.1 ⬝ᵥ p.1 := by
      have hdiff : p.1 - (∑ j, lam j • X j + Rminus *ᵥ pi) ∈ nonnegOrthant m :=
        mem_nonnegOrthant_iff.mpr fun i ↦ sub_nonneg.mpr (hx i)
      have hnn := dotProduct_nonneg_of_mem_nonnegOrthant hv0 hdiff
      rw [dotProduct_sub] at hnn; linarith
    have hy_dot : w.2.1 ⬝ᵥ p.2 ≤ w.2.1 ⬝ᵥ (∑ j, lam j • Y j + Rplus *ᵥ pi) := by
      have hdiff : (∑ j, lam j • Y j + Rplus *ᵥ pi) - p.2 ∈ nonnegOrthant s :=
        mem_nonnegOrthant_iff.mpr fun r ↦ sub_nonneg.mpr (hy r)
      have hnn := dotProduct_nonneg_of_mem_nonnegOrthant hu0 hdiff
      rw [dotProduct_sub] at hnn; linarith
    have hexp_x : w.1 ⬝ᵥ (∑ j, lam j • X j + Rminus *ᵥ pi) =
        ∑ j, lam j * (w.1 ⬝ᵥ X j) + (w.1 ᵥ* Rminus) ⬝ᵥ pi := by
      rw [dotProduct_add, dotProduct_sum, Matrix.dotProduct_mulVec]
      simp only [dotProduct_smul, smul_eq_mul]
    have hexp_y : w.2.1 ⬝ᵥ (∑ j, lam j • Y j + Rplus *ᵥ pi) =
        ∑ j, lam j * (w.2.1 ⬝ᵥ Y j) + (w.2.1 ᵥ* Rplus) ⬝ᵥ pi := by
      rw [dotProduct_add, dotProduct_sum, Matrix.dotProduct_mulVec]
      simp only [dotProduct_smul, smul_eq_mul]
    have htrade : 0 ≤ (w.1 ᵥ* Rminus - w.2.1 ᵥ* Rplus) ⬝ᵥ pi :=
      dotProduct_nonneg_of_mem_nonnegOrthant (mem_nonnegOrthant_iff.mpr hR)
        (mem_nonnegOrthant_iff.mpr hpi0)
    rw [sub_dotProduct] at htrade
    have hconv : w.2.2 ≤ ∑ j, lam j * (w.1 ⬝ᵥ X j) - ∑ j, lam j * (w.2.1 ⬝ᵥ Y j) := by
      rw [← Finset.sum_sub_distrib]
      calc w.2.2 = (∑ j, lam j) * w.2.2 := by rw [hlam1, one_mul]
        _ = ∑ j, lam j * w.2.2 := Finset.sum_mul _ _ _
        _ ≤ ∑ j, (lam j * (w.1 ⬝ᵥ X j) - lam j * (w.2.1 ⬝ᵥ Y j)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := mul_nonneg (hlam0 j) (hXY j)
            linarith
    linarith
  · intro hp
    let F := polyhedralFacets X Y Rminus Rplus
    refine F.mem_iff.mpr fun l ↦ ?_
    let S := F.inputNormal l ⬝ᵥ onesVec m + F.outputNormal l ⬝ᵥ onesVec s
    have hS : 0 < S := F.normal_sum_pos l
    have hw := F.normalized_mem_dualWeightSet l
    have hineq := hp _ hw
    simp only [smul_dotProduct, smul_eq_mul] at hineq
    have hmul : S * (S⁻¹ * F.intercept l) ≤
        S * (S⁻¹ * (F.inputNormal l ⬝ᵥ p.1) - S⁻¹ * (F.outputNormal l ⬝ᵥ p.2)) :=
      mul_le_mul_of_nonneg_left hineq hS.le
    have hcancel : S * (S⁻¹ * F.intercept l) = F.intercept l := mul_inv_cancel_left₀ hS.ne' _
    have hcancel_rhs : S * (S⁻¹ * (F.inputNormal l ⬝ᵥ p.1) - S⁻¹ * (F.outputNormal l ⬝ᵥ p.2)) =
        F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2 := by
      rw [mul_sub, mul_inv_cancel_left₀ hS.ne', mul_inv_cancel_left₀ hS.ne']
    linarith

/-- For `[NeZero n]`, the polyhedral superset $P$ is a proper subset of
$\mathbb{R}^m \times \mathbb{R}^s$ if and only if `multiplierSimplex Rminus Rplus` is nonempty. -/
theorem polyhedralPPS_ne_univ_iff_multiplierSimplex_nonempty {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    polyhedralPPS X Y Rminus Rplus ≠ Set.univ ↔
      (multiplierSimplex Rminus Rplus).Nonempty := by
  constructor
  · intro hne
    by_contra hEmpty
    have hW : dualWeightSet X Y Rminus Rplus = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      exact hEmpty ⟨(w.1, w.2.1), mem_multiplierSimplex_of_mem_dualWeightSet hw⟩
    apply hne
    rw [polyhedralPPS_eq_dualWeightSet, hW]
    ext p; simp
  · rintro ⟨vu, hvu⟩ hP
    let σ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ vu.1 ⬝ᵥ X j - vu.2 ⬝ᵥ Y j
    have hw : (vu.1, vu.2, σ) ∈ dualWeightSet X Y Rminus Rplus := mem_dualWeightSet_inf' X Y hvu
    let M : ℝ := 1 - σ
    let p : (Fin m → ℝ) × (Fin s → ℝ) := (-M • onesVec m, M • onesVec s)
    have hpP : p ∈ polyhedralPPS X Y Rminus Rplus := hP ▸ Set.mem_univ p
    rw [polyhedralPPS_eq_dualWeightSet] at hpP
    have hineq := hpP _ hw
    have heval : vu.1 ⬝ᵥ p.1 - vu.2 ⬝ᵥ p.2 = σ - 1 := by
      simp only [p, dotProduct_smul, smul_eq_mul]
      calc -M * (vu.1 ⬝ᵥ onesVec m) - M * (vu.2 ⬝ᵥ onesVec s)
          = -M * (vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s) := by ring
        _ = -M * 1 := by rw [hvu.1]
        _ = σ - 1 := by dsimp only [M]; ring
    linarith

/-- Whenever `multiplierSimplex Rminus Rplus` is nonempty (`[NeZero n]`), the polyhedral superset
$P$ is not the whole space $\mathbb{R}^m \times \mathbb{R}^s$. -/
theorem polyhedralPPS_ne_univ_of_multiplierSimplex_nonempty {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty) :
    polyhedralPPS X Y Rminus Rplus ≠ Set.univ :=
  (polyhedralPPS_ne_univ_iff_multiplierSimplex_nonempty X Y Rminus Rplus).mpr hFeas

/-- Linear-programming sufficient condition for $\partial^s(P) = \partial^w(P)$
(`[NeZero m]`, `[NeZero s]`, `[NeZero n]`): if every optimal coordinate weight satisfies
$v_i^* > 0$ and $u_r^* > 0$, then the strongly and weakly efficient frontiers of $P$ coincide. -/
theorem strongEffFrontier_eq_weakEffFrontier_of_pos_optWeights {n m s K : ℕ}
    [NeZero m] [NeZero s] [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hv : ∀ i, 0 < optInputWeight Rminus Rplus i)
    (hu : ∀ r, 0 < optOutputWeight Rminus Rplus r) :
    strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus) := by
  let F := polyhedralFacets X Y Rminus Rplus
  refine (strongEffFrontier_eq_weakEffFrontier_iff_normals_pos F).mpr fun l ↦ ?_
  let S := F.inputNormal l ⬝ᵥ onesVec m + F.outputNormal l ⬝ᵥ onesVec s
  have hS : 0 < S := F.normal_sum_pos l
  have hnorm : (S⁻¹ • F.inputNormal l, S⁻¹ • F.outputNormal l) ∈
      multiplierSimplex Rminus Rplus := F.normalized_mem_multiplierSimplex l
  have hFeas : (multiplierSimplex Rminus Rplus).Nonempty := ⟨_, hnorm⟩
  refine ⟨mem_posOrthant_iff.mpr fun i ↦ ?_, mem_posOrthant_iff.mpr fun r ↦ ?_⟩
  · have hle : optInputWeight Rminus Rplus i ≤ S⁻¹ * F.inputNormal l i :=
      (isLeast_optInputWeight hFeas i).2 ⟨_, hnorm, rfl⟩
    have hpos : 0 < S⁻¹ * F.inputNormal l i := lt_of_lt_of_le (hv i) hle
    have hmul := mul_pos hS hpos
    rwa [mul_inv_cancel_left₀ hS.ne'] at hmul
  · have hle : optOutputWeight Rminus Rplus r ≤ S⁻¹ * F.outputNormal l r :=
      (isLeast_optOutputWeight hFeas r).2 ⟨_, hnorm, rfl⟩
    have hpos : 0 < S⁻¹ * F.outputNormal l r := lt_of_lt_of_le (hu r) hle
    have hmul := mul_pos hS hpos
    rwa [mul_inv_cancel_left₀ hS.ne'] at hmul

/-! ### Free lunch feasible set, compactness, and LP characterization -/

/-- The feasible set $\{d \in \mathbb{R}^s_+ \mid (0, d) \in P\}$ of the free-lunch linear
program. -/
def freeLunchFeasible {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Set (Fin s → ℝ) :=
  {d | (0, d) ∈ polyhedralPPS X Y Rminus Rplus ∧ d ∈ nonnegOrthant s}

/-- Definitional expansion of `freeLunchFeasible`. -/
theorem freeLunchFeasible_def {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    freeLunchFeasible X Y Rminus Rplus =
      {d | (0, d) ∈ polyhedralPPS X Y Rminus Rplus ∧ d ∈ nonnegOrthant s} := by rfl

@[simp, grind =]
theorem mem_freeLunchFeasible_iff {n m s K : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    {d : Fin s → ℝ} :
    d ∈ freeLunchFeasible X Y Rminus Rplus ↔
      (0, d) ∈ polyhedralPPS X Y Rminus Rplus ∧ d ∈ nonnegOrthant s := by rfl

/-- The free-lunch feasible set is convex. -/
theorem convex_freeLunchFeasible {n m s K : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    Convex ℝ (freeLunchFeasible X Y Rminus Rplus) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  refine ⟨?_, convex_nonnegOrthant s hd₁.2 hd₂.2 ha hb hab⟩
  have hconv := convex_polyhedralPPS X Y Rminus Rplus hd₁.1 hd₂.1 ha hb hab
  simpa using hconv

/-- For `[NeZero n]`, the polyhedral superset $P$ is closed in $\mathbb{R}^m \times
\mathbb{R}^s$. -/
theorem isClosed_polyhedralPPS {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    IsClosed (polyhedralPPS X Y Rminus Rplus) := by
  let F := polyhedralFacets X Y Rminus Rplus
  have heq : polyhedralPPS X Y Rminus Rplus =
      ⋂ l : Fin F.numFacets, {p : (Fin m → ℝ) × (Fin s → ℝ) |
        F.intercept l ≤ F.inputNormal l ⬝ᵥ p.1 - F.outputNormal l ⬝ᵥ p.2} := by
    ext p
    simp only [F.mem_iff, Set.mem_iInter, Set.mem_ofPred_eq, ge_iff_le, sub_nonneg]
  rw [heq]
  exact isClosed_iInter fun l ↦ isClosed_le continuous_const
    (((continuous_dotProduct_right _).comp continuous_fst).sub
      ((continuous_dotProduct_right _).comp continuous_snd))

/-- For `[NeZero n]`, the free-lunch feasible set is closed in $\mathbb{R}^s$. -/
theorem isClosed_freeLunchFeasible {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (Rminus : Matrix (Fin m) (Fin K) ℝ) (Rplus : Matrix (Fin s) (Fin K) ℝ) :
    IsClosed (freeLunchFeasible X Y Rminus Rplus) := by
  have heq : freeLunchFeasible X Y Rminus Rplus =
      (fun d : Fin s → ℝ ↦ ((0 : Fin m → ℝ), d)) ⁻¹' polyhedralPPS X Y Rminus Rplus ∩
        ⋂ r : Fin s, {d : Fin s → ℝ | 0 ≤ d r} := by
    ext d; simp [mem_freeLunchFeasible_iff]
  rw [heq]
  exact ((isClosed_polyhedralPPS X Y Rminus Rplus).preimage
    (continuous_const.prodMk continuous_id)).inter
    (isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_apply r))

/-- Under `[NeZero n]`, nonemptiness of `multiplierSimplex Rminus Rplus`, and positivity of every
optimal output weight $u_r^* > 0$, the free-lunch feasible set is compact. -/
theorem isCompact_freeLunchFeasible {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty)
    (hu : ∀ r, 0 < optOutputWeight Rminus Rplus r) :
    IsCompact (freeLunchFeasible X Y Rminus Rplus) := by
  obtain ⟨vu, hvu⟩ := hFeas
  let σ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ vu.1 ⬝ᵥ X j - vu.2 ⬝ᵥ Y j
  have hw : (vu.1, vu.2, σ) ∈ dualWeightSet X Y Rminus Rplus := mem_dualWeightSet_inf' X Y hvu
  let box : Set (Fin s → ℝ) :=
    Set.univ.pi fun r : Fin s ↦ Set.Icc (0 : ℝ) (max (-σ) 0 / vu.2 r)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_freeLunchFeasible X Y Rminus Rplus) fun d hd r _ ↦ ?_
  obtain ⟨hdP, hd0⟩ := mem_freeLunchFeasible_iff.mp hd
  replace hd0 := mem_nonnegOrthant_iff.mp hd0
  have hu_nn := mem_nonnegOrthant_iff.mp hvu.2.2.2
  refine ⟨hd0 r, ?_⟩
  rw [polyhedralPPS_eq_dualWeightSet] at hdP
  have hineq := hdP _ hw
  simp only [dotProduct_zero, zero_sub] at hineq
  have hur_pos : 0 < vu.2 r := lt_of_lt_of_le (hu r) (optOutputWeight_le_of_mem hvu r)
  have hsingle : vu.2 r * d r ≤ vu.2 ⬝ᵥ d := by
    rw [dotProduct]
    exact Finset.single_le_sum (fun r' _ ↦ mul_nonneg (hu_nn r') (hd0 r')) (Finset.mem_univ r)
  have hbound : d r * vu.2 r ≤ max (-σ) 0 := by
    have hneg : -σ ≤ max (-σ) 0 := le_max_left _ _
    linarith
  exact (le_div_iff₀ hur_pos).mpr hbound

/-- Under `[NeZero n]`, nonemptiness of `multiplierSimplex Rminus Rplus`, and positivity of every
optimal output weight $u_r^* > 0$, the free-lunch feasible set is bounded. -/
theorem isBounded_freeLunchFeasible {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty)
    (hu : ∀ r, 0 < optOutputWeight Rminus Rplus r) :
    Bornology.IsBounded (freeLunchFeasible X Y Rminus Rplus) :=
  (isCompact_freeLunchFeasible X Y hFeas hu).isBounded

/-- When $(0, 0) \in P$, `multiplierSimplex Rminus Rplus` is nonempty, and $u_r^* > 0$ for all $r$
(`[NeZero n]`), the free-lunch linear program attains a nonnegative maximum value. -/
theorem exists_isGreatest_freeLunch_of_zero_mem {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hFeas : (multiplierSimplex Rminus Rplus).Nonempty)
    (hu : ∀ r, 0 < optOutputWeight Rminus Rplus r)
    (h0 : (0, 0) ∈ polyhedralPPS X Y Rminus Rplus) :
    ∃ val ≥ 0, IsGreatest
      ((fun d : Fin s → ℝ ↦ ∑ r, d r) '' freeLunchFeasible X Y Rminus Rplus) val := by
  have h0_mem : (0 : Fin s → ℝ) ∈ freeLunchFeasible X Y Rminus Rplus :=
    ⟨h0, zero_mem_nonnegOrthant s⟩
  have hcomp : IsCompact ((fun d : Fin s → ℝ ↦ ∑ r, d r) ''
      freeLunchFeasible X Y Rminus Rplus) :=
    (isCompact_freeLunchFeasible X Y hFeas hu).image
      (continuous_sum_fin fun r ↦ continuous_apply r)
  obtain ⟨val, hval⟩ := hcomp.exists_isGreatest ⟨0, 0, h0_mem, by simp⟩
  exact ⟨val, hval.2 ⟨0, h0_mem, by simp⟩, hval⟩

/-- Free lunch characterization (`[NeZero n]`): assuming each coordinate LP
$\min \{ u_r \mid (v, u) \in \mathrm{multiplierSimplex} \}$ attains a strictly positive optimal
value $u_r^* > 0$, the free-lunch linear program
$\max \{\sum_r d_r \mid (0, d) \in P,\, d \in \mathbb{R}^s_+\}$ attains a strictly positive
optimal value if and only if there exists $y \in \bar{\mathbb{R}}^s_+$ such that
$(0, y) \in T_{\mathrm{VRS\text{-}TO}}$. -/
theorem exists_pos_isGreatest_freeLunch_iff {n m s K : ℕ} [NeZero n]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    {Rminus : Matrix (Fin m) (Fin K) ℝ} {Rplus : Matrix (Fin s) (Fin K) ℝ}
    (hu : ∀ r, 0 < optOutputWeight Rminus Rplus r ∧
      IsLeast ((fun vu : (Fin m → ℝ) × (Fin s → ℝ) ↦ vu.2 r) ''
        multiplierSimplex Rminus Rplus) (optOutputWeight Rminus Rplus r)) :
    (∃ val > 0, IsGreatest
      ((fun d : Fin s → ℝ ↦ ∑ r, d r) '' freeLunchFeasible X Y Rminus Rplus) val) ↔
      ∃ y ∈ nonnegNonzero s, (0, y) ∈ vrsTradeOffPPS X Y Rminus Rplus := by
  constructor
  · rintro ⟨val, hval_pos, ⟨⟨d, hd, hsum⟩, _⟩⟩
    obtain ⟨hdP, hd0⟩ := mem_freeLunchFeasible_iff.mp hd
    have hd_nz : d ∈ nonnegNonzero s := by
      refine mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hd0, ?_⟩
      rintro rfl
      simp at hsum
      linarith
    exact ⟨d, hd_nz, mem_vrsTradeOffPPS_iff.mpr ⟨hdP, zero_mem_nonnegOrthant m, hd_nz⟩⟩
  · rintro ⟨y, hy_nz, hy_vrs⟩
    obtain ⟨_, r₀, _⟩ := mem_nonnegNonzero_iff_exists_pos.mp hy_nz
    obtain ⟨vu, hvu, _⟩ := (hu r₀).2.1
    have hFeas : (multiplierSimplex Rminus Rplus).Nonempty := ⟨vu, hvu⟩
    have hy_feas : y ∈ freeLunchFeasible X Y Rminus Rplus :=
      ⟨(mem_vrsTradeOffPPS_iff.mp hy_vrs).1, nonnegNonzero_subset_nonnegOrthant s hy_nz⟩
    have hcomp : IsCompact ((fun d : Fin s → ℝ ↦ ∑ r, d r) ''
        freeLunchFeasible X Y Rminus Rplus) :=
      (isCompact_freeLunchFeasible X Y hFeas fun r ↦ (hu r).1).image
        (continuous_sum_fin fun r ↦ continuous_apply r)
    obtain ⟨val, hval⟩ := hcomp.exists_isGreatest ⟨∑ r, y r, y, hy_feas, rfl⟩
    have hy_pos : 0 < ∑ r, y r := by
      simpa only [dotProduct_onesVec] using dotProduct_onesVec_pos_of_mem_nonnegNonzero hy_nz
    exact ⟨val, lt_of_lt_of_le hy_pos (hval.2 ⟨y, hy_feas, rfl⟩), hval⟩

end Papers.arxiv_2605_05860
