module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori and Kazuyuki Sekitani,
   "A closer target setting approach to boundary problems with the Russell graph measure",
   arXiv:2605.05860 (v1), https://arxiv.org/abs/2605.05860. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2605_05860.ExtendedMaxAxioms
public import Papers.arxiv_2605_05860.FareLovellLevkoff
public import Papers.arxiv_2605_05860.FrontierFreeLunch

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reference-Set Trade-Off Analysis, Joint Domain Witnesses, and Facet Counterexample

This module formalizes Section 6 of Hori and Sekitani (`arXiv:2605.05860v1`), constructs a
multi-DMU, multi-input, multi-output joint domain witness inhabiting the boundary, frontier, and
free-lunch regimes simultaneously, and establishes the polyhedral counterexample showing why
nonemptiness of `multiplierSimplex` ($P \ne \mathbb{R}^{m+s}$) is required.

## Main declarations

- `Papers.«arxiv-2605.05860».baseRefMultiplierSet`, `Papers.«arxiv-2605.05860».IsRefTradeOffPair`,
  `Papers.«arxiv-2605.05860».refTradeOffRminus`, `Papers.«arxiv-2605.05860».refTradeOffRplus`,
  `Papers.«arxiv-2605.05860».mem_multiplierSimplex_refTradeOff_iff`,
  `Papers.«arxiv-2605.05860».mem_vrsTradeOffPPS_refTradeOff_iff`.
- `Papers.«arxiv-2605.05860».IsFglOptimal.of_input_le_zero`,
  `Papers.«arxiv-2605.05860».fglMeasure_eq_and_levkoffMeasure_eq_of_zero_input_target`.
- `Papers.«arxiv-2605.05860».exists_joint_boundary_freeLunch_vrsTradeOffPPS`,
  `Papers.«arxiv-2605.05860».exists_observedData_polyhedralPPS_eq_univ_strongEffFrontier_empty`.

## Source correspondence

- Section 6 (An Illustrative Example): trade-off multiplier feasibility system, reference-set
  $T_{\mathrm{VRS\text{-}TO}}$ formulation with silver–bronze substitution, and free-lunch `(SM)`
  failure of $E_{\mathrm{FGL}}$, $\bar{E}_{\mathrm{FGL}}$, and $H$ versus $\hat{F}$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_05860

/-! ### Reference-set production trade-off matrices and multiplier simplex characterizations -/

/-- Unrefined reference-set multiplier system consisting of $(v, u) \in \mathbb{R}^m_+ \times
\mathbb{R}^s_+$ with $v \cdot \bm{1}_m + u \cdot \bm{1}_s = 1$ and
$v \cdot (X_p - X_q) - u \cdot (Y_p - Y_q) \ge 0$ for all $p \notin B$ and $q \in B$. -/
def baseRefMultiplierSet {n m s : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (B : Finset (Fin n)) : Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
  {vu | vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1 ∧ vu.1 ∈ nonnegOrthant m ∧
    vu.2 ∈ nonnegOrthant s ∧ ∀ p ∉ B, ∀ q ∈ B, 0 ≤ vu.1 ⬝ᵥ (X p - X q) - vu.2 ⬝ᵥ (Y p - Y q)}

/-- Definitional expansion of `baseRefMultiplierSet`. -/
theorem baseRefMultiplierSet_def {n m s : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (B : Finset (Fin n)) : baseRefMultiplierSet X Y B =
      {vu | vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1 ∧ vu.1 ∈ nonnegOrthant m ∧
        vu.2 ∈ nonnegOrthant s ∧
        ∀ p ∉ B, ∀ q ∈ B, 0 ≤ vu.1 ⬝ᵥ (X p - X q) - vu.2 ⬝ᵥ (Y p - Y q)} := by rfl

@[simp, grind =]
theorem mem_baseRefMultiplierSet_iff {n m s : ℕ} {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {B : Finset (Fin n)} {vu : (Fin m → ℝ) × (Fin s → ℝ)} : vu ∈ baseRefMultiplierSet X Y B ↔
      vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1 ∧ vu.1 ∈ nonnegOrthant m ∧
      vu.2 ∈ nonnegOrthant s ∧
      ∀ p ∉ B, ∀ q ∈ B, 0 ≤ vu.1 ⬝ᵥ (X p - X q) - vu.2 ⬝ᵥ (Y p - Y q) := by rfl

/-- If a non-reference DMU $p \notin B$ strictly dominates a reference DMU $q \in B$ in every
coordinate, `baseRefMultiplierSet X Y B` has no feasible multiplier pair. -/
theorem baseRefMultiplierSet_eq_empty_of_strictDom {n m s : ℕ} {X : Fin n → Fin m → ℝ}
    {Y : Fin n → Fin s → ℝ} {B : Finset (Fin n)} {p q : Fin n} (hp : p ∉ B) (hq : q ∈ B)
    (hdom : InputOutputStrictLt (X p, Y p) (X q, Y q)) : baseRefMultiplierSet X Y B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro vu hvu
  obtain ⟨hsum, hv, hu, hpair⟩ := mem_baseRefMultiplierSet_iff.mp hvu
  obtain ⟨hx_lt, hy_lt⟩ := inputOutputStrictLt_iff.mp hdom
  have hdx : X q - X p ∈ posOrthant m := mem_posOrthant_iff.mpr fun i ↦ sub_pos.mpr (hx_lt i)
  have hdy : Y p - Y q ∈ posOrthant s := mem_posOrthant_iff.mpr fun r ↦ sub_pos.mpr (hy_lt r)
  have hne : vu.1 ≠ 0 ∨ vu.2 ≠ 0 := by by_contra! hzero; simp [hzero.1, hzero.2] at hsum
  have hpos : 0 < vu.1 ⬝ᵥ (X q - X p) + vu.2 ⬝ᵥ (Y p - Y q) := hne.elim
    (fun hv_ne ↦ add_pos_of_pos_of_nonneg (dotProduct_pos_of_mem_nonnegNonzero_mem_posOrthant
        (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hv, hv_ne⟩) hdx)
      (dotProduct_nonneg_of_mem_nonnegOrthant hu (posOrthant_subset_nonnegOrthant s hdy)))
    (fun hu_ne ↦ add_pos_of_nonneg_of_pos
      (dotProduct_nonneg_of_mem_nonnegOrthant hv (posOrthant_subset_nonnegOrthant m hdx))
      (dotProduct_pos_of_mem_nonnegNonzero_mem_posOrthant
        (mem_nonnegNonzero_iff.mpr ⟨mem_nonnegOrthant_iff.mp hu, hu_ne⟩) hdy))
  have heq : vu.1 ⬝ᵥ (X p - X q) - vu.2 ⬝ᵥ (Y p - Y q) =
      -(vu.1 ⬝ᵥ (X q - X p) + vu.2 ⬝ᵥ (Y p - Y q)) := by simp only [dotProduct_sub]; ring
  linarith [hpair p hp q hq]

/-- Active DMU pair predicate for a refined reference subset $B \subseteq \mathrm{Fin}\,n$ and
pivot $j_0 \in \mathrm{Fin}\,n$, selecting $(p, q) \in (\mathrm{univ} \setminus B) \times B$
together with $(p, j_0)$ for $p \in B \setminus \{j_0\}$. -/
def IsRefTradeOffPair {n : ℕ} (B : Finset (Fin n)) (j₀ : Fin n) (pq : Fin n × Fin n) : Prop :=
  (pq.1 ∉ B ∧ pq.2 ∈ B) ∨ (pq.1 ∈ B ∧ pq.1 ≠ j₀ ∧ pq.2 = j₀)

/-- Definitional expansion of `IsRefTradeOffPair`. -/
theorem isRefTradeOffPair_def {n : ℕ} (B : Finset (Fin n)) (j₀ : Fin n) (pq : Fin n × Fin n) :
    IsRefTradeOffPair B j₀ pq =
      ((pq.1 ∉ B ∧ pq.2 ∈ B) ∨ (pq.1 ∈ B ∧ pq.1 ≠ j₀ ∧ pq.2 = j₀)) := by rfl

@[simp, grind =]
theorem isRefTradeOffPair_iff {n : ℕ} {B : Finset (Fin n)} {j₀ : Fin n} {pq : Fin n × Fin n} :
    IsRefTradeOffPair B j₀ pq ↔
      (pq.1 ∉ B ∧ pq.2 ∈ B) ∨ (pq.1 ∈ B ∧ pq.1 ≠ j₀ ∧ pq.2 = j₀) := by rfl

/-- Decidability of `IsRefTradeOffPair`. -/
instance instDecidableIsRefTradeOffPair {n : ℕ} (B : Finset (Fin n)) (j₀ : Fin n)
    (pq : Fin n × Fin n) : Decidable (IsRefTradeOffPair B j₀ pq) :=
  inferInstanceAs (Decidable ((pq.1 ∉ B ∧ pq.2 ∈ B) ∨ (pq.1 ∈ B ∧ pq.1 ≠ j₀ ∧ pq.2 = j₀)))

/-- Refined reference-set input trade-off matrix $R^- \in \mathbb{R}^{m \times (n^2 + 1)}$ with
differences $X_p - X_q$ on `IsRefTradeOffPair B j₀ (p, q)` and zero elsewhere. -/
def refTradeOffRminus {n m : ℕ} (X : Fin n → Fin m → ℝ) (B : Finset (Fin n)) (j₀ : Fin n) :
    Matrix (Fin m) (Fin (n * n + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.lastCases 0 fun t ↦
    let pq := finProdFinEquiv.symm t
    if IsRefTradeOffPair B j₀ pq then X pq.1 i - X pq.2 i else 0

/-- Definitional expansion of `refTradeOffRminus`. -/
theorem refTradeOffRminus_def {n m : ℕ} (X : Fin n → Fin m → ℝ) (B : Finset (Fin n))
    (j₀ : Fin n) : refTradeOffRminus X B j₀ = Matrix.of fun i ↦ Fin.lastCases 0 fun t ↦
      let pq := finProdFinEquiv.symm t
      if IsRefTradeOffPair B j₀ pq then X pq.1 i - X pq.2 i else 0 := by rfl

@[simp] theorem refTradeOffRminus_last {n m : ℕ} (X : Fin n → Fin m → ℝ) (B : Finset (Fin n))
    (j₀ : Fin n) (i : Fin m) : refTradeOffRminus X B j₀ i (Fin.last (n * n)) = 0 := by
  simp [refTradeOffRminus_def]

@[simp] theorem refTradeOffRminus_castSucc {n m : ℕ} (X : Fin n → Fin m → ℝ) (B : Finset (Fin n))
    (j₀ : Fin n) (i : Fin m) (pq : Fin n × Fin n) :
    refTradeOffRminus X B j₀ i (finProdFinEquiv pq).castSucc =
      if IsRefTradeOffPair B j₀ pq then X pq.1 i - X pq.2 i else 0 := by
  rw [refTradeOffRminus_def, Matrix.of_apply, Fin.lastCases_castSucc,
    finProdFinEquiv.symm_apply_apply]

/-- Refined reference-set output trade-off matrix $R^+ \in \mathbb{R}^{s \times (n^2 + 1)}$ with
differences $Y_p - Y_q$ on `IsRefTradeOffPair B j₀ (p, q)`, zero on inactive pairs, and unit
output substitution $e_{r_{\mathrm{lo}}} - e_{r_{\mathrm{hi}}}$ in the final column. -/
def refTradeOffRplus {n s : ℕ} (Y : Fin n → Fin s → ℝ) (B : Finset (Fin n)) (j₀ : Fin n)
    (rHi rLo : Fin s) : Matrix (Fin s) (Fin (n * n + 1)) ℝ :=
  Matrix.of fun r ↦ Fin.lastCases
    ((Pi.single rLo 1 : Fin s → ℝ) r - (Pi.single rHi 1 : Fin s → ℝ) r) fun t ↦
      let pq := finProdFinEquiv.symm t
      if IsRefTradeOffPair B j₀ pq then Y pq.1 r - Y pq.2 r else 0

/-- Definitional expansion of `refTradeOffRplus`. -/
theorem refTradeOffRplus_def {n s : ℕ} (Y : Fin n → Fin s → ℝ) (B : Finset (Fin n)) (j₀ : Fin n)
    (rHi rLo : Fin s) : refTradeOffRplus Y B j₀ rHi rLo =
      Matrix.of fun r ↦ Fin.lastCases
        ((Pi.single rLo 1 : Fin s → ℝ) r - (Pi.single rHi 1 : Fin s → ℝ) r) fun t ↦
          let pq := finProdFinEquiv.symm t
          if IsRefTradeOffPair B j₀ pq then Y pq.1 r - Y pq.2 r else 0 := by rfl

@[simp] theorem refTradeOffRplus_last {n s : ℕ} (Y : Fin n → Fin s → ℝ) (B : Finset (Fin n))
    (j₀ : Fin n) (rHi rLo r : Fin s) : refTradeOffRplus Y B j₀ rHi rLo r (Fin.last (n * n)) =
      (Pi.single rLo 1 : Fin s → ℝ) r - (Pi.single rHi 1 : Fin s → ℝ) r := by
  simp [refTradeOffRplus_def]

@[simp] theorem refTradeOffRplus_castSucc {n s : ℕ} (Y : Fin n → Fin s → ℝ) (B : Finset (Fin n))
    (j₀ : Fin n) (rHi rLo r : Fin s) (pq : Fin n × Fin n) :
    refTradeOffRplus Y B j₀ rHi rLo r (finProdFinEquiv pq).castSucc =
      if IsRefTradeOffPair B j₀ pq then Y pq.1 r - Y pq.2 r else 0 := by
  rw [refTradeOffRplus_def, Matrix.of_apply, Fin.lastCases_castSucc,
    finProdFinEquiv.symm_apply_apply]

private lemma refTradeOff_col_of_pos {n m s : ℕ} (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (B : Finset (Fin n)) (j₀ : Fin n) (rHi rLo : Fin s) {p q : Fin n}
    (hact : IsRefTradeOffPair B j₀ (p, q)) :
    (fun r ↦ refTradeOffRplus Y B j₀ rHi rLo r (finProdFinEquiv (p, q)).castSucc) = Y p - Y q ∧
      (fun i ↦ refTradeOffRminus X B j₀ i (finProdFinEquiv (p, q)).castSucc) = X p - X q :=
  ⟨by ext r; rw [refTradeOffRplus_castSucc]; split_ifs; rfl,
   by ext i; rw [refTradeOffRminus_castSucc]; split_ifs; rfl⟩

/-- Exact characterization of `multiplierSimplex` for `(refTradeOffRminus X B j₀,
refTradeOffRplus Y B j₀ rHi rLo)`: $(v, u)$ belongs to the multiplier simplex iff
$v \cdot \bm{1}_m + u \cdot \bm{1}_s = 1$, $(v, u) \in \mathbb{R}^m_+ \times \mathbb{R}^s_+$,
$u_{r_{\mathrm{lo}}} \le u_{r_{\mathrm{hi}}}$, $v \cdot (X_p - X_q) - u \cdot (Y_p - Y_q) \ge 0$
for $(p, q) \in (\mathrm{univ} \setminus B) \times B$, and
$v \cdot (X_p - X_{j_0}) - u \cdot (Y_p - Y_{j_0}) \ge 0$ for $p \in B \setminus \{j_0\}$. -/
theorem mem_multiplierSimplex_refTradeOff_iff {n m s : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (B : Finset (Fin n)) (j₀ : Fin n) (rHi rLo : Fin s)
    {vu : (Fin m → ℝ) × (Fin s → ℝ)} :
    vu ∈ multiplierSimplex (refTradeOffRminus X B j₀) (refTradeOffRplus Y B j₀ rHi rLo) ↔
      vu.1 ⬝ᵥ onesVec m + vu.2 ⬝ᵥ onesVec s = 1 ∧ vu.1 ∈ nonnegOrthant m ∧
      vu.2 ∈ nonnegOrthant s ∧ vu.2 rLo ≤ vu.2 rHi ∧
      (∀ p ∉ B, ∀ q ∈ B, 0 ≤ vu.1 ⬝ᵥ (X p - X q) - vu.2 ⬝ᵥ (Y p - Y q)) ∧
      (∀ p ∈ B, p ≠ j₀ → 0 ≤ vu.1 ⬝ᵥ (X p - X j₀) - vu.2 ⬝ᵥ (Y p - Y j₀)) := by
  rw [mem_multiplierSimplex_iff, vecMul_sub_vecMul_nonneg_iff]
  have hlast : (vu.2 ⬝ᵥ (fun r ↦ refTradeOffRplus Y B j₀ rHi rLo r (Fin.last (n * n))) ≤
      vu.1 ⬝ᵥ (fun i ↦ refTradeOffRminus X B j₀ i (Fin.last (n * n)))) ↔ vu.2 rLo ≤ vu.2 rHi := by
    have hrhs : (fun i ↦ refTradeOffRminus X B j₀ i (Fin.last (n * n))) = 0 := by ext i; simp
    have hlhs : (fun r ↦ refTradeOffRplus Y B j₀ rHi rLo r (Fin.last (n * n))) =
        (Pi.single rLo 1 : Fin s → ℝ) - (Pi.single rHi 1 : Fin s → ℝ) :=
      funext fun r ↦ refTradeOffRplus_last Y B j₀ rHi rLo r
    rw [hrhs, hlhs, dotProduct_zero, dotProduct_sub, dotProduct_single, dotProduct_single,
      mul_one, mul_one, sub_nonpos]
  constructor
  · rintro ⟨h1, hcol, hv, hu⟩
    refine ⟨h1, hv, hu, hlast.mp (hcol (Fin.last (n * n))), fun p hp q hq ↦ ?_, fun p hp hne ↦ ?_⟩
    · have h := hcol (finProdFinEquiv (p, q)).castSucc
      obtain ⟨hl, hr⟩ := refTradeOff_col_of_pos X Y B j₀ rHi rLo (Or.inl ⟨hp, hq⟩)
      rw [hl, hr] at h; exact sub_nonneg.mpr h
    · have h := hcol (finProdFinEquiv (p, j₀)).castSucc
      obtain ⟨hl, hr⟩ := refTradeOff_col_of_pos X Y B j₀ rHi rLo (Or.inr ⟨hp, hne, rfl⟩)
      rw [hl, hr] at h; exact sub_nonneg.mpr h
  · rintro ⟨h1, hv, hu, hsub, houtB, hinB⟩
    refine ⟨h1, Fin.lastCases (hlast.mpr hsub) fun t ↦ ?_, hv, hu⟩
    obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective t
    by_cases hact : IsRefTradeOffPair B j₀ (p, q)
    · obtain ⟨hl, hr⟩ := refTradeOff_col_of_pos X Y B j₀ rHi rLo hact; rw [hl, hr]
      rcases isRefTradeOffPair_iff.mp hact with ⟨hp, hq⟩ | ⟨hp, hne, rfl⟩
      · exact sub_nonneg.mp (houtB p hp q hq)
      · exact sub_nonneg.mp (hinB p hp hne)
    · have hl : (fun r ↦ refTradeOffRplus Y B j₀ rHi rLo r (finProdFinEquiv (p, q)).castSucc) =
          0 := by ext r; rw [refTradeOffRplus_castSucc]; split_ifs; rfl
      have hr : (fun i ↦ refTradeOffRminus X B j₀ i (finProdFinEquiv (p, q)).castSucc) = 0 := by
        ext i; rw [refTradeOffRminus_castSucc]; split_ifs; rfl
      rw [hl, hr, dotProduct_zero, dotProduct_zero]

/-- Every multiplier pair for `(refTradeOffRminus X B j₀, refTradeOffRplus Y B j₀ rHi rLo)`
satisfies the unrefined system `baseRefMultiplierSet X Y B` on the same subset $B$. -/
theorem multiplierSimplex_refTradeOff_subset_baseRefMultiplierSet {n m s : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ) (B : Finset (Fin n)) (j₀ : Fin n)
    (rHi rLo : Fin s) : multiplierSimplex (refTradeOffRminus X B j₀)
      (refTradeOffRplus Y B j₀ rHi rLo) ⊆ baseRefMultiplierSet X Y B := fun _ hvu ↦
  let ⟨h1, hv, hu, _, houtB, _⟩ := (mem_multiplierSimplex_refTradeOff_iff X Y B j₀ rHi rLo).mp hvu
  mem_baseRefMultiplierSet_iff.mpr ⟨h1, hv, hu, houtB⟩

/-- Primal envelopment characterization of `vrsTradeOffPPS` under `(refTradeOffRminus X B j₀,
refTradeOffRplus Y B j₀ rHi rLo)` via active pair weights $\pi_{(p,q)} \ge 0$ and output
substitution weight $\pi_0 \ge 0$. -/
theorem mem_vrsTradeOffPPS_refTradeOff_iff {n m s : ℕ} (X : Fin n → Fin m → ℝ)
    (Y : Fin n → Fin s → ℝ) (B : Finset (Fin n)) (j₀ : Fin n) (rHi rLo : Fin s)
    {p : (Fin m → ℝ) × (Fin s → ℝ)} :
    p ∈ vrsTradeOffPPS X Y (refTradeOffRminus X B j₀) (refTradeOffRplus Y B j₀ rHi rLo) ↔
      (∃ (lam : Fin n → ℝ) (piPair : Fin n × Fin n → ℝ) (piSub : ℝ),
        (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧
        (∀ pq, IsRefTradeOffPair B j₀ pq → 0 ≤ piPair pq) ∧ 0 ≤ piSub ∧
        ∑ j, lam j • X j + ∑ pq ∈ Finset.univ.filter (IsRefTradeOffPair B j₀),
          piPair pq • (X pq.1 - X pq.2) ≤ p.1 ∧
        p.2 ≤ ∑ j, lam j • Y j + (∑ pq ∈ Finset.univ.filter (IsRefTradeOffPair B j₀),
          piPair pq • (Y pq.1 - Y pq.2)) +
          piSub • ((Pi.single rLo 1 : Fin s → ℝ) - (Pi.single rHi 1 : Fin s → ℝ))) ∧
      p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegNonzero s := by
  let active := Finset.univ.filter (IsRefTradeOffPair B j₀)
  have hRm (pi : Fin (n * n + 1) → ℝ) : refTradeOffRminus X B j₀ *ᵥ pi =
      ∑ pq ∈ active, pi (finProdFinEquiv pq).castSucc • (X pq.1 - X pq.2) := by
    ext i
    simp only [active, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, refTradeOffRminus_last,
      zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Finset.sum_filter, ← finProdFinEquiv.sum_comp]
    exact Finset.sum_congr rfl fun pq _ ↦ by rw [refTradeOffRminus_castSucc]; split_ifs <;> ring
  have hRp (pi : Fin (n * n + 1) → ℝ) : refTradeOffRplus Y B j₀ rHi rLo *ᵥ pi =
      (∑ pq ∈ active, pi (finProdFinEquiv pq).castSucc • (Y pq.1 - Y pq.2)) + pi (Fin.last (n * n))
        • ((Pi.single rLo 1 : Fin s → ℝ) - (Pi.single rHi 1 : Fin s → ℝ)) := by
    ext r
    simp only [active, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, refTradeOffRplus_last,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    congr 1
    · rw [Finset.sum_filter, ← finProdFinEquiv.sum_comp]
      exact Finset.sum_congr rfl fun pq _ ↦ by rw [refTradeOffRplus_castSucc]; split_ifs <;> ring
    · ring
  rw [mem_vrsTradeOffPPS_iff, mem_polyhedralPPS_iff]
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨lam, pi, hlam0, hlam1, hpi0, hx, hy⟩
    refine ⟨lam, fun pq ↦ pi (finProdFinEquiv pq).castSucc, pi (Fin.last (n * n)),
      hlam0, hlam1, fun pq _ ↦ hpi0 _, hpi0 _, by rwa [hRm] at hx, ?_⟩
    rw [hRp, ← add_assoc] at hy; exact hy
  · rintro ⟨lam, piPair, piSub, hlam0, hlam1, hpiPair, hpiSub, hx, hy⟩
    let pi : Fin (n * n + 1) → ℝ := Fin.lastCases piSub fun t ↦
      if IsRefTradeOffPair B j₀ (finProdFinEquiv.symm t) then piPair (finProdFinEquiv.symm t) else 0
    have hpi0 : ∀ t, 0 ≤ pi t := Fin.lastCases
      (by dsimp only [pi]; rw [Fin.lastCases_last]; exact hpiSub) fun t ↦ by
        dsimp only [pi]; rw [Fin.lastCases_castSucc]
        split_ifs with h; · exact hpiPair _ h
        · exact le_rfl
    have hsum {k : ℕ} (Z : Fin n → Fin k → ℝ) :
        (∑ pq ∈ active, pi (finProdFinEquiv pq).castSucc • (Z pq.1 - Z pq.2)) =
          ∑ pq ∈ active, piPair pq • (Z pq.1 - Z pq.2) := Finset.sum_congr rfl fun pq hpq ↦ by
      have hact := (Finset.mem_filter.mp hpq).2
      dsimp only [pi]; rw [Fin.lastCases_castSucc, finProdFinEquiv.symm_apply_apply]; split_ifs; rfl
    refine ⟨lam, pi, hlam0, hlam1, hpi0, by rwa [hRm, hsum X], ?_⟩
    rw [hRp, hsum Y]; dsimp only [pi]; rw [Fin.lastCases_last, ← add_assoc]; exact hy

/-! ### Free-lunch zero-input target failure of `(SM)` versus extended max RGM -/

/-- If $x \in \mathbb{R}^m_{++}$, $y \in \mathbb{R}^s_{++}$, $x \le x'$, and $(0, \phi^*)$ is an
optimal Färe–Lovell gauge pair for $(x', y)$ relative to $T$, then $(0, \phi^*)$ is also an
optimal Färe–Lovell gauge pair for $(x, y)$ relative to $T$. -/
theorem IsFglOptimal.of_input_le_zero {m s : ℕ} {T : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x x' : Fin m → ℝ} {y phiStar : Fin s → ℝ} (hx : x ∈ posOrthant m) (hy : y ∈ posOrthant s)
    (hle : x ≤ x') (hopt' : IsFglOptimal T x' y 0 phiStar) : IsFglOptimal T x y 0 phiStar := by
  have hx' := mem_posOrthant_iff.mpr fun i ↦ lt_of_lt_of_le (mem_posOrthant_iff.mp hx i) (hle i)
  have hfeas0 : IsClassicalRgmFeasible T x y 0 phiStar := isClassicalRgmFeasible_iff.mpr
    ⟨by simpa only [hadamard_zero_left] using hopt'.feasible.mem_technology, hopt'.feasible.gauge⟩
  refine isFglOptimal_iff.mpr ⟨hfeas0, fun theta phi hfeas ↦ ?_⟩
  let thetaScaled : Fin m → ℝ := fun i ↦ theta i * x i / x' i
  have hxi_pos := mem_posOrthant_iff.mp hx; have hx'i_pos := mem_posOrthant_iff.mp hx'
  have hth_le : thetaScaled ≤ theta := fun i ↦ (div_le_iff₀ (hx'i_pos i)).mpr
    (mul_le_mul_of_nonneg_left (hle i) (hfeas.gauge.theta_nonneg i))
  have hgauge' : IsRgmGauge thetaScaled phi := isRgmGauge_iff.mpr
    ⟨fun i ↦ ⟨div_nonneg (mul_nonneg (hfeas.gauge.theta_nonneg i) (hxi_pos i).le)
        (hx'i_pos i).le, (hth_le i).trans (hfeas.gauge.theta_le_one i)⟩, hfeas.gauge.one_le_phi⟩
  have hhad : hadamard thetaScaled x' = hadamard theta x := funext fun i ↦ by
    simp [hadamard_apply, thetaScaled, div_mul_cancel₀ _ (hx'i_pos i).ne']
  have hmin' := hopt'.le_of_feasible
    (isClassicalRgmFeasible_iff.mpr ⟨hhad.symm ▸ hfeas.mem_technology, hgauge'⟩)
  rw [← rgmObjective_eq_fglObjective_of_posOrthant hx hy]
  rw [← rgmObjective_eq_fglObjective_of_posOrthant hx' hy] at hmin'
  refine hmin'.trans ?_; rw [rgmObjective_def, rgmObjective_def]
  exact div_le_div_of_nonneg_right
    (add_le_add (Finset.sum_le_sum fun i _ ↦ hth_le i) le_rfl) (by positivity)

/-- Free-lunch target failure of `(SM)` for $E_{\mathrm{FGL}}$, $\bar{E}_{\mathrm{FGL}}$, and $H$
versus strong monotonicity and positive targets of $\hat{F}$ on $T_{\mathrm{VRS\text{-}TO}}$: if
$(x, y), (x', y) \in T_{\mathrm{VRS\text{-}TO}}$ satisfy $x \in \mathbb{R}^m_{++}$, $x \le x'$,
$x \ne x'$, $y \in \mathbb{R}^s_{++}$, and `IsFglOptimal T x' y 0 phiStar`, then $(0, \phi^*)$ is
also optimal at $(x, y)$, all three minimization measures assign equal scores and violate `(SM)` on
$T \cap (\mathbb{R}^m_{++} \times \mathbb{R}^s_{++})$, whereas under `[NeZero n]`, $P \ne
\mathrm{univ}$, and $\partial^s(P) = \partial^w(P)$, $\hat{F}(x', y) < \hat{F}(x, y)$ with strictly
positive optimal input targets. -/
theorem fglMeasure_eq_and_levkoffMeasure_eq_of_zero_input_target {n m s K : ℕ} [NeZero n]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ} {Rminus : Matrix (Fin m) (Fin K) ℝ}
    {Rplus : Matrix (Fin s) (Fin K) ℝ} (hP : polyhedralPPS X Y Rminus Rplus ≠ Set.univ)
    (hFront : strongEffFrontier (polyhedralPPS X Y Rminus Rplus) =
      weakEffFrontier (polyhedralPPS X Y Rminus Rplus)) {x x' : Fin m → ℝ} {y phiStar : Fin s → ℝ}
    (hxy : (x, y) ∈ vrsTradeOffPPS X Y Rminus Rplus)
    (hx'y : (x', y) ∈ vrsTradeOffPPS X Y Rminus Rplus) (hx : x ∈ posOrthant m)
    (hy : y ∈ posOrthant s) (hle : x ≤ x') (hne : x ≠ x')
    (hopt' : IsFglOptimal (vrsTradeOffPPS X Y Rminus Rplus) x' y 0 phiStar) :
    let T := vrsTradeOffPPS X Y Rminus Rplus
    IsFglOptimal T x y 0 phiStar ∧
    (fglMeasure T (x, y) = fglMeasure T (x', y) ∧
      levkoffMeasure T (x, y) = levkoffMeasure T (x', y) ∧
      classicalRgmScore T (x, y) = classicalRgmScore T (x', y)) ∧
    (¬ IsStronglyMonotoneEff (T ∩ (posOrthant m ×ˢ posOrthant s)) (fglMeasure T) ∧
      ¬ IsStronglyMonotoneEff (T ∩ (posOrthant m ×ˢ posOrthant s)) (levkoffMeasure T) ∧
      ¬ IsStronglyMonotoneEff (T ∩ (posOrthant m ×ˢ posOrthant s)) (classicalRgmScore T)) ∧
    extMaxRgmScore T (x', y) < extMaxRgmScore T (x, y) ∧
    (∃ theta phi, IsExtMaxRgmOptimal T x y theta phi) ∧
    (∀ theta phi, IsExtMaxRgmOptimal T x y theta phi → hadamard theta x ∈ posOrthant m) ∧
    (∀ theta phi, IsExtMaxRgmOptimal T x' y theta phi → hadamard theta x' ∈ posOrthant m) := by
  intro T
  have hx' := mem_posOrthant_iff.mpr fun i ↦ lt_of_lt_of_le (mem_posOrthant_iff.mp hx i) (hle i)
  have hopt_x : IsFglOptimal T x y 0 phiStar := hopt'.of_input_le_zero hx hy hle
  obtain ⟨hrgm_x, _, hcl_lev_x, hlev_fgl_x⟩ :=
    classicalRgmScore_eq_levkoffMeasure_eq_fglMeasure_of_posOrthant T hx hy
  obtain ⟨hrgm_x', _, hcl_lev_x', hlev_fgl_x'⟩ :=
    classicalRgmScore_eq_levkoffMeasure_eq_fglMeasure_of_posOrthant T hx' hy
  have hfgl_eq : fglMeasure T (x, y) = fglMeasure T (x', y) := by
    rw [← hopt_x.fglObjective_eq_fglMeasure, ← hopt'.fglObjective_eq_fglMeasure,
      ← hrgm_x, ← hrgm_x']
  have hlev_eq : levkoffMeasure T (x, y) = levkoffMeasure T (x', y) := by
    rw [hlev_fgl_x, hlev_fgl_x', hfgl_eq]
  have hcl_eq : classicalRgmScore T (x, y) = classicalRgmScore T (x', y) := by
    rw [hcl_lev_x, hcl_lev_x', hlev_eq]
  have hnot_sm (eff : (Fin m → ℝ) × (Fin s → ℝ) → ℝ) (heq : eff (x, y) = eff (x', y)) :
      ¬ IsStronglyMonotoneEff (T ∩ (posOrthant m ×ˢ posOrthant s)) eff := fun hsm ↦ by
    have hgt := isStronglyMonotoneEff_iff.mp hsm (x, y) ⟨hxy, hx, hy⟩ (x', y) ⟨hx'y, hx', hy⟩
      (inputOutputLe_iff.mpr ⟨hle, le_rfl⟩) (fun h ↦ hne (Prod.mk.inj h).1)
    linarith
  have hlt := isStronglyMonotoneEff_iff.mp (isStronglyMonotoneEff_extMaxRgmScore hP hFront)
    (x, y) hxy (x', y) hx'y (inputOutputLe_iff.mpr ⟨hle, le_rfl⟩) (fun h ↦ hne (Prod.mk.inj h).1)
  exact ⟨hopt_x, ⟨hfgl_eq, hlev_eq, hcl_eq⟩,
    ⟨hnot_sm _ hfgl_eq, hnot_sm _ hlev_eq, hnot_sm _ hcl_eq⟩, hlt,
    exists_isExtMaxRgmOptimal hP hFront hxy,
    fun _ _ hopt ↦ hadamard_mem_posOrthant (hopt.theta_mem_posOrthant_and_pos hP hFront hxy).1 hx,
    fun _ _ hopt ↦ hadamard_mem_posOrthant (hopt.theta_mem_posOrthant_and_pos hP hFront hx'y).1 hx'⟩

/-! ### Multi-DMU, multi-input, multi-output joint domain witness -/

private def witnessX : Fin 2 → Fin 2 → ℝ := fun _ ↦ onesVec 2
private def witnessY : Fin 2 → Fin 2 → ℝ := fun j r ↦ if r = 0 then 5 else if j = 0 then 0 else 1

private def witnessRminus : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of fun i t ↦
  if t = 0 then (if i = 0 then 3 else -1) else if t = 1 then (if i = 0 then -1 else 3)
  else if t = 4 then -1 else if t = 5 then (if i = 0 then 4 else 0) else 0

private def witnessRplus : Matrix (Fin 2) (Fin 6) ℝ := Matrix.of fun r t ↦
  if t = 2 then (if r = 0 then -3 else 1) else if t = 3 then (if r = 0 then 1 else -3)
  else if t = 4 then (if r = 0 then -4 else 0) else if t = 5 then 1 else 0

private lemma mem_witness_multiplierSimplex_iff {v u : Fin 2 → ℝ} :
    (v, u) ∈ multiplierSimplex witnessRminus witnessRplus ↔
      v 0 + v 1 + (u 0 + u 1) = 1 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧
      v 1 ≤ 3 * v 0 ∧ v 0 ≤ 3 * v 1 ∧ u 1 ≤ 3 * u 0 ∧ u 0 ≤ 3 * u 1 ∧
      v 0 + v 1 ≤ 4 * u 0 ∧ u 0 + u 1 ≤ 4 * v 0 := by
  rw [mem_multiplierSimplex_iff, vecMul_sub_vecMul_nonneg_iff]
  simp only [Fin.sum_univ_two, mem_nonnegOrthant_iff, Fin.forall_fin_two, dotProduct,
    onesVec_apply, mul_one]
  constructor
  · rintro ⟨hsum, hcol, ⟨hv0, hv1⟩, ⟨hu0, hu1⟩⟩
    have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2
    have h3 := hcol 3; have h4 := hcol 4; have h5 := hcol 5
    norm_num [witnessRminus, witnessRplus] at h0 h1 h2 h3 h4 h5
    exact ⟨hsum, hv0, hv1, hu0, hu1, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  · rintro ⟨hsum, hv0, hv1, hu0, hu1, hc0, hc1, hc2, hc3, hc4, hc5⟩
    refine ⟨hsum, fun t ↦ ?_, ⟨hv0, hv1⟩, ⟨hu0, hu1⟩⟩
    fin_cases t <;> norm_num [witnessRminus, witnessRplus] <;> linarith

private lemma witness_freeLunch_mem : ((0 : Fin 2 → ℝ), onesVec 2) ∈
    vrsTradeOffPPS witnessX witnessY witnessRminus witnessRplus := by
  refine mem_vrsTradeOffPPS_iff.mpr ⟨mem_polyhedralPPS_iff.mpr
    ⟨Pi.single 1 1, Pi.single 4 1, fun j ↦ ?_, by simp, fun t ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩,
    zero_mem_nonnegOrthant 2, onesVec_mem_nonnegNonzero 2⟩
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp
  · fin_cases t <;> simp
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [Fin.sum_univ_two, witnessX, witnessRminus, Function.swap]
  · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      simp [Fin.sum_univ_two, witnessY, witnessRplus, Function.swap]; norm_num

private lemma witness_zero_input_isFglOptimal :
    IsFglOptimal (vrsTradeOffPPS witnessX witnessY witnessRminus witnessRplus)
      (fun _ ↦ 1 / 4) (onesVec 2) 0 (onesVec 2) := by
  have hx' : (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) ∈ posOrthant 2 :=
    mem_posOrthant_iff.mpr fun _ ↦ by norm_num
  refine isFglOptimal_iff.mpr ⟨isClassicalRgmFeasible_iff.mpr ⟨by simpa using witness_freeLunch_mem,
      isRgmGauge_iff.mpr ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp⟩⟩, fun th ph hfeas ↦ ?_⟩
  rw [← rgmObjective_eq_fglObjective_of_posOrthant hx' (onesVec_mem_posOrthant 2)]
  have hzw := (mem_vrsTradeOffPPS_iff.mp hfeas.mem_technology).1
  rw [polyhedralPPS_eq_dualWeightSet] at hzw
  have hw : ((fun _ : Fin 2 ↦ (1 / 3 : ℝ)), (fun _ : Fin 2 ↦ (1 / 6 : ℝ)), (-1 / 3 : ℝ)) ∈
      dualWeightSet witnessX witnessY witnessRminus witnessRplus :=
    mem_dualWeightSet_iff.mpr ⟨by simp; norm_num,
      fun j ↦ by rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
        norm_num [dotProduct, Fin.sum_univ_two, witnessX, witnessY, onesVec_apply],
      vecMul_sub_vecMul_nonneg_iff.mpr fun t ↦ by
        fin_cases t <;> norm_num [dotProduct, Fin.sum_univ_two, witnessRminus, witnessRplus],
      mem_nonnegOrthant_iff.mpr fun _ ↦ by norm_num, mem_nonnegOrthant_iff.mpr fun _ ↦ by norm_num⟩
  have hi := hzw _ hw
  simp only [dotProduct, Fin.sum_univ_two, hadamard_apply, onesVec_apply, mul_one] at hi
  have ha := hfeas.gauge.phi_pos 0; have hb := hfeas.gauge.phi_pos 1
  have hth0 := hfeas.gauge.theta_nonneg 0; have hth1 := hfeas.gauge.theta_nonneg 1
  have hcs : 4 ≤ (ph 0 + ph 1) * ((ph 0)⁻¹ + (ph 1)⁻¹) := by
    have hprod : 0 < ph 0 * ph 1 := mul_pos ha hb
    have hid : (ph 0 + ph 1) * ((ph 0)⁻¹ + (ph 1)⁻¹) * (ph 0 * ph 1) = (ph 0 + ph 1) ^ 2 := by
      field_simp [ha.ne', hb.ne']; ring
    nlinarith [sq_nonneg (ph 0 - ph 1)]
  have hinv_nn := add_nonneg (hfeas.gauge.inv_phi_nonneg 0) (hfeas.gauge.inv_phi_nonneg 1)
  have hstep : 4 ≤ (2 + (th 0 + th 1) / 2) * ((ph 0)⁻¹ + (ph 1)⁻¹) :=
    hcs.trans (mul_le_mul_of_nonneg_right (by linarith) hinv_nn)
  have hsum_ge : 2 ≤ th 0 + th 1 + ((ph 0)⁻¹ + (ph 1)⁻¹) := by nlinarith [sq_nonneg (th 0 + th 1)]
  simp only [rgmObjective_def, Fin.sum_univ_two, Pi.zero_apply, onesVec_apply, inv_one]
  norm_num at *; linarith

/-- Intended-domain multi-DMU, multi-input, multi-output ($n = 2$, $m = 2$, $s = 2$, $K = 6$)
joint non-vacuity witness inhabiting `IsObservedData`, boundary zero output $Y_{0,1} = 0$,
interior multiplier feasibility and positive optimal weights $v_i^* > 0$, $u_r^* > 0$, $P \ne
\mathrm{univ}$ with $\partial^s(P) = \partial^w(P)$, free lunch $(0, \bm{1}_2) \in
T_{\mathrm{VRS\text{-}TO}}$ with positive free-lunch LP optimum, zero-input Färe–Lovell optimality
and interior `(SM)` failure of $E_{\mathrm{FGL}}$ and $\bar{E}_{\mathrm{FGL}}$, classical RGM
non-attainment versus extended max RGM attainment with positive target and score in $(3/4, 1)$ at
$(X_0, Y_0)$, and nonemptiness of $\partial^w(T_{\mathrm{VRS\text{-}TO}}) \setminus
\partial^s(T_{\mathrm{VRS\text{-}TO}})$. -/
theorem exists_joint_boundary_freeLunch_vrsTradeOffPPS :
    ∃ (X Y : Fin 2 → Fin 2 → ℝ) (Rminus Rplus : Matrix (Fin 2) (Fin 6) ℝ),
      let P := polyhedralPPS X Y Rminus Rplus; let Tvrs := vrsTradeOffPPS X Y Rminus Rplus
      IsObservedData X Y ∧ Y 0 1 = 0 ∧
      ((fun _ ↦ (1 / 4 : ℝ)), (fun _ ↦ (1 / 4 : ℝ))) ∈ multiplierSimplex Rminus Rplus ∧
      (∀ i : Fin 2, 0 < optInputWeight Rminus Rplus i) ∧
      (∀ r : Fin 2, 0 < optOutputWeight Rminus Rplus r) ∧
      P ≠ Set.univ ∧ strongEffFrontier P = weakEffFrontier P ∧
      ((0, onesVec 2) ∈ Tvrs ∧
        (∃ val > 0, IsGreatest ((fun d : Fin 2 → ℝ ↦ ∑ r, d r) ''
          freeLunchFeasible X Y Rminus Rplus) val) ∧
        IsFglOptimal Tvrs (fun _ ↦ 1 / 4) (onesVec 2) 0 (onesVec 2) ∧
        ¬ IsStronglyMonotoneEff (Tvrs ∩ (posOrthant 2 ×ˢ posOrthant 2)) (fglMeasure Tvrs) ∧
        ¬ IsStronglyMonotoneEff (Tvrs ∩ (posOrthant 2 ×ˢ posOrthant 2)) (levkoffMeasure Tvrs)) ∧
      ((¬ ∃ theta phi, IsClassicalRgmOptimal Tvrs (X 0) (Y 0) theta phi) ∧
        (∃ theta phi, IsExtMaxRgmOptimal Tvrs (X 0) (Y 0) theta phi ∧
          hadamard theta (X 0) ∈ posOrthant 2 ∧ hadamard theta (X 0) ∈ nonnegNonzero 2) ∧
        3 / 4 < extMaxRgmScore Tvrs (X 0, Y 0) ∧ extMaxRgmScore Tvrs (X 0, Y 0) < 1) ∧
      (0, fun _ ↦ (1 / 2 : ℝ)) ∈ weakEffFrontier Tvrs \ strongEffFrontier Tvrs := by
  refine ⟨witnessX, witnessY, witnessRminus, witnessRplus, ?_⟩
  let P := polyhedralPPS witnessX witnessY witnessRminus witnessRplus
  let Tvrs := vrsTradeOffPPS witnessX witnessY witnessRminus witnessRplus
  have hXY : IsObservedData witnessX witnessY := isObservedData_iff.mpr fun j ↦
    ⟨onesVec_mem_nonnegNonzero 2, mem_nonnegNonzero_iff_exists_pos.mpr ⟨fun r ↦ by
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [witnessY],
      0, by simp [witnessY]⟩⟩
  have hQtr : ((fun _ : Fin 2 ↦ (1 / 4 : ℝ)), (fun _ : Fin 2 ↦ (1 / 4 : ℝ))) ∈
      multiplierSimplex witnessRminus witnessRplus :=
    mem_witness_multiplierSimplex_iff.mpr (by norm_num)
  have hFeas : (multiplierSimplex witnessRminus witnessRplus).Nonempty := ⟨_, hQtr⟩
  have hlb {v u : Fin 2 → ℝ} (hvu : (v, u) ∈ multiplierSimplex witnessRminus witnessRplus) :
      (1 / 24 : ℝ) ≤ v 0 ∧ (1 / 24 : ℝ) ≤ v 1 ∧ (1 / 24 : ℝ) ≤ u 0 ∧ (1 / 24 : ℝ) ≤ u 1 := by
    obtain ⟨hsum, _, _, _, _, hc0, hc1, hc2, hc3, hc4, hc5⟩ :=
      mem_witness_multiplierSimplex_iff.mp hvu
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hv_pos (i : Fin 2) : 0 < optInputWeight witnessRminus witnessRplus i := by
    obtain ⟨⟨v, u⟩, hvu, hval⟩ := (isLeast_optInputWeight hFeas i).1
    have h := hlb hvu; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith
  have hu_pos (r : Fin 2) : 0 < optOutputWeight witnessRminus witnessRplus r := by
    obtain ⟨⟨v, u⟩, hvu, hval⟩ := (isLeast_optOutputWeight hFeas r).1
    have h := hlb hvu; rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> linarith
  have hP := polyhedralPPS_ne_univ_of_multiplierSimplex_nonempty witnessX witnessY hFeas
  have hFront :=
    strongEffFrontier_eq_weakEffFrontier_of_pos_optWeights witnessX witnessY hv_pos hu_pos
  have hFree := witness_freeLunch_mem
  have hLP := (exists_pos_isGreatest_freeLunch_iff witnessX witnessY
    (fun r ↦ ⟨hu_pos r, isLeast_optOutputWeight hFeas r⟩)).mpr
    ⟨onesVec 2, onesVec_mem_nonnegNonzero 2, hFree⟩
  have hMemPos (c : ℝ) (hc : 0 ≤ c) : ((fun _ : Fin 2 ↦ c), onesVec 2) ∈ Tvrs :=
    mem_vrsTradeOffPPS_iff.mpr ⟨mem_polyhedralPPS_of_le (mem_vrsTradeOffPPS_iff.mp hFree).1
      (fun _ ↦ hc) le_rfl, mem_nonnegOrthant_iff.mpr fun _ ↦ hc, onesVec_mem_nonnegNonzero 2⟩
  obtain ⟨_, _, ⟨hNotSmFgl, hNotSmLev, _⟩, _⟩ :=
    fglMeasure_eq_and_levkoffMeasure_eq_of_zero_input_target hP hFront
      (hMemPos (1 / 8) (by norm_num)) (hMemPos (1 / 4) (by norm_num))
      (mem_posOrthant_iff.mpr fun _ ↦ by norm_num) (onesVec_mem_posOrthant 2) (fun _ ↦ by norm_num)
      (fun h ↦ by have h0 := congrFun h 0; norm_num at h0) witness_zero_input_isFglOptimal
  have hDMU0 := hXY.mem_vrsTradeOffPPS witnessRminus witnessRplus 0
  have hDMU1 := hXY.mem_vrsTradeOffPPS witnessRminus witnessRplus 1
  have hY01 : witnessY 0 1 = 0 := by simp [witnessY]
  obtain ⟨theta, phi, hopt⟩ := exists_isExtMaxRgmOptimal hP hFront hDMU0
  have hhad_pos := hadamard_mem_posOrthant
    (hopt.theta_mem_posOrthant_and_pos hP hFront hDMU0).1 (onesVec_mem_posOrthant 2)
  have hscore_gt : 3 / 4 < extMaxRgmScore Tvrs (witnessX 0, witnessY 0) := by
    have hlt := one_sub_inv_dim_lt_extMaxRgmScore hP hFront hDMU0; norm_num at hlt; exact hlt
  have hDMU0_notS : (witnessX 0, witnessY 0) ∉ strongEffFrontier Tvrs := fun hS ↦ by
    refine (mem_strongEffFrontier_iff.mp hS).2 (witnessX 1, witnessY 1)
      (inputOutputLe_iff.mpr ⟨le_rfl, fun r ↦ ?_⟩) (fun heq ↦ ?_) hDMU1
    · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [witnessY]
    · have h1 := congrFun (congrArg Prod.snd heq) 1; simp [witnessY] at h1
  have hscore_lt : extMaxRgmScore Tvrs (witnessX 0, witnessY 0) < 1 :=
    lt_of_le_of_ne (extMaxRgmScore_le_one Tvrs _) fun heq1 ↦
      hDMU0_notS ((hasIndication_iff.mp (hasIndication_extMaxRgmScore hP hFront) _ hDMU0).mp heq1)
  let pWeak : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, fun _ ↦ 1 / 2)
  have hpWeak_le : pWeak.2 ≤ onesVec 2 := fun _ ↦ by dsimp [pWeak]; rw [onesVec_apply]; norm_num
  have hpWeak_mem : pWeak ∈ Tvrs := mem_vrsTradeOffPPS_iff.mpr
    ⟨mem_polyhedralPPS_of_le (mem_vrsTradeOffPPS_iff.mp hFree).1 le_rfl hpWeak_le,
     zero_mem_nonnegOrthant 2,
     mem_nonnegNonzero_iff_exists_pos.mpr ⟨fun _ ↦ by norm_num, 0, by norm_num⟩⟩
  have hpWeak_W : pWeak ∈ weakEffFrontier Tvrs := mem_weakEffFrontier_iff.mpr
    ⟨hpWeak_mem, fun p' hlt hp'T ↦ by
      have hlt0 : p'.1 0 < 0 := by simpa [pWeak] using (inputOutputStrictLt_iff.mp hlt).1 0
      linarith [mem_nonnegOrthant_iff.mp (mem_vrsTradeOffPPS_iff.mp hp'T).2.1 0]⟩
  have hpWeak_notS : pWeak ∉ strongEffFrontier Tvrs := fun hS ↦ by
    refine (mem_strongEffFrontier_iff.mp hS).2 (0, onesVec 2)
      (inputOutputLe_iff.mpr ⟨le_rfl, hpWeak_le⟩) (fun heq ↦ ?_) hFree
    have h0 := congrFun (congrArg Prod.snd heq) 0
    dsimp only [pWeak] at h0; rw [onesVec_apply] at h0; norm_num at h0
  exact ⟨hXY, hY01, hQtr, hv_pos, hu_pos, hP, hFront,
    ⟨hFree, hLP, witness_zero_input_isFglOptimal, hNotSmFgl, hNotSmLev⟩,
    ⟨not_exists_isClassicalRgmOptimal_of_output_zero Tvrs _ _ ⟨1, hY01⟩,
     ⟨theta, phi, hopt, hhad_pos, posOrthant_subset_nonnegNonzero 2 hhad_pos⟩,
     hscore_gt, hscore_lt⟩, ⟨hpWeak_W, hpWeak_notS⟩⟩

/-! ### Counterexample when the polyhedral superset has zero facets ($P = \mathbb{R}^{m+s}$) -/

/-- Counterexample on genuine carriers ($n = 1$, $m = 1$, $s = 1$, $K = 2$) showing why
nonemptiness of `multiplierSimplex` ($P \ne \mathrm{univ}$, i.e., $L \ge 1$ facets) is necessary
even under `IsObservedData X Y` and $\partial^s(P) = \partial^w(P)$: `multiplierSimplex = ∅`,
`polyhedralPPS = Set.univ`, $\partial^s(P) = \partial^w(P) = \emptyset$, $(X_0, Y_0) \in
T_{\mathrm{VRS\text{-}TO}}$ yet $\partial^s(T_{\mathrm{VRS\text{-}TO}}) = \emptyset$,
`IsExtMaxRgmFeasible` is empty at $(X_0, Y_0)$, `extMaxRgmScore` violates `IsStronglyMonotoneEff`,
and the free-lunch objective over `freeLunchFeasible` is unbounded. -/
theorem exists_observedData_polyhedralPPS_eq_univ_strongEffFrontier_empty :
    ∃ (X Y : Fin 1 → Fin 1 → ℝ) (Rminus Rplus : Matrix (Fin 1) (Fin 2) ℝ),
      let P := polyhedralPPS X Y Rminus Rplus; let Tvrs := vrsTradeOffPPS X Y Rminus Rplus
      IsObservedData X Y ∧ multiplierSimplex Rminus Rplus = ∅ ∧ P = Set.univ ∧
      (strongEffFrontier P = weakEffFrontier P ∧ strongEffFrontier P = ∅) ∧
      (X 0, Y 0) ∈ Tvrs ∧ strongEffFrontier Tvrs = ∅ ∧
      (¬ ∃ theta phi, IsExtMaxRgmFeasible Tvrs (X 0) (Y 0) theta phi) ∧
      ¬ IsStronglyMonotoneEff Tvrs (extMaxRgmScore Tvrs) ∧
      ¬ BddAbove ((fun d : Fin 1 → ℝ ↦ ∑ r, d r) '' freeLunchFeasible X Y Rminus Rplus) := by
  let X : Fin 1 → Fin 1 → ℝ := fun _ ↦ onesVec 1
  let Rminus : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ t ↦ if t = 0 then -1 else 0
  let Rplus : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ t ↦ if t = 0 then 0 else 1
  refine ⟨X, X, Rminus, Rplus, ?_⟩
  let Tvrs := vrsTradeOffPPS X X Rminus Rplus
  have hXY : IsObservedData X X :=
    isObservedData_iff.mpr fun _ ↦ ⟨onesVec_mem_nonnegNonzero 1, onesVec_mem_nonnegNonzero 1⟩
  have hMult : multiplierSimplex Rminus Rplus = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro ⟨v, u⟩ hvu
    obtain ⟨hsum, hcol, hv, hu⟩ := mem_multiplierSimplex_iff.mp hvu
    rw [vecMul_sub_vecMul_nonneg_iff] at hcol
    have hc0 := hcol 0; have hc1 := hcol 1
    have hv0 := mem_nonnegOrthant_iff.mp hv 0; have hu0 := mem_nonnegOrthant_iff.mp hu 0
    simp only [dotProduct, Fintype.sum_unique, Fin.default_eq_zero, onesVec_apply, mul_one,
      Rminus, Rplus, Matrix.of_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hsum hc0 hc1
    linarith
  have hP_univ : polyhedralPPS X X Rminus Rplus = Set.univ := by
    by_contra hne
    obtain ⟨_, hvu⟩ :=
      (polyhedralPPS_ne_univ_iff_multiplierSimplex_nonempty X X Rminus Rplus).mp hne
    rw [hMult] at hvu; exact hvu
  have hWeakP : weakEffFrontier (polyhedralPPS X X Rminus Rplus) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro p hp
    refine (mem_weakEffFrontier_iff.mp hp).2 (fun _ ↦ p.1 0 - 1, fun _ ↦ p.2 0 + 1) ?_
      (by simp [hP_univ])
    exact inputOutputStrictLt_iff.mpr ⟨fun i ↦ by rw [Subsingleton.elim i 0]; linarith,
      fun r ↦ by rw [Subsingleton.elim r 0]; linarith⟩
  have hStrongP : strongEffFrontier (polyhedralPPS X X Rminus Rplus) = ∅ :=
    Set.eq_empty_of_subset (hWeakP ▸ strongEffFrontier_subset_weakEffFrontier _) rfl
  have hDMU0 : (X 0, X 0) ∈ Tvrs := hXY.mem_vrsTradeOffPPS Rminus Rplus 0
  have hStrongT : strongEffFrontier Tvrs = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    obtain ⟨hpT, hnd⟩ := mem_strongEffFrontier_iff.mp hp
    obtain ⟨hy_nn, _, _⟩ := mem_nonnegNonzero_iff_exists_pos.mp (mem_vrsTradeOffPPS_iff.mp hpT).2.2
    let p' : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (p.1, fun _ ↦ p.2 0 + 1)
    have hp'T : p' ∈ Tvrs := mem_vrsTradeOffPPS_iff.mpr ⟨by simp [hP_univ],
      (mem_vrsTradeOffPPS_iff.mp hpT).2.1, mem_nonnegNonzero_iff_exists_pos.mpr
        ⟨fun _ ↦ by linarith [hy_nn 0], 0, by linarith [hy_nn 0]⟩⟩
    refine hnd p' (inputOutputLe_iff.mpr ⟨le_rfl, fun r ↦ ?_⟩) (fun heq ↦ ?_) hp'T
    · rw [Subsingleton.elim r 0]; simp [p']
    · have h0 := congrFun (congrArg Prod.snd heq) 0; simp [p'] at h0
  have hNoFeas (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
      ¬ ∃ theta phi, IsExtMaxRgmFeasible Tvrs q.1 q.2 theta phi := fun ⟨_, _, hfeas⟩ ↦ by
    have hmem := hfeas.mem_strongEffFrontier; rw [hStrongT] at hmem; exact hmem
  have hScore0 (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : extMaxRgmScore Tvrs q = 0 := by
    have hemp : {tp : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
        IsExtMaxRgmFeasible Tvrs q.1 q.2 tp.1 tp.2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun tp htp ↦ hNoFeas q ⟨tp.1, tp.2, htp⟩
    rw [extMaxRgmScore_def, hemp, Set.image_empty, Real.sSup_empty]
  have hNotSM : ¬ IsStronglyMonotoneEff Tvrs (extMaxRgmScore Tvrs) := fun hsm ↦ by
    have hp'T : ((fun _ : Fin 1 ↦ (2 : ℝ)), onesVec 1) ∈ Tvrs := mem_vrsTradeOffPPS_iff.mpr
      ⟨by simp [hP_univ], mem_nonnegOrthant_iff.mpr fun _ ↦ by norm_num,
       onesVec_mem_nonnegNonzero 1⟩
    have hgt := isStronglyMonotoneEff_iff.mp hsm (X 0, X 0) hDMU0 _ hp'T
      (inputOutputLe_iff.mpr ⟨fun _ ↦ by simp [X], le_rfl⟩)
      (fun heq ↦ by have h0 := congrFun (congrArg Prod.fst heq) 0; simp [X] at h0)
    rw [hScore0, hScore0] at hgt; exact lt_irrefl 0 hgt
  have hNotBdd : ¬ BddAbove ((fun d : Fin 1 → ℝ ↦ ∑ r, d r) ''
      freeLunchFeasible X X Rminus Rplus) := fun ⟨M, hM⟩ ↦ by
    let d : Fin 1 → ℝ := fun _ ↦ max M 0 + 1
    have hd : d ∈ freeLunchFeasible X X Rminus Rplus := mem_freeLunchFeasible_iff.mpr
      ⟨by simp [hP_univ], mem_nonnegOrthant_iff.mpr fun _ ↦ by dsimp only [d]; positivity⟩
    have hle : ∑ r : Fin 1, d r ≤ M := hM ⟨d, hd, rfl⟩
    simp only [Fintype.sum_unique, d] at hle; linarith [le_max_left M 0]
  exact ⟨hXY, hMult, hP_univ, ⟨hStrongP.trans hWeakP.symm, hStrongP⟩, hDMU0, hStrongT,
    hNoFeas (X 0, X 0), hNotSM, hNotBdd⟩

end Papers.arxiv_2605_05860
