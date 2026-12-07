module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilin Guan, Shuqing Luo, Pingzhi Li,
   Tianlong Chen, Kaidi Xu, "B$^3$-PWL: GPU-Batched Branch-and-Bound for Piecewise-Linear
   Optimization with SOS2 Constraints", arXiv:2608.28988, https://arxiv.org/abs/2608.28988.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Halpern
public import Mathlib.Data.Matrix.Mul

/-!
# Heterogeneous Batched PDHG, Reflected Halpern Scheme, and $\mathrm{B}^2$-SpMV

Formalization of the GPU-batched node-LP solver engine from Guan, Luo, Li, Chen, and Xu,
*$\mathrm{B}^3$-PWL: GPU-Batched Branch-and-Bound for Piecewise-Linear Optimization with SOS2
Constraints* (`arXiv:2608.28988`):

1. **Reduced-space boxed linear programs**: `BoxedLpTask`, `BoxedLpTask.IsFeasible`,
   `BoxedLpTask.objective`, `BoxedLpTask.IsOptimal`, and `witnessBoxedLp`.
2. **Inner PDHG operator, KKT characterization & Chambolle–Pock metric**: `boxProj`, `pdhgPrimal`,
   `pdhgExtrapolate`, `pdhgDual`, `pdhgStep`, `pdhgDual_eq_softThreshold`,
   `isFixedPt_pdhgStep_iff_kkt`, `isOptimal_of_isFixedPt_pdhgStep`, `pdhgChambollePockBilinear`,
   `pdhgStep_firmly_nonexpansive_identity`, `pdhgStep_firmly_nonexpansive_ineq`, and
   `pdhgChambollePockBilinear_posDef`.
3. **Reflected Halpern scheme & heterogeneous batched PDHG**: `reflectedHalpernPdhg`,
   `isFixedPt_relaxedOp_iff`, `reflectedHalpernPdhg_zero`, `reflectedHalpernPdhg_one`,
   `reflectedHalpernPdhg_residual_le`, `RaggedBatch`, `batchedPdhgStep`,
   `isFixedPt_batchedPdhgStep_iff`, `isOptimal_of_isFixedPt_batchedPdhgStep`, and
   `witnessRaggedBatch`.
4. **Ragged SpMV with batched blocking ($\mathrm{B}^2$-SpMV)**: `tileEntry`, `IsNonzeroTile`,
   `BlockedSparseMatrix`, `b2Spmv`, `b2SpmvTranspose`, `b2Spmv_eq_mulVec`,
   `b2SpmvTranspose_eq_mulVec_transpose`, `numPacked_le_total_tiles`, and
   `witnessBlockedSparseMatrix`.

## Source correspondence

Anchored to `sections/method.tex` and `sections/appendix.tex`:
- Section 4.2
- Section 4.3
- Appendix C (Eqs. 9–10)

## Formalization Notes

None.
-/

public section

open MonotoneOperator Optimization
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2608_28988

/-! ### 1. Reduced-Space Boxed Linear Programs -/

section BoxedLp

/-- Presolved, Ruiz-scaled boxed LP relaxation $\min_x c^\top x$ subject to
$\ell_A \le A x \le u_A$ and $\ell_x \le x \le u_x$. -/
@[ext]
structure BoxedLpTask (n m : ℕ) where
  /-- Objective cost vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Presolved, Ruiz-scaled constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Row lower bounds $\ell_A \in \mathbb{R}^m$. -/
  lA : Fin m → ℝ
  /-- Row upper bounds $u_A \in \mathbb{R}^m$. -/
  uA : Fin m → ℝ
  /-- Primal variable lower bounds $\ell_x \in \mathbb{R}^n$. -/
  lx : Fin n → ℝ
  /-- Primal variable upper bounds $u_x \in \mathbb{R}^n$. -/
  ux : Fin n → ℝ
  /-- Feasibility compatibility $\ell_A \le u_A$ for row bounds. -/
  hlA : ∀ i, lA i ≤ uA i
  /-- Feasibility compatibility $\ell_x \le u_x$ for variable bounds. -/
  hlx : ∀ j, lx j ≤ ux j

/-- Primal feasibility of $x \in \mathbb{R}^n$ for `T : BoxedLpTask n m`. -/
@[expose] def BoxedLpTask.IsFeasible {n m : ℕ} (T : BoxedLpTask n m) (x : Fin n → ℝ) : Prop :=
  (∀ i, T.lA i ≤ (T.A *ᵥ x) i ∧ (T.A *ᵥ x) i ≤ T.uA i) ∧ (∀ j, T.lx j ≤ x j ∧ x j ≤ T.ux j)
theorem BoxedLpTask.isFeasible_def {n m : ℕ} (T : BoxedLpTask n m) (x : Fin n → ℝ) :
    T.IsFeasible x = ((∀ i, T.lA i ≤ (T.A *ᵥ x) i ∧ (T.A *ᵥ x) i ≤ T.uA i) ∧
      (∀ j, T.lx j ≤ x j ∧ x j ≤ T.ux j)) := rfl
@[grind =] theorem BoxedLpTask.isFeasible_iff {n m : ℕ} (T : BoxedLpTask n m)
    (x : Fin n → ℝ) : T.IsFeasible x ↔ (∀ i, T.lA i ≤ (T.A *ᵥ x) i ∧ (T.A *ᵥ x) i ≤ T.uA i) ∧
      (∀ j, T.lx j ≤ x j ∧ x j ≤ T.ux j) := by rfl

/-- Linear objective value $c^\top x$ of `T : BoxedLpTask n m` at $x$. -/
@[expose] def BoxedLpTask.objective {n m : ℕ} (T : BoxedLpTask n m) (x : Fin n → ℝ) : ℝ :=
  dotProduct T.c x
theorem BoxedLpTask.objective_def {n m : ℕ} (T : BoxedLpTask n m) (x : Fin n → ℝ) :
    T.objective x = dotProduct T.c x := rfl
@[simp, grind =] theorem BoxedLpTask.objective_apply {n m : ℕ} (T : BoxedLpTask n m)
    (x : Fin n → ℝ) : T.objective x = dotProduct T.c x := rfl

/-- Primal optimality of $x \in \mathbb{R}^n$ for `T : BoxedLpTask n m`. -/
@[expose] def BoxedLpTask.IsOptimal {n m : ℕ} (T : BoxedLpTask n m) (x : Fin n → ℝ) : Prop :=
  T.IsFeasible x ∧ ∀ x', T.IsFeasible x' → T.objective x ≤ T.objective x'
theorem BoxedLpTask.isOptimal_def {n m : ℕ} (T : BoxedLpTask n m) (x : Fin n → ℝ) : T.IsOptimal x =
    (T.IsFeasible x ∧ ∀ x', T.IsFeasible x' → T.objective x ≤ T.objective x') := rfl
@[grind =] theorem BoxedLpTask.isOptimal_iff {n m : ℕ} (T : BoxedLpTask n m)
    (x : Fin n → ℝ) : T.IsOptimal x ↔
      T.IsFeasible x ∧ ∀ x', T.IsFeasible x' → T.objective x ≤ T.objective x' := by rfl

end BoxedLp

/-! ### 2. Inner PDHG Operator, KKT Optimality, and Chambolle–Pock Metric -/

section InnerPdhg

/-- Coordinatewise Euclidean projection onto the box $[\ell, u] \subseteq \mathbb{R}^k$. -/
@[expose] def boxProj {k : ℕ} (l u v : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ max (l i) (min (v i) (u i))
theorem boxProj_def {k : ℕ} (l u v : Fin k → ℝ) :
    boxProj l u v = fun i ↦ max (l i) (min (v i) (u i)) := rfl
@[simp, grind =] theorem boxProj_apply {k : ℕ} (l u v : Fin k → ℝ) (i : Fin k) :
    boxProj l u v i = max (l i) (min (v i) (u i)) := rfl

private lemma scalar_boxProj_variational {a b v w : ℝ} (hab : a ≤ b) (haw : a ≤ w) (hwb : w ≤ b) :
    0 ≤ (max a (min v b) - v) * (w - max a (min v b)) := by
  rcases le_total v a with hva | hav
  · rw [min_eq_left (hva.trans hab), max_eq_left hva]; nlinarith
  · rcases le_total v b with hvb | hbv
    · rw [min_eq_left hvb, max_eq_right hav]; ring_nf; exact le_rfl
    · rw [min_eq_right hbv, max_eq_right hab]; nlinarith

private lemma scalar_boxProj_neg {a b v : ℝ} (hab : a ≤ b) :
    max (-b) (min v (-a)) = - max a (min (-v) b) := by
  rcases le_total v (-b) with hvb | hbv
  · rw [min_eq_left (hvb.trans (neg_le_neg hab)), max_eq_left hvb,
      min_eq_right (le_neg_of_le_neg hvb), max_eq_right hab]
  · rcases le_total v (-a) with hva | hav
    · rw [min_eq_left hva, max_eq_right hbv, min_eq_left (neg_le_of_neg_le hbv),
        max_eq_right (le_neg_of_le_neg hva), neg_neg]
    · rw [min_eq_right hav, max_eq_right (neg_le_neg hab),
        min_eq_left ((neg_le_of_neg_le hav).trans hab), max_eq_left (neg_le_of_neg_le hav)]

private lemma scalar_pdhg_softThreshold {l u r : ℝ} (hlu : l ≤ u) :
    r - max (-u) (min r (-l)) = max (r + l) 0 + min (r + u) 0 := by
  rw [scalar_boxProj_neg hlu]
  rcases le_total (-r) l with hrl | hlr
  · rw [min_eq_left (hrl.trans hlu), max_eq_left hrl, max_eq_left (by linarith),
      min_eq_right (by linarith)]; ring
  · rcases le_total (-r) u with hru | hur
    · rw [min_eq_left hru, max_eq_right hlr, max_eq_right (by linarith),
        min_eq_right (by linarith)]; ring
    · rw [min_eq_right hur, max_eq_right hlu, max_eq_right (by linarith),
        min_eq_left (by linarith)]; ring

/-- Coordinatewise bounds for `boxProj l u v` when `l ≤ u`. -/
theorem boxProj_mem {k : ℕ} {l u : Fin k → ℝ} (hlu : ∀ i, l i ≤ u i) (v : Fin k → ℝ) (i : Fin k) :
    l i ≤ boxProj l u v i ∧ boxProj l u v i ≤ u i :=
  ⟨le_max_left _ _, max_le (hlu i) (min_le_right _ _)⟩

/-- Variational inequality characterizing `boxProj l u v`. -/
theorem dotProduct_boxProj_sub_nonneg {k : ℕ} {l u : Fin k → ℝ} (hlu : ∀ i, l i ≤ u i)
    (v : Fin k → ℝ) {w : Fin k → ℝ} (hw : ∀ i, l i ≤ w i ∧ w i ≤ u i) :
    0 ≤ dotProduct (boxProj l u v - v) (w - boxProj l u v) :=
  Finset.sum_nonneg fun i _ ↦ scalar_boxProj_variational (hlu i) (hw i).1 (hw i).2

/-- Firm nonexpansiveness of `boxProj l u` in the Euclidean inner product when `l ≤ u`. -/
theorem dotProduct_boxProj_firmly_nonexpansive {k : ℕ} {l u : Fin k → ℝ} (hlu : ∀ i, l i ≤ u i)
    (v₁ v₂ : Fin k → ℝ) :
    0 ≤ dotProduct (boxProj l u v₁ - boxProj l u v₂)
      ((v₁ - v₂) - (boxProj l u v₁ - boxProj l u v₂)) := by
  have h1 := dotProduct_boxProj_sub_nonneg hlu v₁ (boxProj_mem hlu v₂)
  have h2 := dotProduct_boxProj_sub_nonneg hlu v₂ (boxProj_mem hlu v₁)
  have hsum : dotProduct (boxProj l u v₁ - boxProj l u v₂)
      ((v₁ - v₂) - (boxProj l u v₁ - boxProj l u v₂)) =
      dotProduct (boxProj l u v₁ - v₁) (boxProj l u v₂ - boxProj l u v₁) +
      dotProduct (boxProj l u v₂ - v₂) (boxProj l u v₁ - boxProj l u v₂) := by
    simp only [dotProduct, Pi.sub_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Reflection symmetry $\Pi_{[-u, -l]}(v) = -\Pi_{[l, u]}(-v)$ for $l \le u$. -/
theorem boxProj_neg_eq {k : ℕ} {l u : Fin k → ℝ} (hlu : ∀ i, l i ≤ u i) (v : Fin k → ℝ) :
    boxProj (-u) (-l) v = - boxProj l u (-v) := by
  ext i; simp only [boxProj_apply, Pi.neg_apply]; exact scalar_boxProj_neg (hlu i)

private lemma boxProj_sub_smul_eq_self_iff {k : ℕ} {l u : Fin k → ℝ} (hlu : ∀ i, l i ≤ u i)
    {τ : ℝ} (hτ : 0 < τ) (x g : Fin k → ℝ) :
    boxProj l u (x - τ • g) = x ↔ (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧
      (∀ x', (∀ i, l i ≤ x' i ∧ x' i ≤ u i) → 0 ≤ dotProduct g (x' - x)) := by
  constructor
  · intro hp; refine ⟨fun i ↦ hp ▸ boxProj_mem hlu (x - τ • g) i, fun x' hx' ↦ ?_⟩
    have hvar := dotProduct_boxProj_sub_nonneg hlu (x - τ • g) hx'
    rw [hp, sub_sub_cancel, show dotProduct (τ • g) (x' - x) = τ * dotProduct g (x' - x) by
      simp [dotProduct, Finset.mul_sum, mul_assoc]] at hvar
    exact nonneg_of_mul_nonneg_right hvar hτ
  · rintro ⟨hx, hopt⟩; set p := boxProj l u (x - τ • g)
    have hvar := dotProduct_boxProj_sub_nonneg hlu (x - τ • g) hx
    have hg := hopt p (boxProj_mem hlu (x - τ • g))
    have hsq : dotProduct (p - x) (p - x) =
        - dotProduct (p - (x - τ • g)) (x - p) - τ * dotProduct g (p - x) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnonpos : dotProduct (p - x) (p - x) ≤ 0 := by nlinarith [mul_nonneg hτ.le hg]
    ext i
    have hterm : (p i - x i) ^ 2 ≤ dotProduct (p - x) (p - x) := by
      simpa [dotProduct, sq] using Finset.single_le_sum
        (fun j (_ : j ∈ Finset.univ) ↦ mul_self_nonneg (p j - x j)) (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hterm.trans hnonpos) (sq_nonneg _)))

/-- Primal projected gradient step $x^+ = \Pi_{[\ell_x, u_x]}(x - \tau(c - A^\top y))$. -/
@[expose] def pdhgPrimal {n m : ℕ} (T : BoxedLpTask n m) (τ : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Fin n → ℝ := boxProj T.lx T.ux (x - τ • (T.c - T.Aᵀ *ᵥ y))
theorem pdhgPrimal_def {n m : ℕ} (T : BoxedLpTask n m) (τ : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    pdhgPrimal T τ x y = boxProj T.lx T.ux (x - τ • (T.c - T.Aᵀ *ᵥ y)) := rfl
@[simp, grind =] theorem pdhgPrimal_apply {n m : ℕ} (T : BoxedLpTask n m) (τ : ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) : pdhgPrimal T τ x y = boxProj T.lx T.ux (x - τ • (T.c - T.Aᵀ *ᵥ y)) := rfl

/-- Primal over-relaxation step $\bar{x} = 2 x^+ - x$. -/
@[expose] def pdhgExtrapolate {n : ℕ} (x xNext : Fin n → ℝ) : Fin n → ℝ := (2 : ℝ) • xNext - x
theorem pdhgExtrapolate_def {n : ℕ} (x xNext : Fin n → ℝ) :
    pdhgExtrapolate x xNext = (2 : ℝ) • xNext - x := rfl
@[simp, grind =] theorem pdhgExtrapolate_apply {n : ℕ} (x xNext : Fin n → ℝ) :
    pdhgExtrapolate x xNext = (2 : ℝ) • xNext - x := rfl

/-- Dual Moreau-proximal update
$y^+ = y - \sigma A \bar{x} - \sigma \Pi_{[-u_A, -\ell_A]}(\sigma^{-1} y - A \bar{x})$. -/
@[expose] noncomputable def pdhgDual {n m : ℕ} (T : BoxedLpTask n m) (σ : ℝ) (xBar : Fin n → ℝ)
    (y : Fin m → ℝ) : Fin m → ℝ :=
  y - σ • (T.A *ᵥ xBar) - σ • boxProj (-T.uA) (-T.lA) (σ⁻¹ • y - T.A *ᵥ xBar)
theorem pdhgDual_def {n m : ℕ} (T : BoxedLpTask n m) (σ : ℝ) (xBar : Fin n → ℝ) (y : Fin m → ℝ) :
    pdhgDual T σ xBar y =
      y - σ • (T.A *ᵥ xBar) - σ • boxProj (-T.uA) (-T.lA) (σ⁻¹ • y - T.A *ᵥ xBar) := rfl
@[simp, grind =] theorem pdhgDual_apply {n m : ℕ} (T : BoxedLpTask n m) (σ : ℝ) (xBar : Fin n → ℝ)
    (y : Fin m → ℝ) : pdhgDual T σ xBar y =
      y - σ • (T.A *ᵥ xBar) - σ • boxProj (-T.uA) (-T.lA) (σ⁻¹ • y - T.A *ᵥ xBar) := rfl

/-- Single inner PDHG step on `(x, y)` with base stepsize $\eta$ and primal weight $\omega$. -/
@[expose] noncomputable def pdhgStep {n m : ℕ} (T : BoxedLpTask n m) (η ω : ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) :=
  let x' := pdhgPrimal T (η / ω) z.1 z.2; (x', pdhgDual T (η * ω) (pdhgExtrapolate z.1 x') z.2)
theorem pdhgStep_def {n m : ℕ} (T : BoxedLpTask n m) (η ω : ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    pdhgStep T η ω z = let x' := pdhgPrimal T (η / ω) z.1 z.2
      (x', pdhgDual T (η * ω) (pdhgExtrapolate z.1 x') z.2) := rfl
@[simp, grind =] theorem pdhgStep_apply {n m : ℕ} (T : BoxedLpTask n m) (η ω : ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : pdhgStep T η ω z = (pdhgPrimal T (η / ω) z.1 z.2,
      pdhgDual T (η * ω) (pdhgExtrapolate z.1 (pdhgPrimal T (η / ω) z.1 z.2)) z.2) := rfl

/-- Soft-thresholding representation of `pdhgDual` for $\sigma > 0$. -/
theorem pdhgDual_eq_softThreshold {n m : ℕ} (T : BoxedLpTask n m) {σ : ℝ} (hσ : 0 < σ)
    (xBar : Fin n → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    pdhgDual T σ xBar y i =
      σ * (max (σ⁻¹ * y i - (T.A *ᵥ xBar) i + T.lA i) 0 +
        min (σ⁻¹ * y i - (T.A *ᵥ xBar) i + T.uA i) 0) := by
  simp only [pdhgDual_apply, boxProj_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  have hy : y i = σ * (σ⁻¹ * y i) := by field_simp [hσ.ne']
  rw [← scalar_pdhg_softThreshold (T.hlA i)]; nth_rw 1 [hy]; ring

private lemma pdhgDual_eq_self_iff {n m : ℕ} (T : BoxedLpTask n m) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    pdhgDual T σ x y = y ↔
      (∀ i, T.lA i ≤ (T.A *ᵥ x) i ∧ (T.A *ᵥ x) i ≤ T.uA i) ∧
        (∀ s, (∀ i, T.lA i ≤ s i ∧ s i ≤ T.uA i) → 0 ≤ dotProduct y (s - T.A *ᵥ x)) := by
  have h1 : pdhgDual T σ x y = y ↔ boxProj T.lA T.uA (T.A *ᵥ x - σ⁻¹ • y) = T.A *ᵥ x := by
    rw [pdhgDual_apply, boxProj_neg_eq T.hlA, smul_neg, sub_neg_eq_add,
      show -(σ⁻¹ • y - T.A *ᵥ x) = T.A *ᵥ x - σ⁻¹ • y by abel]
    constructor
    · intro h
      have h0 : σ • (boxProj T.lA T.uA (T.A *ᵥ x - σ⁻¹ • y) - T.A *ᵥ x) = 0 := by
        ext i; have hi := congr_fun h i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linarith
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hσ.ne')
    · intro h; ext i; have hi := congr_fun h i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hi]; ring
  rw [h1]; exact boxProj_sub_smul_eq_self_iff T.hlA (inv_pos.mpr hσ) (T.A *ᵥ x) y

/-- KKT optimality characterization of PDHG fixed points for $\eta > 0$ and $\omega > 0$. -/
theorem isFixedPt_pdhgStep_iff_kkt {n m : ℕ} (T : BoxedLpTask n m) {η ω : ℝ}
    (hη : 0 < η) (hω : 0 < ω) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Function.IsFixedPt (pdhgStep T η ω) (x, y) ↔
      T.IsFeasible x ∧
        (∀ x', (∀ j, T.lx j ≤ x' j ∧ x' j ≤ T.ux j) → dotProduct (T.c - T.Aᵀ *ᵥ y) (x' - x) ≥ 0) ∧
        (∀ s, (∀ i, T.lA i ≤ s i ∧ s i ≤ T.uA i) → dotProduct y (s - T.A *ᵥ x) ≥ 0) := by
  rw [Function.IsFixedPt, pdhgStep_apply, Prod.mk.injEq]
  have hτ : 0 < η / ω := div_pos hη hω; have hσ : 0 < η * ω := mul_pos hη hω
  constructor
  · rintro ⟨hx, hy⟩; have hx' : pdhgPrimal T (η / ω) x y = x := hx
    rw [hx', pdhgExtrapolate_apply, two_smul, add_sub_cancel_right] at hy
    obtain ⟨hbox, hkkt_x⟩ := (boxProj_sub_smul_eq_self_iff T.hlx hτ x (T.c - T.Aᵀ *ᵥ y)).mp hx'
    obtain ⟨hrow, hkkt_y⟩ := (pdhgDual_eq_self_iff T hσ x y).mp hy
    exact ⟨⟨hrow, hbox⟩, hkkt_x, hkkt_y⟩
  · rintro ⟨⟨hrow, hbox⟩, hkkt_x, hkkt_y⟩
    have hx' : pdhgPrimal T (η / ω) x y = x :=
      (boxProj_sub_smul_eq_self_iff T.hlx hτ x (T.c - T.Aᵀ *ᵥ y)).mpr ⟨hbox, hkkt_x⟩
    refine ⟨hx', ?_⟩; rw [hx', pdhgExtrapolate_apply, two_smul, add_sub_cancel_right]
    exact (pdhgDual_eq_self_iff T hσ x y).mpr ⟨hrow, hkkt_y⟩

/-- Every primal iterate $x$ at a fixed point $(x, y)$ of `pdhgStep T η ω` ($\eta, \omega > 0$) is
globally optimal for `T`. -/
theorem isOptimal_of_isFixedPt_pdhgStep {n m : ℕ} (T : BoxedLpTask n m) {η ω : ℝ}
    (hη : 0 < η) (hω : 0 < ω) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hz : Function.IsFixedPt (pdhgStep T η ω) (x, y)) : T.IsOptimal x := by
  obtain ⟨hfeas, hkkt_x, hkkt_y⟩ := (isFixedPt_pdhgStep_iff_kkt T hη hω x y).mp hz
  refine ⟨hfeas, fun x' hx' ↦ ?_⟩
  have hadj : dotProduct (T.Aᵀ *ᵥ y) (x' - x) = dotProduct y (T.A *ᵥ x' - T.A *ᵥ x) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub]
  have hobj : 0 ≤ T.objective x' - T.objective x := by
    have hsplit : T.objective x' - T.objective x =
        dotProduct (T.c - T.Aᵀ *ᵥ y) (x' - x) + dotProduct (T.Aᵀ *ᵥ y) (x' - x) := by
      simp only [BoxedLpTask.objective_apply, dotProduct, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hadj]; exact add_nonneg (hkkt_x x' hx'.2) (hkkt_y (T.A *ᵥ x') hx'.1)
  linarith

/-- Symmetric Chambolle–Pock primal-dual bilinear form on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
@[expose] noncomputable def pdhgChambollePockBilinear {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (η ω : ℝ) (z₁ z₂ : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  (ω / η) * dotProduct z₁.1 z₂.1 + (1 / (η * ω)) * dotProduct z₁.2 z₂.2 +
    dotProduct (A *ᵥ z₁.1) z₂.2 + dotProduct z₁.2 (A *ᵥ z₂.1)
theorem pdhgChambollePockBilinear_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η ω : ℝ)
    (z₁ z₂ : (Fin n → ℝ) × (Fin m → ℝ)) : pdhgChambollePockBilinear A η ω z₁ z₂ =
      (ω / η) * dotProduct z₁.1 z₂.1 + (1 / (η * ω)) * dotProduct z₁.2 z₂.2 +
        dotProduct (A *ᵥ z₁.1) z₂.2 + dotProduct z₁.2 (A *ᵥ z₂.1) := rfl
@[simp, grind =] theorem pdhgChambollePockBilinear_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (η ω : ℝ) (z₁ z₂ : (Fin n → ℝ) × (Fin m → ℝ)) : pdhgChambollePockBilinear A η ω z₁ z₂ =
      (ω / η) * dotProduct z₁.1 z₂.1 + (1 / (η * ω)) * dotProduct z₁.2 z₂.2 +
        dotProduct (A *ᵥ z₁.1) z₂.2 + dotProduct z₁.2 (A *ᵥ z₂.1) := rfl

theorem pdhgChambollePockBilinear_symm {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η ω : ℝ)
    (z₁ z₂ : (Fin n → ℝ) × (Fin m → ℝ)) :
    pdhgChambollePockBilinear A η ω z₁ z₂ = pdhgChambollePockBilinear A η ω z₂ z₁ := by
  simp only [pdhgChambollePockBilinear_apply, dotProduct_comm z₁.1 z₂.1, dotProduct_comm z₁.2 z₂.2,
    dotProduct_comm (A *ᵥ z₁.1) z₂.2, dotProduct_comm z₁.2 (A *ᵥ z₂.1)]; ring

private lemma pdhgChambollePockBilinear_cross {n m : ℕ} (T : BoxedLpTask n m)
    {η ω : ℝ} (hη : η ≠ 0) (hω : ω ≠ 0) (z₁ z₂ : (Fin n → ℝ) × (Fin m → ℝ)) :
    let z₁' := pdhgStep T η ω z₁; let z₂' := pdhgStep T η ω z₂
    let v₁ := z₁.1 - (η / ω) • (T.c - T.Aᵀ *ᵥ z₁.2)
    let v₂ := z₂.1 - (η / ω) • (T.c - T.Aᵀ *ᵥ z₂.2)
    let u₁ := (η * ω)⁻¹ • z₁.2 - T.A *ᵥ pdhgExtrapolate z₁.1 z₁'.1
    let u₂ := (η * ω)⁻¹ • z₂.2 - T.A *ᵥ pdhgExtrapolate z₂.1 z₂'.1
    pdhgChambollePockBilinear T.A η ω (z₁' - z₂') ((z₁ - z₁') - (z₂ - z₂')) =
      (ω / η) * dotProduct (z₁'.1 - z₂'.1) ((v₁ - v₂) - (z₁'.1 - z₂'.1)) +
        (η * ω) * dotProduct (boxProj (-T.uA) (-T.lA) u₁ - boxProj (-T.uA) (-T.lA) u₂)
          ((u₁ - u₂) - (boxProj (-T.uA) (-T.lA) u₁ - boxProj (-T.uA) (-T.lA) u₂)) := by
  intro z₁' z₂' v₁ v₂ u₁ u₂; have hηω : η * ω ≠ 0 := mul_ne_zero hη hω
  set q₁ := boxProj (-T.uA) (-T.lA) u₁; set q₂ := boxProj (-T.uA) (-T.lA) u₂
  have hq_eq : ∀ z : (Fin n → ℝ) × (Fin m → ℝ),
      let z' := pdhgStep T η ω z; let u := (η * ω)⁻¹ • z.2 - T.A *ᵥ pdhgExtrapolate z.1 z'.1
      boxProj (-T.uA) (-T.lA) u = (η * ω)⁻¹ • (z.2 - z'.2) - T.A *ᵥ pdhgExtrapolate z.1 z'.1 := by
    intro z z' u; ext i
    have hi : z'.2 i = z.2 i - (η * ω) * (T.A *ᵥ pdhgExtrapolate z.1 z'.1) i -
        (η * ω) * boxProj (-T.uA) (-T.lA) u i := rfl
    simpa only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      (show (η * ω)⁻¹ * (z.2 i - z'.2 i) - (T.A *ᵥ pdhgExtrapolate z.1 z'.1) i =
        boxProj (-T.uA) (-T.lA) u i by rw [hi]; field_simp [hηω]; ring).symm
  have hq₁ := hq_eq z₁; have hq₂ := hq_eq z₂
  have hprimal : (ω / η) * dotProduct (z₁'.1 - z₂'.1) ((v₁ - v₂) - (z₁'.1 - z₂'.1)) =
      (ω / η) * dotProduct (z₁'.1 - z₂'.1) ((z₁.1 - z₁'.1) - (z₂.1 - z₂'.1)) +
        dotProduct (T.A *ᵥ (z₁'.1 - z₂'.1)) (z₁.2 - z₂.2) := by
    have hadj : dotProduct (z₁'.1 - z₂'.1) (T.Aᵀ *ᵥ (z₁.2 - z₂.2)) =
        dotProduct (T.A *ᵥ (z₁'.1 - z₂'.1)) (z₁.2 - z₂.2) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hv : (v₁ - v₂) - (z₁'.1 - z₂'.1) =
        ((z₁.1 - z₁'.1) - (z₂.1 - z₂'.1)) + (η / ω) • (T.Aᵀ *ᵥ (z₁.2 - z₂.2)) := by
      rw [Matrix.mulVec_sub]; ext j; simp only [v₁, v₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [hv, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add, ← mul_assoc,
      show (ω / η) * (η / ω) = 1 by field_simp [hη, hω], one_mul, hadj]
  have hdual : (η * ω) * dotProduct (q₁ - q₂) ((u₁ - u₂) - (q₁ - q₂)) =
      (1 / (η * ω)) * dotProduct (z₁'.2 - z₂'.2) ((z₁.2 - z₁'.2) - (z₂.2 - z₂'.2)) -
        dotProduct (T.A *ᵥ (pdhgExtrapolate z₁.1 z₁'.1 - pdhgExtrapolate z₂.1 z₂'.1))
          (z₁'.2 - z₂'.2) := by
    have huq : (u₁ - u₂) - (q₁ - q₂) = (η * ω)⁻¹ • (z₁'.2 - z₂'.2) := by
      change (u₁ - u₂) - (boxProj (-T.uA) (-T.lA) u₁ - boxProj (-T.uA) (-T.lA) u₂) = _
      rw [hq₁, hq₂]; ext i; simp only [u₁, u₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hqsub : q₁ - q₂ = (η * ω)⁻¹ • ((z₁.2 - z₁'.2) - (z₂.2 - z₂'.2)) -
        T.A *ᵥ (pdhgExtrapolate z₁.1 z₁'.1 - pdhgExtrapolate z₂.1 z₂'.1) := by
      change boxProj (-T.uA) (-T.lA) u₁ - boxProj (-T.uA) (-T.lA) u₂ = _
      rw [hq₁, hq₂, Matrix.mulVec_sub]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [huq, hqsub, sub_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hηω, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hηω, one_mul, dotProduct_comm _ (z₁'.2 - z₂'.2), one_div]
  rw [hprimal, hdual]
  have hmul1 : T.A *ᵥ ((z₁.1 - z₁'.1) - (z₂.1 - z₂'.1)) =
      T.A *ᵥ (z₁.1 - z₂.1) - T.A *ᵥ (z₁'.1 - z₂'.1) := by rw [← Matrix.mulVec_sub]; congr 1; abel
  have hmul2 : T.A *ᵥ (pdhgExtrapolate z₁.1 z₁'.1 - pdhgExtrapolate z₂.1 z₂'.1) =
      (2 : ℝ) • (T.A *ᵥ (z₁'.1 - z₂'.1)) - T.A *ᵥ (z₁.1 - z₂.1) := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; congr 1
    ext j; simp only [pdhgExtrapolate_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [pdhgChambollePockBilinear_apply, Prod.fst_sub, Prod.snd_sub, hmul1, hmul2,
    dotProduct_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (z₁'.2 - z₂'.2) (T.A *ᵥ (z₁.1 - z₂.1)),
    dotProduct_comm (z₁'.2 - z₂'.2) (T.A *ᵥ (z₁'.1 - z₂'.1))]; ring

/-- Exact Chambolle–Pock primal-dual energy identity for `pdhgStep T η ω`. -/
theorem pdhgStep_firmly_nonexpansive_identity {n m : ℕ} (T : BoxedLpTask n m)
    {η ω : ℝ} (hη : η ≠ 0) (hω : ω ≠ 0) (z₁ z₂ : (Fin n → ℝ) × (Fin m → ℝ)) :
    let z₁' := pdhgStep T η ω z₁; let z₂' := pdhgStep T η ω z₂
    let v₁ := z₁.1 - (η / ω) • (T.c - T.Aᵀ *ᵥ z₁.2); let v₂ := z₂.1 - (η / ω) • (T.c - T.Aᵀ *ᵥ z₂.2)
    let u₁ := (η * ω)⁻¹ • z₁.2 - T.A *ᵥ pdhgExtrapolate z₁.1 z₁'.1
    let u₂ := (η * ω)⁻¹ • z₂.2 - T.A *ᵥ pdhgExtrapolate z₂.1 z₂'.1
    pdhgChambollePockBilinear T.A η ω (z₁ - z₂) (z₁ - z₂) -
      pdhgChambollePockBilinear T.A η ω (z₁' - z₂') (z₁' - z₂') =
    pdhgChambollePockBilinear T.A η ω ((z₁ - z₁') - (z₂ - z₂')) ((z₁ - z₁') - (z₂ - z₂')) +
      2 * ((ω / η) * dotProduct (z₁'.1 - z₂'.1) ((v₁ - v₂) - (z₁'.1 - z₂'.1)) +
        (η * ω) * dotProduct (boxProj (-T.uA) (-T.lA) u₁ - boxProj (-T.uA) (-T.lA) u₂)
          ((u₁ - u₂) - (boxProj (-T.uA) (-T.lA) u₁ - boxProj (-T.uA) (-T.lA) u₂))) := by
  intro z₁' z₂' v₁ v₂ u₁ u₂; rw [← pdhgChambollePockBilinear_cross T hη hω z₁ z₂]
  set a := z₁' - z₂'; set b := (z₁ - z₁') - (z₂ - z₂')
  rw [show z₁ - z₂ = a + b by dsimp only [a, b]; abel]
  have hA : T.A *ᵥ (a.1 + b.1) = T.A *ᵥ a.1 + T.A *ᵥ b.1 := Matrix.mulVec_add T.A a.1 b.1
  simp only [pdhgChambollePockBilinear_apply, Prod.fst_add, Prod.snd_add, hA, dotProduct_add,
    add_dotProduct, dotProduct_comm b.1 a.1, dotProduct_comm b.2 a.2,
    dotProduct_comm (T.A *ᵥ b.1) a.2, dotProduct_comm b.2 (T.A *ᵥ a.1)]; ring

/-- Chambolle–Pock firm nonexpansiveness inequality for `pdhgStep T η ω` ($\eta, \omega > 0$). -/
theorem pdhgStep_firmly_nonexpansive_ineq {n m : ℕ} (T : BoxedLpTask n m)
    {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) (z₁ z₂ : (Fin n → ℝ) × (Fin m → ℝ)) :
    let z₁' := pdhgStep T η ω z₁; let z₂' := pdhgStep T η ω z₂
    pdhgChambollePockBilinear T.A η ω (z₁' - z₂') (z₁' - z₂') ≤
      pdhgChambollePockBilinear T.A η ω (z₁' - z₂') (z₁ - z₂) := by
  intro z₁' z₂'
  set v₁ := z₁.1 - (η / ω) • (T.c - T.Aᵀ *ᵥ z₁.2); set v₂ := z₂.1 - (η / ω) • (T.c - T.Aᵀ *ᵥ z₂.2)
  set u₁ := (η * ω)⁻¹ • z₁.2 - T.A *ᵥ pdhgExtrapolate z₁.1 z₁'.1
  set u₂ := (η * ω)⁻¹ • z₂.2 - T.A *ᵥ pdhgExtrapolate z₂.1 z₂'.1
  have hnonneg : 0 ≤ pdhgChambollePockBilinear T.A η ω (z₁' - z₂') ((z₁ - z₁') - (z₂ - z₂')) := by
    rw [pdhgChambollePockBilinear_cross T hη.ne' hω.ne' z₁ z₂]
    exact add_nonneg
      (mul_nonneg (div_pos hω hη).le (dotProduct_boxProj_firmly_nonexpansive T.hlx v₁ v₂))
      (mul_nonneg (mul_pos hη hω).le
        (dotProduct_boxProj_firmly_nonexpansive (fun i ↦ neg_le_neg (T.hlA i)) u₁ u₂))
  have hsub : pdhgChambollePockBilinear T.A η ω (z₁' - z₂') ((z₁ - z₁') - (z₂ - z₂')) =
      pdhgChambollePockBilinear T.A η ω (z₁' - z₂') (z₁ - z₂) -
        pdhgChambollePockBilinear T.A η ω (z₁' - z₂') (z₁' - z₂') := by
    rw [show (z₁ - z₁') - (z₂ - z₂') = (z₁ - z₂) - (z₁' - z₂') by abel]
    simp only [pdhgChambollePockBilinear_apply, Prod.fst_sub, Prod.snd_sub, Matrix.mulVec_sub,
      dotProduct_sub, sub_dotProduct]; ring
  linarith

private lemma dotProduct_mulVec_sq_le_frobenius {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (dotProduct (A *ᵥ x) y) ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * dotProduct x x * dotProduct y y := by
  have hcs1 : (dotProduct (A *ᵥ x) y) ^ 2 ≤ dotProduct (A *ᵥ x) (A *ᵥ x) * dotProduct y y := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A *ᵥ x) y
  have hcs2 : dotProduct (A *ᵥ x) (A *ᵥ x) ≤
      (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * dotProduct x x := by
    simp only [dotProduct, ← sq]; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [Matrix.mulVec, dotProduct, ← sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
  exact hcs1.trans
    (mul_le_mul_of_nonneg_right hcs2 (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)))

/-- Positive definiteness and spectral conditioning of `pdhgChambollePockBilinear A η ω` whenever
$\eta > 0$, $\omega > 0$, and $\eta^2 \|A\|_F^2 < 1$. -/
theorem pdhgChambollePockBilinear_posDef {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω)
    (hstep : η ^ 2 * (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) < 1) :
    ∃ lMin lMax : ℝ, 0 < lMin ∧ lMin ≤ lMax ∧
      ∀ z : (Fin n → ℝ) × (Fin m → ℝ),
        lMin * (dotProduct z.1 z.1 + dotProduct z.2 z.2) ≤ pdhgChambollePockBilinear A η ω z z ∧
        pdhgChambollePockBilinear A η ω z z ≤ lMax * (dotProduct z.1 z.1 + dotProduct z.2 z.2) := by
  set F : ℝ := ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
  have hηF : 0 ≤ η ^ 2 * F := mul_nonneg (sq_nonneg η) hF
  set θ : ℝ := (1 + η ^ 2 * F) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  have hF_lt : η ^ 2 * F < θ := by dsimp only [θ]; linarith
  let lMin : ℝ := min ((1 - θ) * (ω / η)) ((θ - η ^ 2 * F) / (θ * η * ω))
  let lMax : ℝ := lMin + 2 * (ω / η) + 2 / (η * ω)
  have hlMin : 0 < lMin := lt_min (mul_pos (sub_pos.mpr hθ_lt) (div_pos hω hη))
    (div_pos (sub_pos.mpr hF_lt) (mul_pos (mul_pos hθ_pos hη) hω))
  have hle : lMin ≤ lMax := by
    have hpos : 0 ≤ 2 * (ω / η) + 2 / (η * ω) := (by positivity); dsimp only [lMax]; linarith
  refine ⟨lMin, lMax, hlMin, hle, fun ⟨x, y⟩ ↦ ?_⟩
  have hx2 : 0 ≤ dotProduct x x := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
  have hy2 : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  have hcross : -(θ * (ω / η) * dotProduct x x + (η / (θ * ω)) * F * dotProduct y y) ≤
        2 * dotProduct (A *ᵥ x) y ∧ 2 * dotProduct (A *ᵥ x) y ≤
        θ * (ω / η) * dotProduct x x + (η / (θ * ω)) * F * dotProduct y y := by
    have hcs := dotProduct_mulVec_sq_le_frobenius A x y
    have hid : (θ * (ω / η) * dotProduct x x) * ((η / (θ * ω)) * F * dotProduct y y) =
        F * dotProduct x x * dotProduct y y := by field_simp [hθ_pos.ne', hη.ne', hω.ne']
    have hsq2 : (dotProduct (A *ᵥ x) y) ^ 2 ≤
        ((θ * (ω / η) * dotProduct x x + (η / (θ * ω)) * F * dotProduct y y) / 2) ^ 2 := by
      nlinarith [sq_nonneg (θ * (ω / η) * dotProduct x x - (η / (θ * ω)) * F * dotProduct y y)]
    have habs := abs_le_of_sq_le_sq' hsq2 (by positivity)
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hcoeff_y : (θ - η ^ 2 * F) / (θ * η * ω) = 1 / (η * ω) - (η / (θ * ω)) * F := by
    field_simp [hθ_pos.ne', hη.ne', hω.ne']
  have hlMin1 : lMin ≤ (1 - θ) * (ω / η) := by dsimp only [lMin]; exact min_le_left _ _
  have hlMin2 : lMin ≤ 1 / (η * ω) - (η / (θ * ω)) * F := by
    dsimp only [lMin]; rw [← hcoeff_y]; exact min_le_right _ _
  have hmin_x := mul_le_mul_of_nonneg_right hlMin1 hx2
  have hmin_y := mul_le_mul_of_nonneg_right hlMin2 hy2
  have hupper_x : (1 + θ) * (ω / η) ≤ lMax := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 + θ ≤ 2 by linarith) (div_pos hω hη).le
    have h2 : 0 ≤ lMin + 2 / (η * ω) := (by positivity); dsimp only [lMax]; linarith
  have hupper_y : 1 / (η * ω) + (η / (θ * ω)) * F ≤ lMax := by
    have hsub : 0 ≤ (θ - η ^ 2 * F) / (θ * η * ω) := (by positivity)
    have hid : 2 / (η * ω) - (1 / (η * ω) + (η / (θ * ω)) * F) =
        (θ - η ^ 2 * F) / (θ * η * ω) := by field_simp [hθ_pos.ne', hη.ne', hω.ne']; ring
    have h2 : 0 ≤ lMin + 2 * (ω / η) := (by positivity); dsimp only [lMax]; linarith
  have hlMax_x := mul_le_mul_of_nonneg_right hupper_x hx2
  have hlMax_y := mul_le_mul_of_nonneg_right hupper_y hy2
  have h2A : dotProduct (A *ᵥ x) y + dotProduct y (A *ᵥ x) = 2 * dotProduct (A *ᵥ x) y := by
    rw [dotProduct_comm y (A *ᵥ x), two_mul]
  simp only [pdhgChambollePockBilinear_apply]
  exact ⟨by linarith [hcross.1, hmin_x, hmin_y, h2A],
    by linarith [hcross.2, hlMax_x, hlMax_y, h2A]⟩

end InnerPdhg

/-! ### 3. Reflected Halpern Scheme and Heterogeneous Batched PDHG -/

section ReflectedHalpernAndBatch

/-- Reflected (over-relaxed) Halpern iteration with reflection parameter $\gamma \in [0, 1]$. -/
@[expose] noncomputable def reflectedHalpernPdhg {H : Type*} [AddCommGroup H] [Module ℝ H]
    (P : H → H) (γ : ℝ) (z₀ : H) (k : ℕ) : H :=
  Optimization.halpernIter (fun z ↦ (1 + γ) • P z - γ • z) z₀ k
theorem reflectedHalpernPdhg_def {H : Type*} [AddCommGroup H] [Module ℝ H] (P : H → H) (γ : ℝ)
    (z₀ : H) (k : ℕ) : reflectedHalpernPdhg P γ z₀ k =
      Optimization.halpernIter (fun z ↦ (1 + γ) • P z - γ • z) z₀ k := rfl
@[simp, grind =] theorem reflectedHalpernPdhg_zero_step {H : Type*} [AddCommGroup H] [Module ℝ H]
    (P : H → H) (γ : ℝ) (z₀ : H) : reflectedHalpernPdhg P γ z₀ 0 = z₀ := rfl
@[simp, grind =] theorem reflectedHalpernPdhg_succ_step {H : Type*} [AddCommGroup H] [Module ℝ H]
    (P : H → H) (γ : ℝ) (z₀ : H) (k : ℕ) : reflectedHalpernPdhg P γ z₀ (k + 1) =
      (((k : ℝ) + 1) / ((k : ℝ) + 2)) •
        ((1 + γ) • P (reflectedHalpernPdhg P γ z₀ k) - γ • reflectedHalpernPdhg P γ z₀ k) +
        (1 / ((k : ℝ) + 2)) • z₀ := rfl

/-- Fixed-point invariance of $z \mapsto (1 + \gamma) P(z) - \gamma z$ whenever $1 + \gamma \ne 0$.
-/
theorem isFixedPt_relaxedOp_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    (P : H → H) {γ : ℝ} (hγ : 1 + γ ≠ 0) (z : H) :
    Function.IsFixedPt (fun w ↦ (1 + γ) • P w - γ • w) z ↔ Function.IsFixedPt P z := by
  rw [Function.IsFixedPt, Function.IsFixedPt, sub_eq_iff_eq_add,
    show z + γ • z = (1 + γ) • z by rw [add_smul, one_smul], smul_right_inj hγ]

/-- At $\gamma = 0$, `reflectedHalpernPdhg P 0` reduces to standard Halpern iteration on $P$. -/
theorem reflectedHalpernPdhg_zero {H : Type*} [AddCommGroup H] [Module ℝ H] (P : H → H) (z₀ : H)
    (k : ℕ) : reflectedHalpernPdhg P 0 z₀ k = Optimization.halpernIter P z₀ k := by
  simp [reflectedHalpernPdhg]

/-- At $\gamma = 1$, `reflectedHalpernPdhg P 1` reduces to reflected Halpern iteration on $P$. -/
theorem reflectedHalpernPdhg_one {H : Type*} [AddCommGroup H] [Module ℝ H] (P : H → H) (z₀ : H)
    (k : ℕ) : reflectedHalpernPdhg P 1 z₀ k = Optimization.reflectedHalpernIter P z₀ k := by
  rw [reflectedHalpernPdhg, Optimization.reflectedHalpernIter_def]
  congr 1; ext z; rw [Optimization.reflectOp_apply, show (1 : ℝ) + 1 = 2 by norm_num, one_smul]

/-- Pointwise fixed-point residual bound for `reflectedHalpernPdhg`:
$\|z_k - P(z_k)\|_M \le \frac{2 \|z_0 - z^\star\|_M}{(1 + \gamma)(k + 1)}$ for $\gamma \in [0, 1]$.
-/
theorem reflectedHalpernPdhg_residual_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {P : H → H} (hP : Optimization.IsMetricFirmlyNonexpansive M P)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (z₀ : H) {zStar : H}
    (hzStar : zStar ∈ Function.fixedPoints P) (k : ℕ) :
    metricNorm M (reflectedHalpernPdhg P γ z₀ k - P (reflectedHalpernPdhg P γ z₀ k)) ≤
      2 * metricNorm M (z₀ - zStar) / ((1 + γ) * ((k : ℝ) + 1)) := by
  rw [Set.mem_Icc] at hγ; set S : H → H := fun z ↦ (1 + γ) • P z - γ • z
  have hR := (Optimization.isMetricFirmlyNonexpansive_iff_isMetricNonexpansive_reflectOp hM).mp hP
  have hS : Optimization.IsMetricNonexpansive M S := fun x y ↦ by
    set α : ℝ := (1 - γ) / 2; set β : ℝ := (1 + γ) / 2
    have hα : 0 ≤ α := by dsimp only [α]; linarith [hγ.2]
    have hβ : 0 ≤ β := by dsimp only [β]; linarith [hγ.1]
    have hdecomp : S x - S y = α • (x - y) +
        β • (Optimization.reflectOp P x - Optimization.reflectOp P y) := by
      dsimp only [S, α, β]; rw [Optimization.reflectOp_apply, Optimization.reflectOp_apply]; module
    have h1 : metricNorm M (S x - S y) ≤ metricNorm M (α • (x - y)) +
        metricNorm M (β • (Optimization.reflectOp P x - Optimization.reflectOp P y)) :=
      hdecomp ▸ metricNorm_add_le hM _ _
    rw [metricNorm_smul M α, metricNorm_smul M β, abs_of_nonneg hα, abs_of_nonneg hβ] at h1
    have hαβ : α + β = 1 := by dsimp only [α, β]; ring
    have h2 := add_le_add_left (mul_le_mul_of_nonneg_left (hR x y) hβ) (α * metricNorm M (x - y))
    rw [← add_mul, add_comm β α, hαβ, one_mul, add_comm] at h2; exact h1.trans h2
  have h1γ : (0 : ℝ) < 1 + γ := by linarith [hγ.1]
  have hhalp := Optimization.metricNorm_halpernIter_sub_apply_le_of_mem_fixedPoints
    hM hS z₀ ((isFixedPt_relaxedOp_iff P h1γ.ne' zStar).mpr hzStar) k
  set z_k := reflectedHalpernPdhg P γ z₀ k
  have hres : z_k - S z_k = (1 + γ) • (z_k - P z_k) := by
    dsimp only [z_k, reflectedHalpernPdhg, S]; module
  rw [← reflectedHalpernPdhg_def, hres, metricNorm_smul M (1 + γ), abs_of_pos h1γ] at hhalp
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := (by positivity)
  rw [le_div_iff₀ (mul_pos h1γ hk1)]; linarith [(le_div_iff₀ hk1).mp hhalp]

/-- Heterogeneous (ragged) batch of $B$ independent boxed LP subproblems. -/
structure RaggedBatch (B : ℕ) where
  /-- Per-task variable and constraint dimensions `(n_t, m_t)` for each `t : Fin B`. -/
  dims : Fin B → ℕ × ℕ
  /-- Heterogeneously sized boxed LP task `tasks t : BoxedLpTask (dims t).1 (dims t).2`. -/
  tasks : ∀ t : Fin B, BoxedLpTask (dims t).1 (dims t).2

/-- Batch-wide PDHG operator advancing all $B$ tasks in `batch` simultaneously. -/
@[expose] noncomputable def batchedPdhgStep {B : ℕ} (batch : RaggedBatch B) (η ω : Fin B → ℝ)
    (z : ∀ t : Fin B, (Fin (batch.dims t).1 → ℝ) × (Fin (batch.dims t).2 → ℝ)) :
    ∀ t : Fin B, (Fin (batch.dims t).1 → ℝ) × (Fin (batch.dims t).2 → ℝ) :=
  fun t ↦ pdhgStep (batch.tasks t) (η t) (ω t) (z t)
theorem batchedPdhgStep_def {B : ℕ} (batch : RaggedBatch B) (η ω : Fin B → ℝ)
    (z : ∀ t : Fin B, (Fin (batch.dims t).1 → ℝ) × (Fin (batch.dims t).2 → ℝ)) :
    batchedPdhgStep batch η ω z = fun t ↦ pdhgStep (batch.tasks t) (η t) (ω t) (z t) := rfl
@[simp, grind =] theorem batchedPdhgStep_apply {B : ℕ} (batch : RaggedBatch B) (η ω : Fin B → ℝ)
    (z : ∀ t : Fin B, (Fin (batch.dims t).1 → ℝ) × (Fin (batch.dims t).2 → ℝ)) (t : Fin B) :
    batchedPdhgStep batch η ω z t = pdhgStep (batch.tasks t) (η t) (ω t) (z t) := rfl

/-- A batch state `z` is a fixed point of `batchedPdhgStep batch η ω` iff every task `t` is at
a fixed point of its task-local PDHG operator. -/
theorem isFixedPt_batchedPdhgStep_iff {B : ℕ} (batch : RaggedBatch B) (η ω : Fin B → ℝ)
    (z : ∀ t : Fin B, (Fin (batch.dims t).1 → ℝ) × (Fin (batch.dims t).2 → ℝ)) :
    Function.IsFixedPt (batchedPdhgStep batch η ω) z ↔
      ∀ t : Fin B, Function.IsFixedPt (pdhgStep (batch.tasks t) (η t) (ω t)) (z t) := by
  simp only [Function.IsFixedPt, funext_iff, batchedPdhgStep_apply batch]

/-- Every task's primal component at a fixed point of `batchedPdhgStep` ($\eta_t, \omega_t > 0$) is
globally optimal for that task's boxed LP. -/
theorem isOptimal_of_isFixedPt_batchedPdhgStep {B : ℕ} (batch : RaggedBatch B)
    {η ω : Fin B → ℝ} (hη : ∀ t, 0 < η t) (hω : ∀ t, 0 < ω t)
    {z : ∀ t : Fin B, (Fin (batch.dims t).1 → ℝ) × (Fin (batch.dims t).2 → ℝ)}
    (hz : Function.IsFixedPt (batchedPdhgStep batch η ω) z) (t : Fin B) :
    (batch.tasks t).IsOptimal (z t).1 :=
  isOptimal_of_isFixedPt_pdhgStep (batch.tasks t) (hη t) (hω t)
    ((isFixedPt_batchedPdhgStep_iff batch η ω z).mp hz t)

end ReflectedHalpernAndBatch

/-! ### 4. Ragged SpMV with Batched Blocking ($\mathrm{B}^2$-SpMV) -/

section BlockedSpmv

/-- Entry at local offset `(dr, dc)` within tile `(tr, tc)` of `A`, zero-padded outside bounds. -/
@[expose] def tileEntry {rows cols Rb Cb : ℕ} (A : Matrix (Fin rows) (Fin cols) ℝ) (tr tc : ℕ)
    (dr : Fin Rb) (dc : Fin Cb) : ℝ := if hr : tr * Rb + dr.1 < rows then
      if hc : tc * Cb + dc.1 < cols then A ⟨tr * Rb + dr.1, hr⟩ ⟨tc * Cb + dc.1, hc⟩ else 0
    else 0
theorem tileEntry_def {rows cols Rb Cb : ℕ} (A : Matrix (Fin rows) (Fin cols) ℝ) (tr tc : ℕ)
    (dr : Fin Rb) (dc : Fin Cb) : tileEntry A tr tc dr dc = if hr : tr * Rb + dr.1 < rows then
      if hc : tc * Cb + dc.1 < cols then A ⟨tr * Rb + dr.1, hr⟩ ⟨tc * Cb + dc.1, hc⟩ else 0
    else 0 := rfl
@[simp, grind =] theorem tileEntry_apply {rows cols Rb Cb : ℕ}
    (A : Matrix (Fin rows) (Fin cols) ℝ) (tr tc : ℕ) (dr : Fin Rb) (dc : Fin Cb) :
    tileEntry A tr tc dr dc = if hr : tr * Rb + dr.1 < rows then
      if hc : tc * Cb + dc.1 < cols then A ⟨tr * Rb + dr.1, hr⟩ ⟨tc * Cb + dc.1, hc⟩ else 0
    else 0 := rfl

/-- Predicate asserting that tile `(tr, tc)` of size `Rb × Cb` in `A` contains a nonzero entry. -/
@[expose] def IsNonzeroTile {rows cols Rb Cb : ℕ} (A : Matrix (Fin rows) (Fin cols) ℝ)
    (tr tc : ℕ) : Prop :=
  ∃ (dr : Fin Rb) (dc : Fin Cb), tileEntry A tr tc dr dc ≠ 0
theorem isNonzeroTile_def {rows cols Rb Cb : ℕ} (A : Matrix (Fin rows) (Fin cols) ℝ) (tr tc : ℕ) :
    IsNonzeroTile (Rb := Rb) (Cb := Cb) A tr tc =
      (∃ (dr : Fin Rb) (dc : Fin Cb), tileEntry A tr tc dr dc ≠ 0) := rfl
@[grind =] theorem isNonzeroTile_iff {rows cols Rb Cb : ℕ}
    (A : Matrix (Fin rows) (Fin cols) ℝ) (tr tc : ℕ) :
    IsNonzeroTile (Rb := Rb) (Cb := Cb) A tr tc ↔
      ∃ (dr : Fin Rb) (dc : Fin Cb), tileEntry A tr tc dr dc ≠ 0 := by rfl

/-- Batched block-tiled sparse matrix representation ($\mathrm{B}^2$-SpMV) for a ragged batch of $B$
matrices partitioned into fixed-size `Rb × Cb` tiles. -/
structure BlockedSparseMatrix (B Rb Cb : ℕ) where
  /-- Positivity of tile row height `0 < Rb`. -/
  hRb : 0 < Rb
  /-- Positivity of tile column width `0 < Cb`. -/
  hCb : 0 < Cb
  /-- Number of matrix rows `rows t` for each task `t`. -/
  rows : Fin B → ℕ
  /-- Number of matrix columns `cols t` for each task `t`. -/
  cols : Fin B → ℕ
  /-- Dense reference sparse matrix `mat t` of size `rows t × cols t` for task `t`. -/
  mat : ∀ t : Fin B, Matrix (Fin (rows t)) (Fin (cols t)) ℝ
  /-- Total count of nonzero `Rb × Cb` tiles packed across the batch. -/
  numPacked : ℕ
  /-- Contiguous array of packed `Rb × Cb` tiles indexed by `pid : Fin numPacked`. -/
  packedTiles : Fin numPacked → Fin Rb → Fin Cb → ℝ
  /-- Per-task tile index map returning `some pid` or `none` for zero tiles. -/
  tileMap : ∀ t : Fin B,
    Fin ((rows t + Rb - 1) / Rb) → Fin ((cols t + Cb - 1) / Cb) → Option (Fin numPacked)
  /-- Exact zero/nonzero equivalence and tile-entry agreement between `mat` and `packedTiles`. -/
  tileMap_spec :
    (∀ t tr tc, tileMap t tr tc = none →
      ¬ IsNonzeroTile (Rb := Rb) (Cb := Cb) (mat t) tr.1 tc.1) ∧
    (∀ t tr tc pid, tileMap t tr tc = some pid →
      IsNonzeroTile (Rb := Rb) (Cb := Cb) (mat t) tr.1 tc.1 ∧
      ∀ dr dc, packedTiles pid dr dc = tileEntry (mat t) tr.1 tc.1 dr dc) ∧
    (∀ pid : Fin numPacked, ∃ t tr tc, tileMap t tr tc = some pid)

/-- Number of row tiles $\lceil \mathrm{rows}_t / R_b \rceil$ for task `t`. -/
@[expose] def BlockedSparseMatrix.tileRows {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (t : Fin B) : ℕ := (M.rows t + Rb - 1) / Rb
theorem BlockedSparseMatrix.tileRows_def {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (t : Fin B) : M.tileRows t = (M.rows t + Rb - 1) / Rb := rfl
@[simp, grind =] theorem BlockedSparseMatrix.tileRows_apply {B Rb Cb : ℕ}
    (M : BlockedSparseMatrix B Rb Cb) (t : Fin B) : M.tileRows t = (M.rows t + Rb - 1) / Rb := rfl

/-- Number of column tiles $\lceil \mathrm{cols}_t / C_b \rceil$ for task `t`. -/
@[expose] def BlockedSparseMatrix.tileCols {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (t : Fin B) : ℕ := (M.cols t + Cb - 1) / Cb
theorem BlockedSparseMatrix.tileCols_def {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (t : Fin B) : M.tileCols t = (M.cols t + Cb - 1) / Cb := rfl
@[simp, grind =] theorem BlockedSparseMatrix.tileCols_apply {B Rb Cb : ℕ}
    (M : BlockedSparseMatrix B Rb Cb) (t : Fin B) : M.tileCols t = (M.cols t + Cb - 1) / Cb := rfl

/-- Tile-index quotient bound: `i < N` and `0 < K` imply `i / K < (N + K - 1) / K`. -/
theorem div_lt_ceil_div {i N K : ℕ} (hi : i < N) (hK : 0 < K) : i / K < (N + K - 1) / K := by
  obtain ⟨m, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i) hi))
  rw [show m + 1 + K - 1 = m + K by omega, Nat.add_div_right m hK]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hi))

private lemma le_ceil_div_mul (N : ℕ) {K : ℕ} (hK : 0 < K) : N ≤ ((N + K - 1) / K) * K := by
  cases N with
  | zero => exact Nat.zero_le _
  | succ m =>
    rw [show m + 1 + K - 1 = m + K by omega, Nat.add_div_right m hK, Nat.succ_mul]
    have hmod : m % K < K := Nat.mod_lt m hK
    have hdiv : m / K * K + m % K = m := Nat.div_add_mod' m K; omega

private def tileProdEquiv (Q K : ℕ) (hK : 0 < K) : Fin Q × Fin K ≃ Fin (Q * K) where
  toFun p := ⟨p.1.1 * K + p.2.1, by
    calc p.1.1 * K + p.2.1 < p.1.1 * K + K := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * K := by ring
      _ ≤ Q * K := Nat.mul_le_mul_right K p.1.2⟩
  invFun p := (⟨p.1 / K, Nat.div_lt_of_lt_mul (Nat.mul_comm Q K ▸ p.2)⟩,
    ⟨p.1 % K, Nat.mod_lt p.1 hK⟩)
  left_inv p := by
    ext <;> dsimp only
    · rw [Nat.mul_comm p.1.1 K, Nat.mul_add_div hK, Nat.div_eq_of_lt p.2.2, add_zero]
    · rw [Nat.mul_comm p.1.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv p := by ext; dsimp only; exact Nat.div_add_mod' p.1 K

private lemma sum_tiled_eq_sum_fin (N : ℕ) {K : ℕ} (hK : 0 < K) (f : ℕ → ℝ) :
    (∑ q : Fin ((N + K - 1) / K), ∑ d : Fin K,
      if q.1 * K + d.1 < N then f (q.1 * K + d.1) else 0) = ∑ idx : Fin N, f idx.1 := by
  set Q := (N + K - 1) / K
  have hprod : (∑ q : Fin Q, ∑ d : Fin K,
      if q.1 * K + d.1 < N then f (q.1 * K + d.1) else 0) =
      ∑ p : Fin (Q * K), if p.1 < N then f p.1 else 0 := by
    rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv (tileProdEquiv Q K hK) _ _ fun _ ↦ rfl
  have hNQ : N ≤ Q * K := le_ceil_div_mul N hK
  rw [hprod, Fin.sum_univ_eq_sum_range (fun k ↦ if k < N then f k else 0),
    ← Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k ↦ f k)]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Forward batched block-tiled SpMV ($\mathrm{B}^2$-SpMV), skipping `none` tiles. -/
@[expose] def b2Spmv {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (x : ∀ t : Fin B, Fin (M.cols t) → ℝ) (t : Fin B) (i : Fin (M.rows t)) : ℝ :=
  ∑ tc : Fin (M.tileCols t), match M.tileMap t ⟨i.1 / Rb, div_lt_ceil_div i.2 M.hRb⟩ tc with
    | none => 0
    | some pid => ∑ dc : Fin Cb, M.packedTiles pid ⟨i.1 % Rb, Nat.mod_lt i.1 M.hRb⟩ dc *
        if hcol : tc.1 * Cb + dc.1 < M.cols t then x t ⟨tc.1 * Cb + dc.1, hcol⟩ else 0
theorem b2Spmv_def {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb) (x : ∀ t, Fin (M.cols t) → ℝ)
    (t : Fin B) (i : Fin (M.rows t)) : b2Spmv M x t i = ∑ tc : Fin (M.tileCols t),
      match M.tileMap t ⟨i.1 / Rb, div_lt_ceil_div i.2 M.hRb⟩ tc with
      | none => 0
      | some pid => ∑ dc : Fin Cb, M.packedTiles pid ⟨i.1 % Rb, Nat.mod_lt i.1 M.hRb⟩ dc *
          if hcol : tc.1 * Cb + dc.1 < M.cols t then x t ⟨tc.1 * Cb + dc.1, hcol⟩ else 0 := rfl
@[simp, grind =] theorem b2Spmv_apply {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (x : ∀ t, Fin (M.cols t) → ℝ) (t : Fin B) (i : Fin (M.rows t)) : b2Spmv M x t i =
      ∑ tc : Fin (M.tileCols t), match M.tileMap t ⟨i.1 / Rb, div_lt_ceil_div i.2 M.hRb⟩ tc with
        | none => 0
        | some pid => ∑ dc : Fin Cb, M.packedTiles pid ⟨i.1 % Rb, Nat.mod_lt i.1 M.hRb⟩ dc *
            if hcol : tc.1 * Cb + dc.1 < M.cols t then x t ⟨tc.1 * Cb + dc.1, hcol⟩ else 0 := rfl

/-- Transpose batched block-tiled SpMV ($\mathrm{B}^2$-SpMV), skipping `none` tiles. -/
@[expose] def b2SpmvTranspose {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (y : ∀ t : Fin B, Fin (M.rows t) → ℝ) (t : Fin B) (j : Fin (M.cols t)) : ℝ :=
  ∑ tr : Fin (M.tileRows t), match M.tileMap t tr ⟨j.1 / Cb, div_lt_ceil_div j.2 M.hCb⟩ with
    | none => 0
    | some pid => ∑ dr : Fin Rb, M.packedTiles pid dr ⟨j.1 % Cb, Nat.mod_lt j.1 M.hCb⟩ *
        if hrow : tr.1 * Rb + dr.1 < M.rows t then y t ⟨tr.1 * Rb + dr.1, hrow⟩ else 0
theorem b2SpmvTranspose_def {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (y : ∀ t, Fin (M.rows t) → ℝ) (t : Fin B) (j : Fin (M.cols t)) :
    b2SpmvTranspose M y t j =
      ∑ tr : Fin (M.tileRows t), match M.tileMap t tr ⟨j.1 / Cb, div_lt_ceil_div j.2 M.hCb⟩ with
        | none => 0
        | some pid => ∑ dr : Fin Rb, M.packedTiles pid dr ⟨j.1 % Cb, Nat.mod_lt j.1 M.hCb⟩ *
            if hrow : tr.1 * Rb + dr.1 < M.rows t then y t ⟨tr.1 * Rb + dr.1, hrow⟩ else 0 := rfl
@[simp, grind =] theorem b2SpmvTranspose_apply {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (y : ∀ t, Fin (M.rows t) → ℝ) (t : Fin B) (j : Fin (M.cols t)) :
    b2SpmvTranspose M y t j =
      ∑ tr : Fin (M.tileRows t), match M.tileMap t tr ⟨j.1 / Cb, div_lt_ceil_div j.2 M.hCb⟩ with
        | none => 0
        | some pid => ∑ dr : Fin Rb, M.packedTiles pid dr ⟨j.1 % Cb, Nat.mod_lt j.1 M.hCb⟩ *
            if hrow : tr.1 * Rb + dr.1 < M.rows t then y t ⟨tr.1 * Rb + dr.1, hrow⟩ else 0 := rfl

/-- Exact correctness of forward $\mathrm{B}^2$-SpMV: `b2Spmv M x t i = (M.mat t *ᵥ x t) i`. -/
theorem b2Spmv_eq_mulVec {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (x : ∀ t : Fin B, Fin (M.cols t) → ℝ) (t : Fin B) (i : Fin (M.rows t)) :
    b2Spmv M x t i = (M.mat t *ᵥ x t) i := by
  rw [b2Spmv_apply]
  let tr : Fin (M.tileRows t) := ⟨i.1 / Rb, div_lt_ceil_div i.2 M.hRb⟩
  let dr : Fin Rb := ⟨i.1 % Rb, Nat.mod_lt i.1 M.hRb⟩
  have hrow_eq : tr.1 * Rb + dr.1 = i.1 := Nat.div_add_mod' i.1 Rb
  let f : ℕ → ℝ := fun k ↦ if hk : k < M.cols t then M.mat t i ⟨k, hk⟩ * x t ⟨k, hk⟩ else 0
  have hsum : (∑ tc : Fin (M.tileCols t), match M.tileMap t tr tc with
        | none => 0
        | some pid => ∑ dc : Fin Cb, M.packedTiles pid dr dc *
            if hcol : tc.1 * Cb + dc.1 < M.cols t then x t ⟨tc.1 * Cb + dc.1, hcol⟩ else 0) =
      ∑ tc : Fin ((M.cols t + Cb - 1) / Cb),
        ∑ dc : Fin Cb, if tc.1 * Cb + dc.1 < M.cols t then f (tc.1 * Cb + dc.1) else 0 := by
    refine Finset.sum_congr rfl fun tc _ ↦ ?_
    cases hmap : M.tileMap t tr tc with
    | none =>
      symm; refine Finset.sum_eq_zero fun dc _ ↦ ?_; split_ifs with hcol
      · have hz : tileEntry (M.mat t) tr.1 tc.1 dr dc = 0 :=
          by_contra fun hne ↦ M.tileMap_spec.1 t tr tc hmap ⟨dr, dc, hne⟩
        simp only [tileEntry_apply, hrow_eq, i.2, ↓reduceDIte, hcol] at hz
        simp only [f, hcol, ↓reduceDIte, hz, zero_mul]
      · rfl
    | some pid =>
      refine Finset.sum_congr rfl fun dc _ ↦ ?_
      rw [(M.tileMap_spec.2.1 t tr tc pid hmap).2 dr dc]; split_ifs with hcol
      · simp only [f, tileEntry_apply, hrow_eq, i.2, ↓reduceDIte, hcol]
      · exact mul_zero _
  refine hsum.trans ?_; rw [sum_tiled_eq_sum_fin (M.cols t) M.hCb f]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.2]

/-- Exact correctness of transpose $\mathrm{B}^2$-SpMV:
`b2SpmvTranspose M y t j = ((M.mat t)ᵀ *ᵥ y t) j`. -/
theorem b2SpmvTranspose_eq_mulVec_transpose {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb)
    (y : ∀ t : Fin B, Fin (M.rows t) → ℝ) (t : Fin B) (j : Fin (M.cols t)) :
    b2SpmvTranspose M y t j = ((M.mat t)ᵀ *ᵥ y t) j := by
  rw [b2SpmvTranspose_apply]
  let tc : Fin (M.tileCols t) := ⟨j.1 / Cb, div_lt_ceil_div j.2 M.hCb⟩
  let dc : Fin Cb := ⟨j.1 % Cb, Nat.mod_lt j.1 M.hCb⟩
  have hcol_eq : tc.1 * Cb + dc.1 = j.1 := Nat.div_add_mod' j.1 Cb
  let f : ℕ → ℝ := fun k ↦ if hk : k < M.rows t then M.mat t ⟨k, hk⟩ j * y t ⟨k, hk⟩ else 0
  have hsum : (∑ tr : Fin (M.tileRows t), match M.tileMap t tr tc with
        | none => 0
        | some pid => ∑ dr : Fin Rb, M.packedTiles pid dr dc *
            if hrow : tr.1 * Rb + dr.1 < M.rows t then y t ⟨tr.1 * Rb + dr.1, hrow⟩ else 0) =
      ∑ tr : Fin ((M.rows t + Rb - 1) / Rb),
        ∑ dr : Fin Rb, if tr.1 * Rb + dr.1 < M.rows t then f (tr.1 * Rb + dr.1) else 0 := by
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    cases hmap : M.tileMap t tr tc with
    | none =>
      symm; refine Finset.sum_eq_zero fun dr _ ↦ ?_; split_ifs with hrow
      · have hz : tileEntry (M.mat t) tr.1 tc.1 dr dc = 0 :=
          by_contra fun hne ↦ M.tileMap_spec.1 t tr tc hmap ⟨dr, dc, hne⟩
        simp only [tileEntry_apply, hrow, ↓reduceDIte, hcol_eq, j.2] at hz
        simp only [f, hrow, ↓reduceDIte, hz, zero_mul]
      · rfl
    | some pid =>
      refine Finset.sum_congr rfl fun dr _ ↦ ?_
      rw [(M.tileMap_spec.2.1 t tr tc pid hmap).2 dr dc]; split_ifs with hrow
      · simp only [f, tileEntry_apply, hrow, ↓reduceDIte, hcol_eq, j.2]
      · exact mul_zero _
  refine hsum.trans ?_; rw [sum_tiled_eq_sum_fin (M.rows t) M.hRb f]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]

/-- Total packed nonzero tiles `M.numPacked` never exceeds total tile grid capacity. -/
theorem numPacked_le_total_tiles {B Rb Cb : ℕ} (M : BlockedSparseMatrix B Rb Cb) :
    M.numPacked ≤ ∑ t : Fin B, M.tileRows t * M.tileCols t := by
  choose tOf trOf tcOf hOf using M.tileMap_spec.2.2
  let embed : Fin M.numPacked → Σ t : Fin B, Fin (M.tileRows t) × Fin (M.tileCols t) :=
    fun pid ↦ ⟨tOf pid, trOf pid, tcOf pid⟩
  have hinj : Function.Injective embed := fun p₁ p₂ h ↦ by
    have hm := congrArg (fun s : Σ t : Fin B, Fin (M.tileRows t) × Fin (M.tileCols t) ↦
      M.tileMap s.1 s.2.1 s.2.2) h
    dsimp only [embed] at hm; rw [hOf p₁, hOf p₂] at hm; exact Option.some.inj hm
  simpa only [Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod] using
    Fintype.card_le_of_injective embed hinj

end BlockedSpmv

/-! ### 5. Non-Degenerate Concrete Witnesses -/

section Witnesses

/-- Concrete non-degenerate 2D boxed LP witness with coupled constraints
$3 \le 2 x_0 + x_1 \le 6$, $3 \le x_0 + 2 x_1 \le 6$, box $0 \le x_j \le 4$, and objective
$4 x_0 + 5 x_1$. -/
@[expose] def witnessBoxedLp : BoxedLpTask 2 2 where
  c := ![4, 5]; A := !![2, 1; 1, 2]; lA := ![3, 3]; uA := ![6, 6]; lx := ![0, 0]; ux := ![4, 4]
  hlA := by intro i; fin_cases i <;> norm_num
  hlx := by intro j; fin_cases j <;> norm_num

/-- Primal optimal solution $x^\star = (1, 1)$ for `witnessBoxedLp`. -/
@[expose] def witnessBoxedLpPrimal : Fin 2 → ℝ := ![1, 1]

/-- Dual optimal multiplier $y^\star = (1, 2)$ for `witnessBoxedLp`. -/
@[expose] def witnessBoxedLpDual : Fin 2 → ℝ := ![1, 2]

/-- Verification that $(x^\star, y^\star) = ((1, 1), (1, 2))$ is a fixed point of `pdhgStep` on
`witnessBoxedLp` at $\eta = 1/4$, $\omega = 1$. -/
theorem isFixedPt_pdhgStep_witnessBoxedLp : Function.IsFixedPt
    (pdhgStep witnessBoxedLp (1 / 4) 1) (witnessBoxedLpPrimal, witnessBoxedLpDual) := by
  have hAy : witnessBoxedLp.Aᵀ *ᵥ witnessBoxedLpDual = ![4, 5] := by
    ext j; fin_cases j <;>
      simp [witnessBoxedLp, witnessBoxedLpDual, Matrix.mulVec, dotProduct] <;> norm_num
  have hAx : witnessBoxedLp.A *ᵥ witnessBoxedLpPrimal = ![3, 3] := by
    ext i; fin_cases i <;>
      simp [witnessBoxedLp, witnessBoxedLpPrimal, Matrix.mulVec, dotProduct] <;> norm_num
  rw [Function.IsFixedPt, pdhgStep_apply, Prod.mk.injEq]
  have hx : pdhgPrimal witnessBoxedLp ((1 / 4) / 1) witnessBoxedLpPrimal witnessBoxedLpDual =
      witnessBoxedLpPrimal := by
    rw [pdhgPrimal_apply, hAy]; ext j; fin_cases j <;>
      simp [boxProj_apply, witnessBoxedLp, witnessBoxedLpPrimal]
  refine ⟨hx, ?_⟩
  rw [hx, pdhgExtrapolate_apply, show (2 : ℝ) • witnessBoxedLpPrimal - witnessBoxedLpPrimal =
    witnessBoxedLpPrimal by ext j; simp [two_smul], pdhgDual_apply, hAx]
  ext i; fin_cases i <;> simp [boxProj_apply, witnessBoxedLp, witnessBoxedLpDual] <;> norm_num

/-- Verification that $x^\star = (1, 1)$ is globally optimal for `witnessBoxedLp`. -/
theorem isOptimal_witnessBoxedLp : witnessBoxedLp.IsOptimal witnessBoxedLpPrimal :=
  isOptimal_of_isFixedPt_pdhgStep witnessBoxedLp (by norm_num) (by norm_num)
    isFixedPt_pdhgStep_witnessBoxedLp

/-- Concrete 1D boxed LP witness $\min_{1 \le x \le 3} 2 x$ for heterogeneous batch testing. -/
@[expose] def witnessBoxedLp1D : BoxedLpTask 1 1 where
  c := ![2]; A := !![1]; lA := ![1]; uA := ![3]; lx := ![0]; ux := ![4]
  hlA := by intro i; fin_cases i; norm_num
  hlx := by intro j; fin_cases j; norm_num

/-- Concrete heterogeneous 2-task `RaggedBatch` combining a $2 \times 2$ task and a $1 \times 1$
task. -/
@[expose] def witnessRaggedBatch : RaggedBatch 2 where
  dims | 0 => (2, 2) | 1 => (1, 1)
  tasks | 0 => witnessBoxedLp | 1 => witnessBoxedLp1D

/-- Concrete ragged 2-task `BlockedSparseMatrix` with `2 × 2` tiles (`numPacked = 4 < 6`). -/
@[expose] def witnessBlockedSparseMatrix : BlockedSparseMatrix 2 2 2 where
  hRb := by norm_num
  hCb := by norm_num
  rows | 0 => 3 | 1 => 2
  cols | 0 => 3 | 1 => 4
  mat
    | 0 => Matrix.of fun i j : Fin 3 ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 2
        then 2 else if i.1 = 1 ∧ j.1 = 1 then 3 else if i.1 = 2 ∧ j.1 = 0 then 4 else 0
    | 1 => Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i.1 = 0 ∧ j.1 = 2 then 5 else
        if i.1 = 0 ∧ j.1 = 3 then 6 else if i.1 = 1 ∧ j.1 = 3 then 7 else 0
  numPacked := 4
  packedTiles
    | 0 => Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else
        if i.1 = 1 ∧ j.1 = 1 then 3 else 0
    | 1 => Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 2 else 0
    | 2 => Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 4 else 0
    | 3 => Matrix.of fun i j : Fin 2 ↦ if i.1 = 0 ∧ j.1 = 0 then 5 else
        if i.1 = 0 ∧ j.1 = 1 then 6 else if i.1 = 1 ∧ j.1 = 1 then 7 else 0
  tileMap t tr tc := match t.1, tr.1, tc.1 with
    | 0, 0, 0 => some 0 | 0, 0, 1 => some 1 | 0, 1, 0 => some 2 | 1, 0, 1 => some 3
    | _, _, _ => none
  tileMap_spec := by
    refine ⟨?_, ?_, ?_⟩
    · intro t tr tc hnone
      fin_cases t <;> fin_cases tr <;> fin_cases tc <;>
        first | (simp at hnone; done) | (rw [isNonzeroTile_iff]; simp)
    · intro t tr tc pid hsome; fin_cases t <;> fin_cases tr <;> fin_cases tc <;>
        first | (simp at hsome; done) | (cases hsome; simp [isNonzeroTile_iff, tileEntry_apply])
    · intro pid; fin_cases pid <;>
        first | exact ⟨0, ⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩ |
          exact ⟨0, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩ |
          exact ⟨0, ⟨1, by decide⟩, ⟨0, by decide⟩, rfl⟩ |
          exact ⟨1, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩

end Witnesses

end Papers.arxiv_2608_28988
