module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Thi Ngan Nguyen, "Solving
   the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous
   diagonalization via congruence", arXiv:2610.22880, https://arxiv.org/abs/2610.22880. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22880.Defs

/-!
# Equivalence Between Constrained and Fractional `(TRTLS)` and General `(P)`

Formalizes the Section 1 equivalence between the constrained Tikhonov-regularized total least
squares problem (Eq. (1)) and the unconstrained fractional problem Eq. (2), together
with the algebraic identification with the general problem `(P)` from Section 3 of *Solving the
Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous diagonalization
via congruence* (`arXiv:2610.22880`).

## Main declarations

- `Papers.arxiv_2610_22880.trlsMinDeltaA`, `Papers.arxiv_2610_22880.trlsMinDeltab`:
  closed-form minimum-Frobenius-norm perturbation `(\Delta A^*(x), \Delta b^*(x))` for fixed `x`.
- `Papers.arxiv_2610_22880.trlsMinPerturb_feasible`: feasibility of
  `(\Delta A^*(x), \Delta b^*(x))` for `(A + \Delta A) x = b + \Delta b`.
- `Papers.arxiv_2610_22880.trlsConstrainedObj_minPerturb_eq`,
  `Papers.arxiv_2610_22880.trlsFractionalObj_le_trlsConstrainedObj`: exact inner optimality of
  `(\Delta A^*(x), \Delta b^*(x))` for fixed `x`.
- `Papers.arxiv_2610_22880.trlsConstrained_optVal_eq`,
  `Papers.arxiv_2610_22880.trlsConstrained_attained_iff_fractional`: equality of optimal values
  and global attainment equivalence between constrained `(TRTLS)` and fractional Eq. (2).
- `Papers.arxiv_2610_22880.trlsFractionalObj_eq_genTrlsObj`: identification of Eq. (2)
  with `(P)` via `W = Aᵀ A`, `B = \rho Lᵀ L`, `a = Aᵀ b`, and `\alpha = \|b\|^2`.

## Source correspondence

Corresponds to `13-03-26.tex`:
- Section 1 (`13-03-26.tex:96–117`): Eq. (1) to Eq. (2) reduction.
- Section 3 (lines 694–698): `(TRTLS)` identification with `(P)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 notes on
Lemma 4 (`13-03-26.tex:585`), Corollary 1, and the `(TRTLS)` two-format reduction.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2610_22880

section ConstrainedToFractional

/-- Closed-form optimal matrix perturbation `\Delta A^*(x) = ((b - A x) xᵀ) / (‖x‖² + 1)`
solving the inner constrained least-squares problem Eq. (1) for fixed `x`. -/
def trlsMinDeltaA {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ ((b i - (A *ᵥ x) i) * x j) / (x ⬝ᵥ x + 1)

/-- Definitional expansion of `trlsMinDeltaA`. -/
theorem trlsMinDeltaA_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    trlsMinDeltaA A b x = Matrix.of fun i j ↦ ((b i - (A *ᵥ x) i) * x j) / (x ⬝ᵥ x + 1) := by
  unfold trlsMinDeltaA; rfl

/-- Closed-form optimal vector perturbation `\Delta b^*(x) = -(b - A x) / (‖x‖² + 1)` solving
the inner constrained least-squares problem Eq. (1) for fixed `x`. -/
def trlsMinDeltab {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    m → ℝ :=
  fun i ↦ -(b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)

/-- Definitional expansion of `trlsMinDeltab`. -/
theorem trlsMinDeltab_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    trlsMinDeltab A b x = fun i ↦ -(b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1) := by
  unfold trlsMinDeltab; rfl

/-- Feasibility of `(trlsMinDeltaA A b x, trlsMinDeltab A b x)` for `(A + ΔA) x = b + Δb`. -/
theorem trlsMinPerturb_feasible {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    IsTrlsConstrainedFeasible A (trlsMinDeltaA A b x) b (trlsMinDeltab A b x) x := by
  rw [isTrlsConstrainedFeasible_iff, trlsMinDeltaA_def, trlsMinDeltab_def]
  have hden : x ⬝ᵥ x + 1 ≠ 0 := (dotProduct_self_add_one_pos x).ne'
  ext i
  rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply]
  have hsum :
      ((Matrix.of fun r c ↦ ((b r - (A *ᵥ x) r) * x c) / (x ⬝ᵥ x + 1)) *ᵥ x) i =
        (b i - (A *ᵥ x) i) * (x ⬝ᵥ x) / (x ⬝ᵥ x + 1) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  field_simp [hden]
  ring

/-- Exact equality `trlsConstrainedObj L ρ x (trlsMinDeltaA A b x) (trlsMinDeltab A b x) =
trlsFractionalObj A b L ρ x` (Section 1, lines 112–117). -/
theorem trlsConstrainedObj_minPerturb_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (b : m → ℝ) (L : Matrix p n ℝ) (ρ : ℝ) (x : n → ℝ) :
    trlsConstrainedObj L ρ x (trlsMinDeltaA A b x) (trlsMinDeltab A b x) =
      trlsFractionalObj A b L ρ x := by
  rw [trlsConstrainedObj_def, trlsFractionalObj_def, trlsMinDeltaA_def, trlsMinDeltab_def]
  have hden : x ⬝ᵥ x + 1 ≠ 0 := (dotProduct_self_add_one_pos x).ne'
  set sx : ℝ := x ⬝ᵥ x
  have hA_sum :
      (∑ i : m, ∑ j : n, (((b i - (A *ᵥ x) i) * x j) / (sx + 1)) ^ 2) =
        (∑ i : m, (b i - (A *ᵥ x) i) ^ 2) * sx / (sx + 1) ^ 2 := by
    have hinner : ∀ i : m,
        (∑ j : n, (((b i - (A *ᵥ x) i) * x j) / (sx + 1)) ^ 2) =
          (b i - (A *ᵥ x) i) ^ 2 * sx / (sx + 1) ^ 2 := fun i ↦ by
      have hterm : ∀ j : n,
          (((b i - (A *ᵥ x) i) * x j) / (sx + 1)) ^ 2 =
            ((b i - (A *ᵥ x) i) ^ 2 / (sx + 1) ^ 2) * (x j * x j) := fun j ↦ by
        rw [div_pow]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      change ((b i - (A *ᵥ x) i) ^ 2 / (sx + 1) ^ 2) * sx = _
      ring
    simp_rw [hinner, ← Finset.sum_div, ← Finset.sum_mul]
  have hb_sum :
      (∑ i : m, (-(b i - (A *ᵥ x) i) / (sx + 1)) * (-(b i - (A *ᵥ x) i) / (sx + 1))) =
        (∑ i : m, (b i - (A *ᵥ x) i) ^ 2) / (sx + 1) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hden]
  have hres : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) = ∑ i : m, (b i - (A *ᵥ x) i) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdb_eq :
      (fun i ↦ -(b i - (A *ᵥ x) i) / (sx + 1)) ⬝ᵥ
          (fun i ↦ -(b i - (A *ᵥ x) i) / (sx + 1)) =
        (∑ i : m, (b i - (A *ᵥ x) i) ^ 2) / (sx + 1) ^ 2 := hb_sum
  simp only [Matrix.of_apply]
  rw [hA_sum, hdb_eq, hres]
  field_simp [hden]

/-- Lower bound `trlsFractionalObj A b L ρ x ≤ trlsConstrainedObj L ρ x ΔA Δb` for every
feasible perturbation `(ΔA, Δb)` satisfying `(A + ΔA) *ᵥ x = b + Δb`. -/
theorem trlsFractionalObj_le_trlsConstrainedObj {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] {A ΔA : Matrix m n ℝ} {b Δb : m → ℝ} (L : Matrix p n ℝ) (ρ : ℝ) (x : n → ℝ)
    (hfeas : IsTrlsConstrainedFeasible A ΔA b Δb x) :
    trlsFractionalObj A b L ρ x ≤ trlsConstrainedObj L ρ x ΔA Δb := by
  rw [← trlsConstrainedObj_minPerturb_eq A b L ρ x, trlsConstrainedObj_def,
    trlsConstrainedObj_def, trlsMinDeltaA_def, trlsMinDeltab_def]
  rw [isTrlsConstrainedFeasible_iff] at hfeas
  have hres_eq : ∀ i : m, (ΔA *ᵥ x) i - Δb i = b i - (A *ᵥ x) i := fun i ↦ by
    have hi := congrFun hfeas i
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply] at hi
    linarith
  have hfeas0 := trlsMinPerturb_feasible A b x
  rw [isTrlsConstrainedFeasible_iff, trlsMinDeltaA_def, trlsMinDeltab_def] at hfeas0
  let dA : Matrix m n ℝ := Matrix.of fun i j ↦ ((b i - (A *ᵥ x) i) * x j) / (x ⬝ᵥ x + 1)
  let db : m → ℝ := fun i ↦ -(b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)
  have hres0_eq : ∀ i : m, (dA *ᵥ x) i - db i = b i - (A *ᵥ x) i := fun i ↦ by
    have hi := congrFun hfeas0 i
    change ((A + dA) *ᵥ x) i = (b + db) i at hi
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply] at hi
    linarith
  have horth : (∑ i : m, ∑ j : n, dA i j * (ΔA i j - dA i j)) +
      (∑ i : m, db i * (Δb i - db i)) = 0 := by
    have h1 : (∑ i : m, ∑ j : n, dA i j * (ΔA i j - dA i j)) =
        ∑ i : m, ((b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)) * ((ΔA *ᵥ x) i - (dA *ᵥ x) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∀ j : n,
          dA i j * (ΔA i j - dA i j) =
            ((b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)) * (ΔA i j * x j - dA i j * x j) := fun j ↦ by
        dsimp only [dA]; rw [Matrix.of_apply]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rfl
    have h2 : (∑ i : m, db i * (Δb i - db i)) =
        ∑ i : m, -((b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)) * (Δb i - db i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [db]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdiff : ((ΔA *ᵥ x) i - (dA *ᵥ x) i) - (Δb i - db i) = 0 := by
      have ha := hres_eq i
      have hb := hres0_eq i
      linarith
    calc ((b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)) * ((ΔA *ᵥ x) i - (dA *ᵥ x) i) +
          -((b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)) * (Δb i - db i)
      _ = ((b i - (A *ᵥ x) i) / (x ⬝ᵥ x + 1)) * (((ΔA *ᵥ x) i - (dA *ᵥ x) i) - (Δb i - db i)) := by
          ring
      _ = 0 := by rw [hdiff, mul_zero]
  have hsqA : (∑ i : m, ∑ j : n, (dA i j) ^ 2) +
      2 * (∑ i : m, ∑ j : n, dA i j * (ΔA i j - dA i j)) ≤ ∑ i : m, ∑ j : n, (ΔA i j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [sq_nonneg (ΔA i j - dA i j)]
  have hsqb : (db ⬝ᵥ db) + 2 * (∑ i : m, db i * (Δb i - db i)) ≤ Δb ⬝ᵥ Δb := by
    simp only [dotProduct]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (Δb i - db i)]
  change (∑ i : m, ∑ j : n, (dA i j) ^ 2) + (db ⬝ᵥ db) + ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) ≤
    (∑ i : m, ∑ j : n, (ΔA i j) ^ 2) + (Δb ⬝ᵥ Δb) + ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x))
  linarith

/-- Optimal value equality between constrained `(TRTLS)` (Eq. (1)) and unconstrained
fractional `(TRTLS)` (Eq. (2), Section 1, lines 96–117) for `0 ≤ ρ`. -/
theorem trlsConstrained_optVal_eq {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (b : m → ℝ) (L : Matrix p n ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    sInf {r : ℝ | ∃ (x : n → ℝ) (ΔA : Matrix m n ℝ) (Δb : m → ℝ),
        IsTrlsConstrainedFeasible A ΔA b Δb x ∧ r = trlsConstrainedObj L ρ x ΔA Δb} =
      probOptVal (trlsFractionalObj A b L ρ) := by
  let S : Set ℝ := {r : ℝ | ∃ (x : n → ℝ) (ΔA : Matrix m n ℝ) (Δb : m → ℝ),
    IsTrlsConstrainedFeasible A ΔA b Δb x ∧ r = trlsConstrainedObj L ρ x ΔA Δb}
  have hsub : Set.range (trlsFractionalObj A b L ρ) ⊆ S := by
    rintro r ⟨x, rfl⟩
    exact ⟨x, trlsMinDeltaA A b x, trlsMinDeltab A b x, trlsMinPerturb_feasible A b x,
      (trlsConstrainedObj_minPerturb_eq A b L ρ x).symm⟩
  have hbdd : BddBelow (Set.range (trlsFractionalObj A b L ρ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [trlsFractionalObj_def]
    have hnum : 0 ≤ (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hden : 0 < x ⬝ᵥ x + 1 := dotProduct_self_add_one_pos x
    have hreg : 0 ≤ ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) :=
      mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    linarith [div_nonneg hnum hden.le]
  have hbddS : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, ΔA, Δb, _, rfl⟩
    rw [trlsConstrainedObj_def]
    have hA : 0 ≤ ∑ i : m, ∑ j : n, (ΔA i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ Δb ⬝ᵥ Δb := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hreg : 0 ≤ ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) :=
      mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    linarith
  rw [probOptVal_def]
  change sInf S = sInf (Set.range (trlsFractionalObj A b L ρ))
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro r ⟨x, rfl⟩
    exact csInf_le hbddS (hsub ⟨x, rfl⟩)
  · refine le_csInf ⟨trlsFractionalObj A b L ρ 0, hsub ⟨0, rfl⟩⟩ ?_
    rintro r ⟨x, ΔA, Δb, hfeas, rfl⟩
    exact (csInf_le hbdd ⟨x, rfl⟩).trans (trlsFractionalObj_le_trlsConstrainedObj L ρ x hfeas)

/-- Attainment equivalence between constrained `(TRTLS)` (Eq. (1)) and unconstrained
fractional `(TRTLS)` (Eq. (2), Section 1, lines 96–117). -/
theorem trlsConstrained_attained_iff_fractional {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] (A : Matrix m n ℝ) (b : m → ℝ) (L : Matrix p n ℝ) (ρ : ℝ) :
    (∃ (xStar : n → ℝ) (ΔAStar : Matrix m n ℝ) (ΔbStar : m → ℝ),
      IsTrlsConstrainedFeasible A ΔAStar b ΔbStar xStar ∧
      ∀ (x : n → ℝ) (ΔA : Matrix m n ℝ) (Δb : m → ℝ),
        IsTrlsConstrainedFeasible A ΔA b Δb x →
          trlsConstrainedObj L ρ xStar ΔAStar ΔbStar ≤ trlsConstrainedObj L ρ x ΔA Δb) ↔
      IsProbAttained (trlsFractionalObj A b L ρ) := by
  rw [isProbAttained_iff]
  constructor
  · rintro ⟨xStar, ΔAStar, ΔbStar, hfeas, hmin⟩
    refine ⟨xStar, fun x _ ↦ ?_⟩
    calc trlsFractionalObj A b L ρ xStar
      _ ≤ trlsConstrainedObj L ρ xStar ΔAStar ΔbStar :=
          trlsFractionalObj_le_trlsConstrainedObj L ρ xStar hfeas
      _ ≤ trlsConstrainedObj L ρ x (trlsMinDeltaA A b x) (trlsMinDeltab A b x) :=
          hmin x _ _ (trlsMinPerturb_feasible A b x)
      _ = trlsFractionalObj A b L ρ x := trlsConstrainedObj_minPerturb_eq A b L ρ x
  · rintro ⟨xStar, hmin⟩
    refine ⟨xStar, trlsMinDeltaA A b xStar, trlsMinDeltab A b xStar,
      trlsMinPerturb_feasible A b xStar, fun x ΔA Δb hfeas ↦ ?_⟩
    calc trlsConstrainedObj L ρ xStar (trlsMinDeltaA A b xStar) (trlsMinDeltab A b xStar)
      _ = trlsFractionalObj A b L ρ xStar := trlsConstrainedObj_minPerturb_eq A b L ρ xStar
      _ ≤ trlsFractionalObj A b L ρ x := hmin (Set.mem_univ x)
      _ ≤ trlsConstrainedObj L ρ x ΔA Δb := trlsFractionalObj_le_trlsConstrainedObj L ρ x hfeas

/-- Identification of `(TRTLS)` (Eq. (2)) with the general problem `(P)` via
`W = Aᵀ * A`, `B = ρ • (Lᵀ * L)`, `a = Aᵀ *ᵥ b`, and `α = b ⬝ᵥ b` (Section 3, lines 694–698). -/
theorem trlsFractionalObj_eq_genTrlsObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (b : m → ℝ) (L : Matrix p n ℝ) (ρ : ℝ) (x : n → ℝ) :
    trlsFractionalObj A b L ρ x =
      genTrlsObj (Aᵀ * A) (ρ • (Lᵀ * L)) (Aᵀ *ᵥ b) (b ⬝ᵥ b) x := by
  rw [trlsFractionalObj_def, genTrlsObj_def]
  have hW : x ⬝ᵥ (Aᵀ * A) *ᵥ x = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have hL : x ⬝ᵥ (ρ • (Lᵀ * L)) *ᵥ x = ρ * ((L *ᵥ x) ⬝ᵥ (L *ᵥ x)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have ha : (Aᵀ *ᵥ b) ⬝ᵥ x = b ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hnum : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) =
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) - 2 * (b ⬝ᵥ (A *ᵥ x)) + (b ⬝ᵥ b) := by
    simp only [dotProduct, Pi.sub_apply]
    have hterm : ∀ i : m,
        ((A *ᵥ x) i - b i) * ((A *ᵥ x) i - b i) =
          (A *ᵥ x) i * (A *ᵥ x) i - 2 * (b i * (A *ᵥ x) i) + b i * b i := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hW, hL, ha, hnum]

end ConstrainedToFractional

end Papers.arxiv_2610_22880
