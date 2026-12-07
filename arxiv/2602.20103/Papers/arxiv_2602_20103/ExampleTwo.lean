module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.SecondOrderLimit
public import Papers.arxiv_2602_20103.TangentCone

/-!
# Section 10.2: Example II (`toy_2.tex`)

Formalizes all of Section 10.2 (`sections/toy_2.tex`) of Kang & Yang (`arXiv:2602.20103v3`) under
standard Lean axioms:

1. Problem data `exampleTwoSdp : StandardSdp (Fin 3) (Fin 2)` (`eq:toy:example-2`), strict
   complementarity, and exact characterizations of `primalOptSet`, `dualOptSet`, and `diffOptSet σ`.
2. Orthogonal change of basis `exampleTwoQ ha hs ∈ orthogonalGroup (Fin 3) ℝ` for
   `a ∈ Set.Icc (0 : ℝ) 1` and `s ^ 2 = 1`, transformed data, and `IsAlignedDiag` at
   `Zbar = diagSymm ![1, 0, -σ]`.
3. First-order analysis for all `a ∈ [0, 1]`: explicit `projA`, `projAPerp`, directional
   derivatives of `posPart` and `negPart`, `coneC`, and `coneT` (`eq:toy2:Hbar`), proving
   `coneC = coneT` for `a ∈ [0, 1)` and exact block characterizations for `a = 1`.
4. Second-order analysis for `a = 1`: `upsilon`, `calE`, `calEP`, `opeP`, `mdvZ` (`eq:toy2:mdvZ`),
   `thetaPos Zbar Hbar (mdvZ ...)`, and `-σ⁻¹ • thetaNeg Zbar Hbar (mdvZ ...)` for both
   `0 < h₂₂` and `h₂₂ = 0`, together with the `σ ↦ σ'` scaling laws and a joint non-vacuity
   witness (`a = 1, σ = 1, h₁₂ = 1, h₂₂ = 1, h₂₃ = 1`).

Note: 1-based paper subscripts `(1, 2, 3)` correspond to `Fin 3` indices `(0, 1, 2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_20103

open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. Symmetric $3 \times 3$ matrix utilities -/

section Symm3Helpers

/-- Symmetric `3 × 3` matrix specified by its upper-triangular entries
`(a₁₁, a₁₂, a₁₃, a₂₂, a₂₃, a₃₃)` (in 1-based paper indexing). -/
noncomputable def symm3 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) : SymmFrobenius (Fin 3) :=
  SymmFrobenius.ofIsSymm !![a₁₁, a₁₂, a₁₃; a₁₂, a₂₂, a₂₃; a₁₃, a₂₃, a₃₃] <| by
    ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma symm3_def (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ =
      SymmFrobenius.ofIsSymm !![a₁₁, a₁₂, a₁₃; a₁₂, a₂₂, a₂₃; a₁₃, a₂₃, a₃₃]
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl) := by rfl

@[simp] lemma toMatrix_symm3 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix =
      !![a₁₁, a₁₂, a₁₃; a₁₂, a₂₂, a₂₃; a₁₃, a₂₃, a₃₃] := by rfl

@[simp] private lemma symm3_00 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 0 0 = a₁₁ := rfl
@[simp] private lemma symm3_01 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 0 1 = a₁₂ := rfl
@[simp] private lemma symm3_10 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 1 0 = a₁₂ := rfl
@[simp] private lemma symm3_02 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 0 2 = a₁₃ := rfl
@[simp] private lemma symm3_20 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 2 0 = a₁₃ := rfl
@[simp] private lemma symm3_11 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 1 1 = a₂₂ := rfl
@[simp] private lemma symm3_12 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 1 2 = a₂₃ := rfl
@[simp] private lemma symm3_21 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 2 1 = a₂₃ := rfl
@[simp] private lemma symm3_22 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) :
    (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃).toMatrix 2 2 = a₃₃ := rfl

@[simp] private lemma symm3_zero : symm3 0 0 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma eq_symm3 (X : SymmFrobenius (Fin 3)) :
    X = symm3 (X.toMatrix 0 0) (X.toMatrix 0 1) (X.toMatrix 0 2)
      (X.toMatrix 1 1) (X.toMatrix 1 2) (X.toMatrix 2 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact X.toMatrix_apply_comm _ _

private lemma symm3_ext {X Y : SymmFrobenius (Fin 3)}
    (h00 : X.toMatrix 0 0 = Y.toMatrix 0 0) (h01 : X.toMatrix 0 1 = Y.toMatrix 0 1)
    (h02 : X.toMatrix 0 2 = Y.toMatrix 0 2) (h11 : X.toMatrix 1 1 = Y.toMatrix 1 1)
    (h12 : X.toMatrix 1 2 = Y.toMatrix 1 2) (h22 : X.toMatrix 2 2 = Y.toMatrix 2 2) :
    X = Y := by
  rw [eq_symm3 X, eq_symm3 Y, h00, h01, h02, h11, h12, h22]

private lemma symm3_inj {a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : ℝ} :
    symm3 a₁ b₁ c₁ d₁ e₁ f₁ = symm3 a₂ b₂ c₂ d₂ e₂ f₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ ∧ f₁ = f₂ :=
  ⟨fun h ↦ by
    simpa using ⟨congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 0) h,
      congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 1) h,
      congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 2) h,
      congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 1) h,
      congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 2) h,
      congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 2 2) h⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl⟩

private lemma symm3_add (a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : ℝ) :
    symm3 a₁ b₁ c₁ d₁ e₁ f₁ + symm3 a₂ b₂ c₂ d₂ e₂ f₂ =
      symm3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) (e₁ + e₂) (f₁ + f₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma symm3_neg (a b c d e f : ℝ) :
    -symm3 a b c d e f = symm3 (-a) (-b) (-c) (-d) (-e) (-f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma symm3_sub (a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : ℝ) :
    symm3 a₁ b₁ c₁ d₁ e₁ f₁ - symm3 a₂ b₂ c₂ d₂ e₂ f₂ =
      symm3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) (e₁ - e₂) (f₁ - f₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma symm3_smul (r a b c d e f : ℝ) :
    r • symm3 a b c d e f = symm3 (r * a) (r * b) (r * c) (r * d) (r * e) (r * f) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]

private lemma mat3_ext {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma fin2_lp_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma inner_symm3 (a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃ : ℝ) (X : SymmFrobenius (Fin 3)) :
    inner ℝ (symm3 a₁₁ a₁₂ a₁₃ a₂₂ a₂₃ a₃₃) X =
      a₁₁ * X.toMatrix 0 0 + 2 * a₁₂ * X.toMatrix 0 1 + 2 * a₁₃ * X.toMatrix 0 2 +
        a₂₂ * X.toMatrix 1 1 + 2 * a₂₃ * X.toMatrix 1 2 + a₃₃ * X.toMatrix 2 2 := by
  rw [SymmFrobenius.inner_eq_sum, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, symm3_00, symm3_01, symm3_02, symm3_10, symm3_11,
    symm3_12, symm3_20, symm3_21, symm3_22]
  rw [X.toMatrix_apply_comm 1 0, X.toMatrix_apply_comm 2 0, X.toMatrix_apply_comm 2 1]; ring

private lemma symm3_posSemidef_top2_iff (a₁₁ a₁₂ a₂₂ : ℝ) :
    (symm3 a₁₁ a₁₂ 0 a₂₂ 0 0).toMatrix.PosSemidef ↔
      0 ≤ a₁₁ ∧ 0 ≤ a₂₂ ∧ a₁₂ ^ 2 ≤ a₁₁ * a₂₂ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun ⟨ha₁, ha₂, hdet⟩ ↦ ⟨(symm3 _ _ _ _ _ _).isHermitian_toMatrix,
    fun v ↦ ?_⟩⟩
  · have hq : ∀ x y : ℝ, 0 ≤ a₁₁ * x ^ 2 + 2 * a₁₂ * x * y + a₂₂ * y ^ 2 := fun x y ↦ by
      have h := hquad ![x, y, 0]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, symm3_00, symm3_01, symm3_02,
        symm3_10, symm3_11, symm3_12, symm3_20, symm3_21, symm3_22] at h; linarith
    have ha₁ : 0 ≤ a₁₁ := by simpa using hq 1 0
    have ha₂ : 0 ≤ a₂₂ := by simpa using hq 0 1
    refine ⟨ha₁, ha₂, ?_⟩
    rcases eq_or_lt_of_le ha₁ with rfl | hpos
    · have ha₁₂ : a₁₂ = 0 := by
        by_contra hne
        have h := hq (-(a₂₂ + 1) / (2 * a₁₂)) 1
        have heq : 0 * (-(a₂₂ + 1) / (2 * a₁₂)) ^ 2 + 2 * a₁₂ * (-(a₂₂ + 1) / (2 * a₁₂)) * 1 +
            a₂₂ * 1 ^ 2 = -1 := by field_simp [hne]; ring
        linarith
      simp [ha₁₂]
    · have h := hq (-a₁₂) a₁₁
      have heq : a₁₁ * (-a₁₂) ^ 2 + 2 * a₁₂ * (-a₁₂) * a₁₁ + a₂₂ * a₁₁ ^ 2 =
          a₁₁ * (a₁₁ * a₂₂ - a₁₂ ^ 2) := by ring
      rw [heq] at h; nlinarith [(mul_nonneg_iff_of_pos_left hpos).mp h]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      symm3_00, symm3_01, symm3_02, symm3_10, symm3_11, symm3_12, symm3_20, symm3_21, symm3_22]
    set q := a₁₁ * v 0 * v 0 + 2 * a₁₂ * v 0 * v 1 + a₂₂ * v 1 * v 1
    have hq_eq : v 0 * (a₁₁ * v 0 + a₁₂ * v 1 + 0 * v 2) +
        v 1 * (a₁₂ * v 0 + a₂₂ * v 1 + 0 * v 2) +
        v 2 * (0 * v 0 + 0 * v 1 + 0 * v 2) = q := by dsimp [q]; ring
    rw [hq_eq]
    rcases eq_or_lt_of_le ha₁ with rfl | hpos
    · have ha₁₂ : a₁₂ = 0 := by nlinarith [sq_nonneg a₁₂]
      simp only [q, ha₁₂, zero_mul, mul_zero, add_zero, zero_add]
      rw [mul_assoc]; exact mul_nonneg ha₂ (mul_self_nonneg _)
    · have hmul : a₁₁ * q = (a₁₁ * v 0 + a₁₂ * v 1) ^ 2 + (a₁₁ * a₂₂ - a₁₂ ^ 2) * v 1 ^ 2 := by
        dsimp [q]; ring
      exact (mul_nonneg_iff_of_pos_left hpos).mp (by rw [hmul]; positivity)

end Symm3Helpers

/-! ### 2. Problem data, strict complementarity, and optimal sets (`eq:toy:example-2`) -/

section ProblemDataAndOptSets

/-- Constraint matrix $A_1 = I_3$ in `eq:toy:example-2`. -/
noncomputable def exampleTwoA₁ : SymmFrobenius (Fin 3) := diagSymm ![1, 1, 1]
/-- Constraint matrix $A_2 = E_{23} + E_{32}$ in `eq:toy:example-2`. -/
noncomputable def exampleTwoA₂ : SymmFrobenius (Fin 3) := SymmFrobenius.symmSingle 1 2
/-- Cost matrix $C = \mathrm{diag}(0, 0, 1)$ in `eq:toy:example-2`. -/
noncomputable def exampleTwoC : SymmFrobenius (Fin 3) := diagSymm ![0, 0, 1]
/-- Right-hand side vector $b = [1, 0]^\top$ in `eq:toy:example-2`. -/
noncomputable def exampleTwoB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Standard-form SDP instance of Section 10.2 Example II (`eq:toy:example-2`). -/
noncomputable def exampleTwoSdp : StandardSdp (Fin 3) (Fin 2) :=
  StandardSdp.ofFamily ![exampleTwoA₁, exampleTwoA₂] exampleTwoB exampleTwoC
lemma exampleTwoSdp_def :
    exampleTwoSdp = StandardSdp.ofFamily ![exampleTwoA₁, exampleTwoA₂] exampleTwoB exampleTwoC :=
  by rfl
@[simp] lemma exampleTwoSdp_b : exampleTwoSdp.b = exampleTwoB := by
  rw [exampleTwoSdp_def, StandardSdp.ofFamily_b]
@[simp] lemma exampleTwoSdp_C : exampleTwoSdp.C = exampleTwoC := by
  rw [exampleTwoSdp_def, StandardSdp.ofFamily_C]
private lemma exampleTwoA₁_eq_symm3 : exampleTwoA₁ = symm3 1 0 0 1 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleTwoA₁]
private lemma exampleTwoA₂_eq_symm3 : exampleTwoA₂ = symm3 0 0 0 0 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleTwoA₂, SymmFrobenius.toMatrix_symmSingle_apply]
private lemma exampleTwoC_eq_symm3 : exampleTwoC = symm3 0 0 0 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleTwoC]

@[simp] lemma exampleTwoSdp_A_apply_zero (X : SymmFrobenius (Fin 3)) :
    (exampleTwoSdp.A X).ofLp 0 = X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2 := by
  rw [exampleTwoSdp_def, StandardSdp.ofFamily_A_apply]
  change inner ℝ exampleTwoA₁ X = _; rw [exampleTwoA₁_eq_symm3, inner_symm3]; ring
@[simp] lemma exampleTwoSdp_A_apply_one (X : SymmFrobenius (Fin 3)) :
    (exampleTwoSdp.A X).ofLp 1 = 2 * X.toMatrix 1 2 := by
  rw [exampleTwoSdp_def, StandardSdp.ofFamily_A_apply]
  change inner ℝ exampleTwoA₂ X = _; rw [exampleTwoA₂_eq_symm3, inner_symm3]; ring
@[simp] lemma exampleTwoSdp_adjoint_apply (y : EuclideanSpace ℝ (Fin 2)) :
    exampleTwoSdp.A.adjoint y = symm3 (y.ofLp 0) 0 0 (y.ofLp 0) (y.ofLp 1) (y.ofLp 0) := by
  rw [exampleTwoSdp_def, StandardSdp.ofFamily_adjoint, Fin.sum_univ_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleTwoA₁, exampleTwoA₂, SymmFrobenius.toMatrix_symmSingle_apply]

theorem exampleTwoSdp_surjective_A : Function.Surjective exampleTwoSdp.A := by
  intro z; refine ⟨symm3 (z.ofLp 0) 0 0 0 (z.ofLp 1 / 2) 0, fin2_lp_ext ?_ ?_⟩
  · rw [exampleTwoSdp_A_apply_zero, symm3_00, symm3_11, symm3_22]; ring
  · rw [exampleTwoSdp_A_apply_one, symm3_12]; ring

private lemma exampleTwo_base_isKkt :
    exampleTwoSdp.IsKktPoint (diagSymm ![1 / 2, 1 / 2, 0]) 0 exampleTwoC := by
  rw [StandardSdp.isKktPoint_iff]
  refine ⟨fin2_lp_ext ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rw [exampleTwoSdp_A_apply_zero, toMatrix_diagSymm, exampleTwoSdp_b, exampleTwoB]
    simp only [Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [exampleTwoSdp_A_apply_one, toMatrix_diagSymm, exampleTwoSdp_b, exampleTwoB]
    simp
  · simp
  · rw [exampleTwoC_eq_symm3, real_inner_comm, inner_symm3]; simp
  · rw [ProperCone.mem_psdCone_iff, toMatrix_diagSymm, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  · rw [ProperCone.mem_psdCone_iff, exampleTwoC, toMatrix_diagSymm, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num

/-- `exampleTwoSdp` satisfies strict complementarity (`toy_2.tex:45`). -/
theorem exampleTwoSdp_hasStrictComplementarity : exampleTwoSdp.HasStrictComplementarity := by
  rw [StandardSdp.hasStrictComplementarity_iff]
  refine ⟨exampleTwoSdp_surjective_A, diagSymm ![1 / 2, 1 / 2, 0], 0, exampleTwoC, ?_⟩
  rw [StandardSdp.isStrictlyComplementary_iff]
  refine ⟨exampleTwo_base_isKkt, ?_⟩
  rw [show (diagSymm ![1 / 2, 1 / 2, 0]).toMatrix + exampleTwoC.toMatrix =
      Matrix.diagonal ![1 / 2, 1 / 2, 1] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exampleTwoC], Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- Exact characterization of `exampleTwoSdp.primalOptSet` (`toy_2.tex:32-36`). -/
theorem exampleTwoSdp_mem_primalOptSet_iff (X : SymmFrobenius (Fin 3)) :
    X ∈ exampleTwoSdp.primalOptSet ↔
      ∃ a u : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ u ^ 2 ≤ a * (1 - a) ∧
        X = symm3 a u 0 (1 - a) 0 0 := by
  have hkkt := (exampleTwoSdp.isKktPoint_iff _ _ _).mp exampleTwo_base_isKkt
  rw [exampleTwoSdp.primalOptSet_eq_of_kkt hkkt.1 exampleTwo_base_isKkt]
  simp only [Set.mem_ofPred_eq, exampleTwoSdp.projA_eq_zero_iff]
  simp only [map_sub, sub_eq_zero]
  refine ⟨fun ⟨hA, hpsd, hinner⟩ ↦ ?_, ?_⟩
  · have h22 : X.toMatrix 2 2 = 0 := by
      rw [real_inner_comm, exampleTwoC_eq_symm3, inner_symm3] at hinner; linarith
    have hpsdM := ProperCone.mem_psdCone_iff.mp hpsd
    have h02 := zero_block_of_psd_diag hpsdM (q := fun k ↦ k = 2) (fun _ hc ↦ hc ▸ h22)
      (a := 0) (b := 2) (Or.inr rfl)
    have h12 := zero_block_of_psd_diag hpsdM (q := fun k ↦ k = 2) (fun _ hc ↦ hc ▸ h22)
      (a := 1) (b := 2) (Or.inr rfl)
    have hsum : X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2 = 1 := by
      have hA0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hA
      rw [exampleTwoSdp_A_apply_zero, hkkt.1, exampleTwoSdp_b, exampleTwoB] at hA0
      simpa using hA0
    have h11 : X.toMatrix 1 1 = 1 - X.toMatrix 0 0 := by linarith
    have hX : X = symm3 (X.toMatrix 0 0) (X.toMatrix 0 1) 0 (1 - X.toMatrix 0 0) 0 0 := by
      nth_rw 1 [eq_symm3 X]; rw [h02, h12, h22, h11]
    rw [hX, ProperCone.mem_psdCone_iff, symm3_posSemidef_top2_iff] at hpsd
    exact ⟨X.toMatrix 0 0, X.toMatrix 0 1, ⟨hpsd.1, by linarith⟩, hpsd.2.2, hX⟩
  · rintro ⟨a, u, ha, hu, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hkkt.1]
      refine fin2_lp_ext ?_ ?_
      · rw [exampleTwoSdp_A_apply_zero, symm3_00, symm3_11, symm3_22, exampleTwoSdp_b,
          exampleTwoB]
        simp only [Fin.isValue, Matrix.cons_val_zero]; ring
      · rw [exampleTwoSdp_A_apply_one, symm3_12, exampleTwoSdp_b, exampleTwoB]; simp
    · rw [ProperCone.mem_psdCone_iff, symm3_posSemidef_top2_iff]; exact ⟨ha.1, sub_nonneg.mpr ha.2,
      hu⟩
    · rw [real_inner_comm, exampleTwoC_eq_symm3, inner_symm3]; simp

/-- Exact characterization of `exampleTwoSdp.dualOptSet` (`toy_2.tex:38-42`). -/
theorem exampleTwoSdp_mem_dualOptSet_iff (S : SymmFrobenius (Fin 3)) :
    S ∈ exampleTwoSdp.dualOptSet ↔ S = exampleTwoC := by
  have hkkt := (exampleTwoSdp.isKktPoint_iff _ _ _).mp exampleTwo_base_isKkt
  rw [exampleTwoSdp.dualOptSet_eq_of_kkt exampleTwo_base_isKkt]
  simp only [Set.mem_ofPred_eq, exampleTwoSdp.projAPerp_eq_zero_iff]
  refine ⟨fun ⟨⟨y, hy⟩, hpsd, hinner⟩ ↦ ?_, fun hS ↦ ?_⟩
  · have htr : (1 / 2 : ℝ) * S.toMatrix 0 0 + (1 / 2 : ℝ) * S.toMatrix 1 1 = 0 := by
      rw [show diagSymm ![1 / 2, 1 / 2, 0] = symm3 (1 / 2) 0 0 (1 / 2) 0 0 by
        ext i j; fin_cases i <;> fin_cases j <;> simp, real_inner_comm, inner_symm3] at hinner
      linarith
    have hpsdM := ProperCone.mem_psdCone_iff.mp hpsd
    have h00_nn : 0 ≤ S.toMatrix 0 0 := by simpa using hpsdM.diag_nonneg (i := 0)
    have h11_nn : 0 ≤ S.toMatrix 1 1 := by simpa using hpsdM.diag_nonneg (i := 1)
    have h00 : S.toMatrix 0 0 = 0 := by linarith
    have h11 : S.toMatrix 1 1 = 0 := by linarith
    have hy0 : y.ofLp 0 = 0 := by
      simpa [exampleTwoC, h00] using congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 0) hy
    have h12 := zero_block_of_psd_diag hpsdM (q := fun k ↦ k = 0 ∨ k = 1)
      (fun c hc ↦ hc.elim (· ▸ h00) (· ▸ h11)) (a := 1) (b := 2) (Or.inl (Or.inr rfl))
    have hy1 : y.ofLp 1 = 0 := by
      simpa [exampleTwoC, h12] using congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 2) hy
    have hy_zero : y = 0 := by ext i; fin_cases i <;> assumption
    rw [hy_zero, map_zero, exampleTwoSdp_C] at hy; exact sub_eq_zero.mp hy.symm
  · subst hS; refine ⟨⟨0, by simp⟩, hkkt.2.2.2.2, ?_⟩
    rw [real_inner_comm]; exact hkkt.2.2.1

/-- Exact characterization of `exampleTwoSdp.diffOptSet σ` (`toy_2.tex:43`). -/
theorem exampleTwoSdp_mem_diffOptSet_iff (σ : ℝ) (Z : SymmFrobenius (Fin 3)) :
    Z ∈ exampleTwoSdp.diffOptSet σ ↔
      ∃ a u : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ u ^ 2 ≤ a * (1 - a) ∧
        Z = symm3 a u 0 (1 - a) 0 (-σ) := by
  rw [exampleTwoSdp.mem_diffOptSet_iff]
  simp only [exampleTwoSdp_mem_dualOptSet_iff, exampleTwoSdp_mem_primalOptSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, ⟨a, u, ha, hu, rfl⟩, S, rfl, rfl⟩
    refine ⟨a, u, ha, hu, ?_⟩
    rw [exampleTwoC_eq_symm3]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨a, u, ha, hu, rfl⟩
    refine ⟨symm3 a u 0 (1 - a) 0 0, ⟨a, u, ha, hu, rfl⟩, exampleTwoC, rfl, ?_⟩
    rw [exampleTwoC_eq_symm3]; ext i j; fin_cases i <;> fin_cases j <;> simp

end ProblemDataAndOptSets

/-! ### 3. Orthogonal rotation $Q(a, s)$ and aligned diagonalization (`toy_2.tex:46-72`) -/

section BasisChangeAndAlignment

/-- Rank-1 primal optimal solution $\bar{X}(a, s)$ (`toy_2.tex:47-51`). -/
noncomputable def exampleTwoXbar (a s : ℝ) : SymmFrobenius (Fin 3) :=
  symm3 a (s * √a * √(1 - a)) 0 (1 - a) 0 0

/-- Underlying orthogonal matrix $Q(a, s)$ (`toy_2.tex:55-59`). -/
noncomputable def exampleTwoQMatrix (a s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![√a, -(s * √(1 - a)), 0; s * √(1 - a), √a, 0; 0, 0, 1]

theorem exampleTwoQMatrix_mem_orthogonalGroup (a s : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) : exampleTwoQMatrix a s ∈ orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have ha1 : √a ^ 2 = a := Real.sq_sqrt ha.1
  have ha2 : √(1 - a) ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha.2)
  apply mat3_ext <;>
    simp only [exampleTwoQMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val, Matrix.one_apply, ↓reduceIte,
      Fin.reduceEq] <;>
    ring_nf
  all_goals (rw [ha1, ha2, hs]; ring)

/-- Orthogonal change-of-basis matrix $Q(a, s) \in O(3)$ (`toy_2.tex:55-59`). -/
noncomputable def exampleTwoQ {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1) :
    orthogonalGroup (Fin 3) ℝ :=
  ⟨exampleTwoQMatrix a s, exampleTwoQMatrix_mem_orthogonalGroup a s ha hs⟩

/-- At `a = 1`, `exampleTwoQ` is the identity matrix. -/
@[simp] theorem exampleTwoQ_one (s : ℝ) (hs : s ^ 2 = 1) :
    exampleTwoQ (a := 1) ⟨zero_le_one, le_rfl⟩ hs = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleTwoQ, exampleTwoQMatrix]

private lemma conjOrth_exampleTwoQ_diag {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1)
    (x y z : ℝ) :
    conjOrth (exampleTwoQ ha hs) (diagSymm ![x, y, z]) =
      symm3 (a * x + (1 - a) * y) (s * √a * √(1 - a) * (x - y)) 0 ((1 - a) * x + a * y) 0 z := by
  have ha1 : √a ^ 2 = a := Real.sq_sqrt ha.1
  have ha2 : √(1 - a) ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha.2)
  apply symm3_ext <;>
    simp only [conjOrth_toMatrix, toMatrix_diagSymm, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.isValue, exampleTwoQ, exampleTwoQMatrix, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val,
      Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, symm3_00, symm3_01, symm3_02,
      symm3_11, symm3_12, symm3_22] <;>
    ring_nf
  all_goals (rw [ha1, ha2, hs]; ring)

/-- Transformed constraint matrix $Q^\top A_1 Q = I_3$ (`toy_2.tex:64`). -/
@[simp] theorem conjOrth_inv_exampleTwoA₁ {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) :
    conjOrth (exampleTwoQ ha hs)⁻¹ exampleTwoA₁ = exampleTwoA₁ := by
  have h := congrArg (conjOrth (exampleTwoQ ha hs)⁻¹) (conjOrth_exampleTwoQ_diag ha hs 1 1 1)
  rw [conjOrth_inv_conjOrth] at h
  have heq : symm3 (a * 1 + (1 - a) * 1) (s * √a * √(1 - a) * (1 - 1)) 0
      ((1 - a) * 1 + a * 1) 0 1 = exampleTwoA₁ := by
    rw [exampleTwoA₁_eq_symm3]; congr 1 <;> ring
  rw [heq] at h; exact h.symm

/-- Transformed constraint matrix $Q^\top A_2 Q$ (`toy_2.tex:65-69`). -/
theorem conjOrth_inv_exampleTwoA₂ {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1) :
    conjOrth (exampleTwoQ ha hs)⁻¹ exampleTwoA₂ = symm3 0 0 (s * √(1 - a)) 0 (√a) 0 := by
  apply SymmFrobenius.toMatrix_injective
  rw [conjOrth_toMatrix, orth_inv_val, Matrix.transpose_transpose, exampleTwoA₂_eq_symm3]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleTwoQ, exampleTwoQMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- Transformed cost matrix $Q^\top C Q = C$ (`toy_2.tex:63`). -/
@[simp] theorem conjOrth_inv_exampleTwoC {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) :
    conjOrth (exampleTwoQ ha hs)⁻¹ exampleTwoC = exampleTwoC := by
  have h := congrArg (conjOrth (exampleTwoQ ha hs)⁻¹) (conjOrth_exampleTwoQ_diag ha hs 0 0 1)
  rw [conjOrth_inv_conjOrth] at h
  have heq : symm3 (a * 0 + (1 - a) * 0) (s * √a * √(1 - a) * (0 - 0)) 0
      ((1 - a) * 0 + a * 0) 0 1 = exampleTwoC := by
    rw [exampleTwoC_eq_symm3]; congr 1 <;> ring
  rw [heq] at h; exact h.symm

/-- Basis rotation maps `diagSymm ![1, 0, 0]` to `exampleTwoXbar a s` (`toy_2.tex:70`). -/
theorem conjOrth_exampleTwoQ_diag_Xbar {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1) :
    conjOrth (exampleTwoQ ha hs) (diagSymm ![1, 0, 0]) = exampleTwoXbar a s := by
  rw [conjOrth_exampleTwoQ_diag ha hs 1 0 0, exampleTwoXbar]; congr 1 <;> ring

private lemma conjOrth_exampleTwoQ_Xsc {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1) :
    conjOrth (exampleTwoQ ha hs) (diagSymm ![1 / 2, 1 / 2, 0]) = diagSymm ![1 / 2, 1 / 2, 0] := by
  rw [conjOrth_exampleTwoQ_diag ha hs (1 / 2) (1 / 2) 0]
  apply symm3_ext <;> simp [toMatrix_diagSymm] <;> ring

private lemma conjOrth_exampleTwoQ_C {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1) :
    conjOrth (exampleTwoQ ha hs) exampleTwoC = exampleTwoC := by
  have h := congrArg (conjOrth (exampleTwoQ ha hs)) (conjOrth_inv_exampleTwoC ha hs)
  rw [conjOrth_conjOrth_inv] at h; exact h.symm

/-- Rotated SDP $P(a, s) = Q(a, s)^\top \cdot P \cdot Q(a, s)$. -/
noncomputable def exampleTwoRotSdp {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) : StandardSdp (Fin 3) (Fin 2) :=
  exampleTwoSdp.conjOrth (exampleTwoQ ha hs)

lemma exampleTwoRotSdp_def {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1) :
    exampleTwoRotSdp ha hs = exampleTwoSdp.conjOrth (exampleTwoQ ha hs) := by rfl

@[simp] theorem exampleTwoRotSdp_one {s : ℝ} (hs : s ^ 2 = 1) :
    exampleTwoRotSdp (a := 1) ⟨zero_le_one, le_rfl⟩ hs = exampleTwoSdp :=
  (congrArg exampleTwoSdp.conjOrth (exampleTwoQ_one s hs)).trans exampleTwoSdp.conjOrth_one

/-- Rotated SDP `exampleTwoRotSdp ha hs` is aligned-diagonal at `Zbar = diagSymm ![1, 0, -σ]`
for every `a ∈ [0, 1]`, `s ^ 2 = 1`, and `0 < σ`. -/
theorem exampleTwoRotSdp_isAlignedDiag {a s σ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) (hσ : 0 < σ) :
    (exampleTwoRotSdp ha hs).IsAlignedDiag σ (diagSymm ![1, 0, -σ])
      (diagSymm ![1 / 2, 1 / 2, 0]) exampleTwoC (fun i : Fin 3 ↦ i ≠ 2) ![1, 0, -σ] where
  surjective_A := (exampleTwoSdp.surjective_A_conjOrth_iff _).mpr exampleTwoSdp_surjective_A
  sigma_pos := hσ
  Xsc_mem := by
    rw [exampleTwoRotSdp_def, StandardSdp.mem_primalOptSet_conjOrth_iff,
      conjOrth_exampleTwoQ_Xsc ha hs, exampleTwoSdp_mem_primalOptSet_iff]
    exact ⟨1 / 2, 0, ⟨by norm_num, by norm_num⟩, by norm_num, by
      apply symm3_ext <;> simp [toMatrix_diagSymm]; norm_num⟩
  Ssc_mem := by
    rw [exampleTwoRotSdp_def, StandardSdp.mem_dualOptSet_conjOrth_iff,
      conjOrth_exampleTwoQ_C ha hs, exampleTwoSdp_mem_dualOptSet_iff]
  Zbar_eq := rfl
  Zbar_mem := by
    rw [exampleTwoRotSdp_def, StandardSdp.mem_diffOptSet_conjOrth_iff,
      exampleTwoSdp.mem_diffOptSet_iff]
    refine ⟨exampleTwoXbar a s, (exampleTwoSdp_mem_primalOptSet_iff _).mpr ⟨a, s * √a * √(1 - a),
      ha, ?_, rfl⟩, exampleTwoC, (exampleTwoSdp_mem_dualOptSet_iff _).mpr rfl, ?_⟩
    · calc (s * √a * √(1 - a)) ^ 2 = s ^ 2 * √a ^ 2 * √(1 - a) ^ 2 := by ring
        _ = a * (1 - a) := by
          rw [hs, Real.sq_sqrt ha.1, Real.sq_sqrt (sub_nonneg.mpr ha.2)]; ring
        _ ≤ a * (1 - a) := le_rfl
    · rw [← conjOrth_exampleTwoQ_diag_Xbar ha hs, ← conjOrth_exampleTwoQ_C ha hs, ← conjOrth_smul,
        ← conjOrth_sub]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [exampleTwoC]
  d_nonneg_of_isP := fun i hi ↦ by
    fin_cases i
    · simp
    · simp
    · exact absurd rfl hi
  d_nonpos_of_not_isP := fun i hi ↦ by
    fin_cases i
    · exact absurd (by decide : (0 : Fin 3) ≠ 2) hi
    · exact absurd (by decide : (1 : Fin 3) ≠ 2) hi
    · simpa using hσ.le
  Xsc_posDef := by
    rw [show (principalSubmatrix (fun i : Fin 3 ↦ i ≠ 2)
        (diagSymm ![1 / 2, 1 / 2, 0])).toMatrix =
        Matrix.diagonal (fun _ : {i : Fin 3 // i ≠ 2} ↦ (1 / 2 : ℝ)) by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [toMatrix_principalSubmatrix_apply, toMatrix_diagSymm, Matrix.diagonal_apply,
        Subtype.mk.injEq]
      split_ifs with h
      · subst h; rcases i with ⟨i, hlt⟩; interval_cases i
        · norm_num
        · norm_num
        · exact absurd rfl hi
      · rfl, Matrix.posDef_diagonal_iff]
    intro _; norm_num
  Xsc_zero := fun i j hij ↦ by
    rcases hij with hi | hj <;> [have h : i = 2 := of_not_not hi; have h : j = 2 :=
      of_not_not hj] <;>
      subst h <;> simp only [toMatrix_diagSymm, Matrix.diagonal_apply] <;> split_ifs with h0
    · subst h0; norm_num
    · rfl
    · subst h0; norm_num
    · rfl
  Ssc_posDef := by
    rw [show (principalSubmatrix (fun i : Fin 3 ↦ ¬ (i ≠ 2)) exampleTwoC).toMatrix =
        Matrix.diagonal (fun _ : {i : Fin 3 // ¬ (i ≠ 2)} ↦ (1 : ℝ)) by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have hi2 : i = 2 := of_not_not hi; have hj2 : j = 2 := of_not_not hj
      subst hi2; subst hj2; simp [exampleTwoC],
      Matrix.posDef_diagonal_iff]
    intro _; norm_num
  Ssc_zero := fun i j hij ↦ by
    simp only [exampleTwoC, toMatrix_diagSymm, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      have hne : i ≠ 2 := hij.elim id id
      rcases i with ⟨i, hlt⟩; interval_cases i
      · norm_num
      · norm_num
      · exact absurd rfl hne
    · rfl

end BasisChangeAndAlignment

/-! ### 4. First-order projections, derivatives, $\mathcal{C}$,
  and $\mathcal{T}$ (`toy_2.tex:74-106`) -/

section FirstOrderAnalysis

@[simp] theorem exampleTwoRotSdp_A_apply_zero {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) (X : SymmFrobenius (Fin 3)) :
    ((exampleTwoRotSdp ha hs).A X).ofLp 0 = X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2 := by
  rw [exampleTwoRotSdp_def, StandardSdp.conjOrth_A, exampleTwoSdp_A_apply_zero]
  have htr : ((exampleTwoQ ha hs).1 * X.toMatrix * (exampleTwoQ ha hs).1ᵀ).trace =
      X.toMatrix.trace := by rw [Matrix.trace_mul_cycle, orth_transpose_mul, Matrix.one_mul]
  simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, add_assoc] using htr

@[simp] theorem exampleTwoRotSdp_A_apply_one {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) (X : SymmFrobenius (Fin 3)) :
    ((exampleTwoRotSdp ha hs).A X).ofLp 1 =
      2 * (s * √(1 - a) * X.toMatrix 0 2 + √a * X.toMatrix 1 2) := by
  rw [exampleTwoRotSdp_def, StandardSdp.conjOrth_A, exampleTwoSdp_A_apply_one, conjOrth_toMatrix]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
    exampleTwoQ, exampleTwoQMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val]
  rw [X.toMatrix_apply_comm 2 0, X.toMatrix_apply_comm 2 1]; ring

@[simp] theorem exampleTwoRotSdp_adjoint_apply {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ^ 2 = 1) (y : EuclideanSpace ℝ (Fin 2)) :
    (exampleTwoRotSdp ha hs).A.adjoint y =
      symm3 (y.ofLp 0) 0 (y.ofLp 1 * s * √(1 - a)) (y.ofLp 0) (y.ofLp 1 * √a) (y.ofLp 0) := by
  have ha1 : √a ^ 2 = a := Real.sq_sqrt ha.1
  have ha2 : √(1 - a) ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha.2)
  rw [exampleTwoRotSdp_def, StandardSdp.conjOrth_adjoint, exampleTwoSdp_adjoint_apply]
  apply symm3_ext <;>
    simp only [Fin.isValue, conjOrth_toMatrix, orth_inv_val, Matrix.transpose_transpose,
      exampleTwoQ, exampleTwoQMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val, symm3_00, symm3_01, symm3_02, symm3_10, symm3_11, symm3_12, symm3_20,
      symm3_21, symm3_22] <;>
    ring_nf
  all_goals (rw [ha1, ha2, hs]; ring)

/-- Explicit formula for $\mathcal{P}_{\mathcal{A}} X$ (`toy_2.tex:76-77`). -/
theorem exampleTwoRotSdp_projA {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1)
    (X : SymmFrobenius (Fin 3)) :
    (exampleTwoRotSdp ha hs).projA X =
      ((1 / 3 : ℝ) * (X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2)) • exampleTwoA₁ +
        (s * √(1 - a) * X.toMatrix 0 2 + √a * X.toMatrix 1 2) •
          symm3 0 0 (s * √(1 - a)) 0 (√a) 0 := by
  set t := (1 / 3 : ℝ) * (X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2)
  set u := s * √(1 - a) * X.toMatrix 0 2 + √a * X.toMatrix 1 2
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, u]
  have hY_eq : (exampleTwoRotSdp ha hs).A.adjoint y =
      t • exampleTwoA₁ + u • symm3 0 0 (s * √(1 - a)) 0 (√a) 0 := by
    rw [exampleTwoRotSdp_adjoint_apply ha hs y, exampleTwoA₁_eq_symm3, symm3_smul, symm3_smul,
      symm3_add, symm3_inj]
    have hy0 : y.ofLp 0 = t := rfl
    have hy1 : y.ofLp 1 = u := rfl
    rw [hy0, hy1]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  rw [← hY_eq]
  have hdiff : (exampleTwoRotSdp ha hs).projA (X - (exampleTwoRotSdp ha hs).A.adjoint y) = 0 := by
    have ha1 : √a ^ 2 = a := Real.sq_sqrt ha.1
    have ha2 : √(1 - a) ^ 2 = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha.2)
    rw [StandardSdp.projA_eq_zero_iff, map_sub, sub_eq_zero]
    refine fin2_lp_ext ?_ ?_
    · rw [exampleTwoRotSdp_A_apply_zero, exampleTwoRotSdp_A_apply_zero,
        exampleTwoRotSdp_adjoint_apply, symm3_00, symm3_11, symm3_22]
      change _ = t + t + t; dsimp only [t]; ring
    · rw [exampleTwoRotSdp_A_apply_one, exampleTwoRotSdp_A_apply_one,
        exampleTwoRotSdp_adjoint_apply, symm3_02, symm3_12]
      have hy1 : y.ofLp 1 = u := rfl
      rw [hy1]
      have hsq : s * √(1 - a) * (u * s * √(1 - a)) + √a * (u * √a) =
          (s ^ 2 * √(1 - a) ^ 2 + √a ^ 2) * u := by ring
      rw [hsq, hs, ha1, ha2]; dsimp only [u]; ring
  rw [map_sub, sub_eq_zero, StandardSdp.projA_adjoint] at hdiff; exact hdiff

/-- Explicit formula for $\mathcal{P}_{\mathcal{A}^\perp} X = X - \mathcal{P}_{\mathcal{A}} X$. -/
theorem exampleTwoRotSdp_projAPerp {a s : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1)
    (X : SymmFrobenius (Fin 3)) :
    (exampleTwoRotSdp ha hs).projAPerp X =
      X - ((1 / 3 : ℝ) * (X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2)) • exampleTwoA₁ -
        (s * √(1 - a) * X.toMatrix 0 2 + √a * X.toMatrix 1 2) •
          symm3 0 0 (s * √(1 - a)) 0 (√a) 0 := by
  rw [StandardSdp.projAPerp_apply, exampleTwoRotSdp_projA ha hs X]; abel

private lemma exampleTwoSdp_projA_one (X : SymmFrobenius (Fin 3)) :
    exampleTwoSdp.projA X =
      ((1 / 3 : ℝ) * (X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2)) • exampleTwoA₁ +
        X.toMatrix 1 2 • exampleTwoA₂ := by
  have hs1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h := exampleTwoRotSdp_projA (a := 1) (s := 1) ⟨zero_le_one, le_rfl⟩ hs1 X
  simpa [exampleTwoRotSdp_one hs1, exampleTwoA₂_eq_symm3] using h

private lemma exampleTwoSdp_projAPerp_one (X : SymmFrobenius (Fin 3)) :
    exampleTwoSdp.projAPerp X =
      X - ((1 / 3 : ℝ) * (X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2)) • exampleTwoA₁ -
        X.toMatrix 1 2 • exampleTwoA₂ := by
  rw [StandardSdp.projAPerp_apply, exampleTwoSdp_projA_one]; abel

private lemma subsingleton_posPart_toMatrix {α : Type*} [Fintype α] [Subsingleton α]
    (X : SymmFrobenius α) (i j : α) : X.posPart.toMatrix i j = max (X.toMatrix i j) 0 := by
  classical
  have hX : X = diagSymm (fun _ ↦ X.toMatrix i j) := by
    ext a b; rw [Subsingleton.elim a i, Subsingleton.elim b i, Subsingleton.elim j i,
      toMatrix_diagSymm, Matrix.diagonal_apply_eq]
  conv_lhs => rw [hX, posPart_diagSymm]
  rw [toMatrix_diagSymm, Subsingleton.elim i j, Matrix.diagonal_apply_eq]

private lemma firstDirDeriv_posPart_subsingleton {α : Type*} [Fintype α] [Subsingleton α]
    (H W : SymmFrobenius α) (i j : α) :
    (firstDirDeriv SymmFrobenius.posPart H W).toMatrix i j =
      firstDirDeriv (fun x : ℝ ↦ max x 0) (H.toMatrix i j) (W.toMatrix i j) := by
  let eval : SymmFrobenius α →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.toMatrix i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h2 : HasFirstDirDeriv (fun x : ℝ ↦ max x 0) (H.toMatrix i j) (W.toMatrix i j)
      ((firstDirDeriv SymmFrobenius.posPart H W).toMatrix i j) := by
    refine ((hasFirstDirDeriv_posPart H W).continuousLinearMap_comp eval).congr'
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; congr 1
    change (H + t • W).posPart.toMatrix i j - H.posPart.toMatrix i j = _
    rw [subsingleton_posPart_toMatrix, subsingleton_posPart_toMatrix]
    simp [smul_eq_mul]
  exact h2.firstDirDeriv_eq.symm

private lemma firstDirDeriv_negPart_subsingleton {α : Type*} [Fintype α] [Subsingleton α]
    (H W : SymmFrobenius α) (i j : α) :
    (firstDirDeriv SymmFrobenius.negPart H W).toMatrix i j =
      firstDirDeriv (fun x : ℝ ↦ min x 0) (H.toMatrix i j) (W.toMatrix i j) := by
  have hsum := congrArg (fun M : SymmFrobenius α ↦ M.toMatrix i j)
    (firstDirDeriv_posPart_add_negPart H W)
  rw [map_add, Matrix.add_apply, firstDirDeriv_posPart_subsingleton H W i j,
    firstDirDeriv_max_zero] at hsum
  rw [firstDirDeriv_min_zero]; split_ifs at hsum ⊢ <;> linarith [max_add_min (W.toMatrix i j) 0]

private lemma diag_one_zero_neg_subsingleton {σ : ℝ} (hσ : 0 < σ) :
    Subsingleton {k : Fin 3 // (![1, 0, -σ] : Fin 3 → ℝ) k = 0} :=
  ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ by
    have hi1 : i = 1 := by
      rcases i with ⟨i, hlt⟩; interval_cases i
      · exact absurd hi (by norm_num)
      · rfl
      · exact absurd (by simpa using hi : -σ = 0) (neg_ne_zero.mpr hσ.ne')
    have hj1 : j = 1 := by
      rcases j with ⟨j, hlt⟩; interval_cases j
      · exact absurd hj (by norm_num)
      · rfl
      · exact absurd (by simpa using hj : -σ = 0) (neg_ne_zero.mpr hσ.ne')
    subst hi1; subst hj1; rfl⟩

private lemma posPart_principalSubmatrix_zero {σ : ℝ} (hσ : 0 < σ)
    (H : SymmFrobenius (Fin 3)) (a b : {k : Fin 3 // (![1, 0, -σ] : Fin 3 → ℝ) k = 0}) :
    (principalSubmatrix (fun k ↦ (![1, 0, -σ] : Fin 3 → ℝ) k = 0) H).posPart.toMatrix a b =
      max (H.toMatrix 1 1) 0 := by
  have hsub := diag_one_zero_neg_subsingleton hσ
  have ha : a = ⟨1, by simp⟩ := Subsingleton.elim _ _
  have hb : b = ⟨1, by simp⟩ := Subsingleton.elim _ _
  subst ha; subst hb; rw [subsingleton_posPart_toMatrix, toMatrix_principalSubmatrix_apply]

/-- First-order directional derivative $\Pi_+'(\bar{Z}; H)$ at
$\bar{Z} = \mathrm{diag}(1, 0, -\sigma)$ (`toy_2.tex:78-82`). -/
theorem exampleTwo_firstDirDeriv_posPart {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 3)) :
    firstDirDeriv SymmFrobenius.posPart (diagSymm ![1, 0, -σ]) H =
      symm3 (H.toMatrix 0 0) (H.toMatrix 0 1) (H.toMatrix 0 2 / (1 + σ))
        (max (H.toMatrix 1 1) 0) 0 0 := by
  rw [firstDirDeriv_posPart_diag]
  have hd0 : (0 : ℝ) < ![1, 0, -σ] 0 := by simp
  have hd1 : (![1, 0, -σ] : Fin 3 → ℝ) 1 = 0 := by simp
  have hd2 : (![1, 0, -σ] : Fin 3 → ℝ) 2 < 0 := by simp [hσ]
  have h00 : (posPartFirstDerivDiag ![1, 0, -σ] H).toMatrix 0 0 = H.toMatrix 0 0 :=
    toMatrix_posPartFirstDerivDiag_pos_nonneg _ _ hd0 hd0.le
  have h01 : (posPartFirstDerivDiag ![1, 0, -σ] H).toMatrix 0 1 = H.toMatrix 0 1 :=
    toMatrix_posPartFirstDerivDiag_pos_nonneg _ _ hd0 hd1.le
  have h02 : (posPartFirstDerivDiag ![1, 0, -σ] H).toMatrix 0 2 =
      H.toMatrix 0 2 / (1 + σ) := by
    rw [toMatrix_posPartFirstDerivDiag_pos_neg _ _ hd0 hd2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]; ring
  have h11 : (posPartFirstDerivDiag ![1, 0, -σ] H).toMatrix 1 1 =
      max (H.toMatrix 1 1) 0 := by
    rw [toMatrix_posPartFirstDerivDiag_zero_zero _ _ hd1 hd1,
      posPart_principalSubmatrix_zero hσ]
  have h12 : (posPartFirstDerivDiag ![1, 0, -σ] H).toMatrix 1 2 = 0 :=
    toMatrix_posPartFirstDerivDiag_zero_neg _ _ hd1 hd2
  have h22 : (posPartFirstDerivDiag ![1, 0, -σ] H).toMatrix 2 2 = 0 :=
    toMatrix_posPartFirstDerivDiag_neg_nonpos _ _ hd2 hd2.le
  apply symm3_ext
  · rw [symm3_00]; exact h00
  · rw [symm3_01]; exact h01
  · rw [symm3_02]; exact h02
  · rw [symm3_11]; exact h11
  · rw [symm3_12]; exact h12
  · rw [symm3_22]; exact h22

/-- First-order directional derivative $\Pi_-'(\bar{Z}; H)$ at
$\bar{Z} = \mathrm{diag}(1, 0, -\sigma)$ (`toy_2.tex:82-86`). -/
theorem exampleTwo_firstDirDeriv_negPart {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 3)) :
    firstDirDeriv SymmFrobenius.negPart (diagSymm ![1, 0, -σ]) H =
      symm3 0 0 (σ * H.toMatrix 0 2 / (1 + σ))
        (min (H.toMatrix 1 1) 0) (H.toMatrix 1 2) (H.toMatrix 2 2) := by
  have hsum := firstDirDeriv_posPart_add_negPart (diagSymm ![1, 0, -σ]) H
  rw [exampleTwo_firstDirDeriv_posPart hσ H] at hsum
  have hne : 1 + σ ≠ 0 := by linarith
  have entry := fun i j : Fin 3 ↦ congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix i j) hsum
  apply symm3_ext
  · have h := entry 0 0; rw [map_add, Matrix.add_apply, symm3_00] at h; rw [symm3_00]; linarith
  · have h := entry 0 1; rw [map_add, Matrix.add_apply, symm3_01] at h; rw [symm3_01]; linarith
  · have h := entry 0 2; rw [map_add, Matrix.add_apply, symm3_02] at h; rw [symm3_02]
    field_simp [hne] at h ⊢; linarith
  · have h := entry 1 1; rw [map_add, Matrix.add_apply, symm3_11] at h; rw [symm3_11]
    linarith [max_add_min (H.toMatrix 1 1) 0]
  · have h := entry 1 2; rw [map_add, Matrix.add_apply, symm3_12] at h; rw [symm3_12]; linarith
  · have h := entry 2 2; rw [map_add, Matrix.add_apply, symm3_22] at h; rw [symm3_22]; linarith

/-- Exact characterization of `coneC` for all `a ∈ [0, 1]` (`toy_2.tex:90-99`). -/
theorem exampleTwoRotSdp_mem_coneC_iff {a s σ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1)
    (hσ : 0 < σ) (H : SymmFrobenius (Fin 3)) :
    H ∈ (exampleTwoRotSdp ha hs).coneC (diagSymm ![1, 0, -σ]) ↔
      H.toMatrix 0 0 = -H.toMatrix 1 1 ∧ 0 ≤ H.toMatrix 1 1 ∧ H.toMatrix 0 2 = 0 ∧
        H.toMatrix 2 2 = 0 ∧ (a < 1 → H.toMatrix 1 2 = 0) := by
  rw [StandardSdp.mem_coneC_iff_proj, StandardSdp.projA_eq_zero_iff,
    StandardSdp.projAPerp_eq_zero_iff, exampleTwo_firstDirDeriv_posPart hσ H,
    exampleTwo_firstDirDeriv_negPart hσ H]
  refine ⟨fun ⟨hA, y, hy⟩ ↦ ?_, fun ⟨h00, h11, h02, h22, h12⟩ ↦ ⟨?_, ?_⟩⟩
  · have hy0 : y.ofLp 0 = 0 := by simpa using congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 0) hy
    have hmin : min (H.toMatrix 1 1) 0 = 0 := by
      simpa [hy0] using (congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 1) hy).symm
    have h11 : 0 ≤ H.toMatrix 1 1 := min_eq_right_iff.mp hmin
    have h22 : H.toMatrix 2 2 = 0 :=
      (by simpa [hy0] using (congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 2 2) hy).symm :
        H.toMatrix 2 2 = 0)
    have hA0 : H.toMatrix 0 0 + max (H.toMatrix 1 1) 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hA
    have h00 : H.toMatrix 0 0 = -H.toMatrix 1 1 := by rw [max_eq_left h11] at hA0; linarith
    have hA1 : 2 * (s * √(1 - a) * (H.toMatrix 0 2 / (1 + σ))) = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hA
    have hs1a_02 : s * √(1 - a) * H.toMatrix 0 2 = 0 := by
      have hne : 1 + σ ≠ 0 := by linarith
      have h' : (2 / (1 + σ)) * (s * √(1 - a) * H.toMatrix 0 2) = 0 := by
        field_simp [hne] at hA1 ⊢; linarith
      exact (mul_eq_zero.mp h').resolve_left (by positivity)
    have h_02_eq : σ * H.toMatrix 0 2 / (1 + σ) = y.ofLp 1 * s * √(1 - a) := by
      simpa using (congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 2) hy).symm
    have h_12_eq : H.toMatrix 1 2 = y.ofLp 1 * √a := by
      simpa using (congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 1 2) hy).symm
    have h02 : H.toMatrix 0 2 = 0 := by
      have hsq : (σ / (1 + σ)) * H.toMatrix 0 2 ^ 2 = 0 := calc
        (σ / (1 + σ)) * H.toMatrix 0 2 ^ 2 = (σ * H.toMatrix 0 2 / (1 + σ)) * H.toMatrix 0 2 := by
          ring
        _ = y.ofLp 1 * (s * √(1 - a) * H.toMatrix 0 2) := by rw [h_02_eq]; ring
        _ = 0 := by rw [hs1a_02, mul_zero]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (by positivity))
    refine ⟨h00, h11, h02, h22, fun ha_lt ↦ ?_⟩
    have hy1_prod : y.ofLp 1 * s * √(1 - a) = 0 := by rw [← h_02_eq, h02, mul_zero, zero_div]
    have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
    have hy1 : y.ofLp 1 = 0 := by
      rcases mul_eq_zero.mp hy1_prod with h | h
      · exact (mul_eq_zero.mp h).resolve_right hs_ne
      · exact absurd h (Real.sqrt_pos.mpr (sub_pos.mpr ha_lt)).ne'
    rw [h_12_eq, hy1, zero_mul]
  · ext i; fin_cases i
    · simp [h00, max_eq_left h11]
    · simp [h02]
  · by_cases ha1 : a = 1
    · refine ⟨WithLp.toLp 2 ![0, H.toMatrix 1 2], ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha1, h02, h22, min_eq_right h11]
    · refine ⟨0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [h02, h22, h12 (lt_of_le_of_ne ha.2 ha1), min_eq_right h11]

/-- Exact characterization of `coneT` for all `a ∈ [0, 1]` (`toy_2.tex:100-103`). -/
theorem exampleTwoRotSdp_mem_coneT_iff {a s σ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hs : s ^ 2 = 1)
    (hσ : 0 < σ) (H : SymmFrobenius (Fin 3)) :
    H ∈ (exampleTwoRotSdp ha hs).coneT σ (diagSymm ![1, 0, -σ]) ↔
      H.toMatrix 0 0 = -H.toMatrix 1 1 ∧ 0 ≤ H.toMatrix 1 1 ∧ H.toMatrix 0 2 = 0 ∧
        H.toMatrix 1 2 = 0 ∧ H.toMatrix 2 2 = 0 := by
  rw [StandardSdp.coneT_eq_coneC_inter_zero_blocks (exampleTwoRotSdp_isAlignedDiag ha hs hσ)]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq,
    exampleTwoRotSdp_mem_coneC_iff ha hs hσ]
  refine ⟨fun ⟨⟨h00, h11, h02, h22, _⟩, _, h24⟩ ↦
    ⟨h00, h11, h02, h24 1 2 rfl (by decide) (by simp [hσ]), h22⟩,
    fun ⟨h00, h11, h02, h12, h22⟩ ↦ ⟨⟨h00, h11, h02, h22, fun _ ↦ h12⟩, ?_, ?_⟩⟩
  · intro i j hi hj hnp
    have hj2 : j = 2 := by
      fin_cases j
      · exact absurd hj (by norm_num)
      · exact absurd (by decide) hnp
      · rfl
    subst hj2
    have hi1 : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (by simpa using hi : (0 : ℝ) < -σ) (by linarith)
    rcases hi1 with rfl | rfl
    · exact h02
    · exact h12
  · intro i j hi hpi hj
    have hj2 : j = 2 := by
      fin_cases j
      · exact absurd hj (by norm_num)
      · exact absurd hj (by norm_num)
      · rfl
    subst hj2
    have hi1 : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hpi
    rcases hi1 with rfl | rfl
    · exact h02
    · exact h12

/-- For `a ∈ [0, 1)`, `coneC = coneT` (so `coneC \ coneT = ∅`) (`toy_2.tex:92-105`). -/
theorem exampleTwoRotSdp_coneC_eq_coneT_of_lt_one {a s σ : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hs : s ^ 2 = 1) (hσ : 0 < σ) :
    ((exampleTwoRotSdp ⟨ha, ha1.le⟩ hs).coneC (diagSymm ![1, 0, -σ]) :
        Set (SymmFrobenius (Fin 3))) =
      (exampleTwoRotSdp ⟨ha, ha1.le⟩ hs).coneT σ (diagSymm ![1, 0, -σ]) := by
  ext H
  simp only [SetLike.mem_coe, exampleTwoRotSdp_mem_coneC_iff ⟨ha, ha1.le⟩ hs hσ,
    exampleTwoRotSdp_mem_coneT_iff ⟨ha, ha1.le⟩ hs hσ]; tauto

/-- For `a = 1`, `coneC` leaves `H_{23}` (`H.toMatrix 1 2`) free (`toy_2.tex:96-99`). -/
theorem exampleTwoSdp_mem_coneC_one_iff {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 3)) :
    H ∈ exampleTwoSdp.coneC (diagSymm ![1, 0, -σ]) ↔
      H.toMatrix 0 0 = -H.toMatrix 1 1 ∧ 0 ≤ H.toMatrix 1 1 ∧
        H.toMatrix 0 2 = 0 ∧ H.toMatrix 2 2 = 0 := by
  have hs1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h := exampleTwoRotSdp_mem_coneC_iff (a := 1) (s := 1) ⟨zero_le_one, le_rfl⟩ hs1 hσ H
  rw [exampleTwoRotSdp_one hs1] at h; simpa using h

/-- For `a = 1`, `H ∈ coneT ↔ H ∈ coneC ∧ H.toMatrix 1 2 = 0` (`toy_2.tex:100-105`). -/
theorem exampleTwoSdp_mem_coneT_one_iff {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 3)) :
    H ∈ exampleTwoSdp.coneT σ (diagSymm ![1, 0, -σ]) ↔
      H.toMatrix 0 0 = -H.toMatrix 1 1 ∧ 0 ≤ H.toMatrix 1 1 ∧ H.toMatrix 0 2 = 0 ∧
        H.toMatrix 1 2 = 0 ∧ H.toMatrix 2 2 = 0 := by
  have hs1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h := exampleTwoRotSdp_mem_coneT_iff (a := 1) (s := 1) ⟨zero_le_one, le_rfl⟩ hs1 hσ H
  rwa [exampleTwoRotSdp_one hs1] at h

end FirstOrderAnalysis

/-! ### 5. Second-order analysis for $a = 1$ and $\sigma$-scaling (`toy_2.tex:107-222`) -/

section SecondOrderAndSigmaScaling

/-- Parametrized direction $\bar{H} \in \mathcal{C}$ for $a = 1$ (`toy_2.tex:97`). -/
noncomputable def exampleTwoHbar (h₁₂ h₂₂ h₂₃ : ℝ) : SymmFrobenius (Fin 3) :=
  symm3 (-h₂₂) h₁₂ 0 h₂₂ h₂₃ 0

theorem exampleTwoHbar_mem_coneC {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    exampleTwoHbar h₁₂ h₂₂ h₂₃ ∈ exampleTwoSdp.coneC (diagSymm ![1, 0, -σ]) := by
  rw [exampleTwoSdp_mem_coneC_one_iff hσ]; simp [exampleTwoHbar, hh₂₂]

/-- Explicit $\Upsilon(\bar{Z}, \bar{H})$ at $a = 1$. -/
theorem exampleTwo_upsilon {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) :
    upsilon (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃) =
      symm3 0 0 0 (2 * h₁₂ ^ 2 - 2 / σ * h₂₃ ^ 2) 0 0 := by
  have hd1 : (![1, 0, -σ] : Fin 3 → ℝ) 1 = 0 := by simp
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ (![1, 0, -σ] : Fin 3 → ℝ) k ≠ 0),
      (1 / (![1, 0, -σ] : Fin 3 → ℝ) k) * (exampleTwoHbar h₁₂ h₂₂ h₂₃).toMatrix 1 k *
        (exampleTwoHbar h₁₂ h₂₂ h₂₃).toMatrix k 1 = h₁₂ ^ 2 - 1 / σ * h₂₃ ^ 2 := by
    have hf : Finset.univ.filter (fun k : Fin 3 ↦ (![1, 0, -σ] : Fin 3 → ℝ) k ≠ 0) = {0, 2} := by
      ext k; fin_cases k <;> simp [hσ.ne']
    rw [hf, Finset.sum_pair (by decide)]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, exampleTwoHbar,
      symm3_10, symm3_01, symm3_12, symm3_21]; ring
  apply symm3_ext <;> rw [toMatrix_upsilon_diag]
  · simp
  · simp
  · simp
  · simp only [hd1, and_self, ↓reduceIte, symm3_11]; rw [hsum]; ring
  · simp [hσ.ne']
  · simp [hσ.ne']

/-- Explicit $\mathcal{E}(\bar{Z}, \bar{H})$ (`toy_2.tex:110-113`). -/
theorem exampleTwo_calE {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    calE (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃) =
      symm3 0 0 (2 / (1 + σ) * h₁₂ * h₂₃) (2 * h₁₂ ^ 2) (2 / σ * h₂₂ * h₂₃) 0 := by
  let d : Fin 3 → ℝ := ![1, 0, -σ]
  let H := exampleTwoHbar h₁₂ h₂₂ h₂₃
  have hpos_eq : ∀ k, 0 < d k → k = 0 := fun k hk ↦ by
    rcases k with ⟨k, hlt⟩; interval_cases k
    · rfl
    · exact absurd hk (by simp [d])
    · exact absurd (by simpa [d] using hk : 0 < -σ) (by linarith)
  have hneg_eq : ∀ k, d k < 0 → k = 2 := fun k hk ↦ by
    rcases k with ⟨k, hlt⟩; interval_cases k
    · exact absurd hk (by simp [d])
    · exact absurd hk (by simp [d])
    · rfl
  have hpn : ∀ i j, (0 < d i ∧ d j < 0) ∨ (d i < 0 ∧ 0 < d j) → H.toMatrix i j = 0 := by
    rintro i j (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · rw [hpos_eq i hi, hneg_eq j hj]; rfl
    · rw [hneg_eq i hi, hpos_eq j hj]; rfl
  have hd0 : 0 < d 0 := by simp [d]
  have hd1 : d 1 = 0 := by simp [d]
  have hd2 : d 2 < 0 := by simp [d, hσ]
  have h01 : (calE (diagSymm d) H).toMatrix 0 1 = 0 := by
    rw [toMatrix_calE_diag_pos_zero d hpn hd0 hd1]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    have hneg := posPart_principalSubmatrix_zero hσ (-H) k ⟨1, hd1⟩
    rw [show ((-principalSubmatrix (fun m ↦ d m = 0) H).posPart).toMatrix k ⟨1, hd1⟩ =
      (principalSubmatrix (fun m ↦ d m = 0) (-H)).posPart.toMatrix k ⟨1, hd1⟩ from rfl, hneg]
    simp [H, exampleTwoHbar, hh₂₂]
  have h02 : (calE (diagSymm d) H).toMatrix 0 2 = 2 / (1 + σ) * h₁₂ * h₂₃ := by
    rw [toMatrix_calE_diag_pos_neg d hpn hd0 hd2]
    have hf : Finset.univ.filter (fun k : Fin 3 ↦ d k = 0) = {1} := by
      ext k; fin_cases k <;> simp [d, hσ.ne']
    rw [hf, Finset.sum_singleton]
    simp only [d, H, exampleTwoHbar, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val,
      symm3_01, symm3_12]; ring
  have h11 : (calE (diagSymm d) H).toMatrix 1 1 = 2 * h₁₂ ^ 2 := by
    rw [toMatrix_calE_diag_zero_zero d H hd1 hd1]
    have hf : Finset.univ.filter (fun k : Fin 3 ↦ 0 < d k) = {0} := by
      ext k; fin_cases k <;> simp [d, hσ.not_gt]
    rw [hf, Finset.sum_singleton]
    simp only [d, H, exampleTwoHbar, Fin.isValue, Matrix.cons_val_zero, symm3_10, symm3_01]; ring
  have h12 : (calE (diagSymm d) H).toMatrix 1 2 = 2 / σ * h₂₂ * h₂₃ := by
    rw [toMatrix_calE_diag_zero_neg d hpn hd1 hd2]
    have hu : (Finset.univ : Finset (Fin 1)).image
        (fun _ ↦ (⟨1, hd1⟩ : {k : Fin 3 // d k = 0})) = Finset.univ := by
      ext ⟨k, hk⟩; have hk1 : k = 1 := by
        rcases k with ⟨k, hlt⟩; interval_cases k
        · exact absurd hk (by norm_num [d])
        · rfl
        · exact absurd (by simpa [d] using hk : -σ = 0) (neg_ne_zero.mpr hσ.ne')
      subst hk1; simp
    rw [← hu, Finset.image_const Finset.univ_nonempty, Finset.sum_singleton,
      posPart_principalSubmatrix_zero hσ]
    simp only [d, H, exampleTwoHbar, Fin.isValue, Matrix.cons_val,
      symm3_11, symm3_12, max_eq_left hh₂₂]; ring
  have h00 : (calE (diagSymm d) H).toMatrix 0 0 = 0 := toMatrix_calE_diag_pos_pos d hpn hd0 hd0
  have h22 : (calE (diagSymm d) H).toMatrix 2 2 = 0 := toMatrix_calE_diag_neg_neg d hpn hd2 hd2
  apply symm3_ext
  · rw [symm3_00]; exact h00
  · rw [symm3_01]; exact h01
  · rw [symm3_02]; exact h02
  · rw [symm3_11]; exact h11
  · rw [symm3_12]; exact h12
  · rw [symm3_22]; exact h22

/-- Explicit $\mathcal{E}^\perp(\bar{Z}, \bar{H})$ (`toy_2.tex:114-118`). -/
theorem exampleTwo_calEP {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    calEP (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃) =
      symm3 0 0 (-(2 / (1 + σ) * h₁₂ * h₂₃)) (-(2 / σ * h₂₃ ^ 2)) (-(2 / σ * h₂₂ * h₂₃)) 0 := by
  have h := calE_add_calEP (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)
  rw [exampleTwo_calE hσ hh₂₂, exampleTwo_upsilon hσ] at h
  rw [eq_sub_of_add_eq' h, symm3_sub, symm3_inj]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Explicit $\Psi_{\mathrm{const}} = -\mathcal{P}_{\mathcal{A}}\mathcal{E} -
\mathcal{P}_{\mathcal{A}^\perp}\mathcal{E}^\perp$ at $a = 1$. -/
theorem exampleTwoSdp_opeP {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    exampleTwoSdp.opeP (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃) =
      symm3 (-(2 / 3 * h₁₂ ^ 2 + 2 / (3 * σ) * h₂₃ ^ 2)) 0 (2 / (1 + σ) * h₁₂ * h₂₃)
        (-(2 / 3 * h₁₂ ^ 2) + 4 / (3 * σ) * h₂₃ ^ 2) (-(2 / σ * h₂₂ * h₂₃))
        (-(2 / 3 * h₁₂ ^ 2 + 2 / (3 * σ) * h₂₃ ^ 2)) := by
  rw [StandardSdp.opeP_def, exampleTwoSdp_projA_one, exampleTwoSdp_projAPerp_one,
    exampleTwo_calE hσ hh₂₂, exampleTwo_calEP hσ hh₂₂, exampleTwoA₁_eq_symm3, exampleTwoA₂_eq_symm3]
  simp only [symm3_00, symm3_11, symm3_22, symm3_12, symm3_smul, symm3_add, symm3_sub, symm3_neg,
    symm3_inj]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma thetaPos_diag_11 {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (W : SymmFrobenius (Fin 3)) :
    (thetaPos (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃) W).toMatrix 1 1 =
      if 0 < h₂₂ then W.toMatrix 1 1 else if h₂₂ = 0 then max (W.toMatrix 1 1) 0 else 0 := by
  have hd1 : (![1, 0, -σ] : Fin 3 → ℝ) 1 = 0 := by simp
  have hsub := diag_one_zero_neg_subsingleton hσ
  rw [toMatrix_thetaPos_diag_zero_zero ![1, 0, -σ] _ W hd1 hd1,
    firstDirDeriv_posPart_subsingleton, firstDirDeriv_max_zero]
  simp only [toMatrix_principalSubmatrix_apply, exampleTwoHbar, symm3_11]
  rfl

private lemma thetaPos_exampleTwoHbar_symm3 {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂)
    (w₁₁ w₁₂ w₁₃ w₂₂ w₂₃ w₃₃ : ℝ) (hw₂₂ : 0 < h₂₂ ∨ 0 ≤ w₂₂) :
    thetaPos (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)
        (symm3 w₁₁ w₁₂ w₁₃ w₂₂ w₂₃ w₃₃) =
      symm3 w₁₁ w₁₂ (w₁₃ / (1 + σ)) w₂₂ 0 0 := by
  let Hbar := exampleTwoHbar h₁₂ h₂₂ h₂₃
  let W := symm3 w₁₁ w₁₂ w₁₃ w₂₂ w₂₃ w₃₃
  have hd0 : (0 : ℝ) < ![1, 0, -σ] 0 := by simp
  have hd1 : (![1, 0, -σ] : Fin 3 → ℝ) 1 = 0 := by simp
  have hd2 : (![1, 0, -σ] : Fin 3 → ℝ) 2 < 0 := by simp [hσ]
  have h00 : (thetaPos (diagSymm ![1, 0, -σ]) Hbar W).toMatrix 0 0 = w₁₁ := by
    rw [toMatrix_thetaPos_diag_pos_pos _ _ _ hd0 hd0]; simp [W]
  have h01 : (thetaPos (diagSymm ![1, 0, -σ]) Hbar W).toMatrix 0 1 = w₁₂ := by
    rw [toMatrix_thetaPos_diag_pos_zero _ _ _ hd0 hd1]; simp [W]
  have h02 : (thetaPos (diagSymm ![1, 0, -σ]) Hbar W).toMatrix 0 2 = w₁₃ / (1 + σ) := by
    rw [toMatrix_thetaPos_diag_pos_neg _ _ _ hd0 hd2]
    simp only [W, symm3_02, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val]; ring
  have h11 : (thetaPos (diagSymm ![1, 0, -σ]) Hbar W).toMatrix 1 1 = w₂₂ := by
    rw [thetaPos_diag_11 hσ]; simp only [W, symm3_11]
    rcases hw₂₂ with hpos | hw_nn
    · simp [hpos]
    · rcases eq_or_lt_of_le hh₂₂ with rfl | hpos
      · simp [max_eq_left hw_nn]
      · simp [hpos]
  have h12 : (thetaPos (diagSymm ![1, 0, -σ]) Hbar W).toMatrix 1 2 = 0 :=
    toMatrix_thetaPos_diag_zero_neg _ _ _ hd1 hd2
  have h22 : (thetaPos (diagSymm ![1, 0, -σ]) Hbar W).toMatrix 2 2 = 0 :=
    toMatrix_thetaPos_diag_neg_neg _ _ _ hd2 hd2
  apply symm3_ext
  · rw [symm3_00]; exact h00
  · rw [symm3_01]; exact h01
  · rw [symm3_02]; exact h02
  · rw [symm3_11]; exact h11
  · rw [symm3_12]; exact h12
  · rw [symm3_22]; exact h22

/-- Explicit local second-order limit map $\Psi(\bar{Z}; \bar{H})$ for $a = 1$ (`eq:toy2:mdvZ`).
Proved via `ProperCone.eq_proj_iff` on `P.coneKP` / `P.mem_coneKP_iff` for all `0 ≤ h₂₂`. -/
theorem exampleTwoSdp_mdvZ {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃) =
      symm3 (-(1 / σ * h₂₃ ^ 2)) 0 0 (1 / σ * h₂₃ ^ 2) (-(2 / σ * h₂₂ * h₂₃)) 0 := by
  let Zbar := diagSymm ![1, 0, -σ]
  let Hbar := exampleTwoHbar h₁₂ h₂₂ h₂₃
  let p := symm3 (-(1 / σ * h₂₃ ^ 2)) 0 0 (1 / σ * h₂₃ ^ 2) (-(2 / σ * h₂₂ * h₂₃)) 0
  let pX := symm3 (-(1 / σ * h₂₃ ^ 2)) 0 0 (1 / σ * h₂₃ ^ 2) 0 0
  let pS := (-(2 / σ * h₂₂ * h₂₃)) • exampleTwoA₂
  have hp_split : p = pX + pS := by
    dsimp only [p, pX,
      pS]; rw [exampleTwoA₂_eq_symm3]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpX_perp : exampleTwoSdp.projAPerp pX = pX := by
    rw [StandardSdp.projAPerp_apply,
      (exampleTwoSdp.projA_eq_zero_iff pX).mpr (by ext i; fin_cases i <;> simp [pX]), sub_zero]
  have hpS_A : exampleTwoSdp.projA pS = pS :=
    exampleTwoSdp.projA_eq_self_of_mem_range_adjoint ⟨WithLp.toLp 2 ![0, -(2 / σ * h₂₂ * h₂₃)], by
      dsimp only [pS]; rw [exampleTwoSdp_adjoint_apply, exampleTwoA₂_eq_symm3]
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rw [StandardSdp.mdvZ_def, eq_comm, ProperCone.eq_proj_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [StandardSdp.mem_coneKP_iff]; intro W
    set U := thetaPos Zbar Hbar W; set V := thetaNeg Zbar Hbar W
    have hinn : inner ℝ (exampleTwoSdp.projA U + exampleTwoSdp.projAPerp V) p =
        inner ℝ U pS + inner ℝ V pX := by
      rw [hp_split, inner_add_left, inner_add_right, inner_add_right,
        show inner ℝ (exampleTwoSdp.projA U) pX = 0 by
          rw [← hpX_perp, exampleTwoSdp.inner_projA_projAPerp],
        show inner ℝ (exampleTwoSdp.projAPerp V) pS = 0 by
          rw [← hpS_A, exampleTwoSdp.inner_projAPerp_projA],
        show inner ℝ (exampleTwoSdp.projA U) pS = inner ℝ U pS by
          rw [exampleTwoSdp.inner_projA_left, hpS_A],
        show inner ℝ (exampleTwoSdp.projAPerp V) pX = inner ℝ V pX by
          rw [exampleTwoSdp.inner_projAPerp_left, hpX_perp]]; ring
    have hU12 : U.toMatrix 1 2 = 0 :=
      toMatrix_thetaPos_diag_zero_neg ![1, 0, -σ] Hbar W (by simp) (by simp [hσ])
    have hUpS : inner ℝ U pS = 0 := by
      rw [real_inner_comm, show pS = symm3 0 0 0 0 (-(2 / σ * h₂₂ * h₂₃)) 0 by
        dsimp only [pS]; rw [exampleTwoA₂_eq_symm3]; ext i j; fin_cases i <;> fin_cases j <;> simp,
        inner_symm3, hU12]; ring
    have hV00 : V.toMatrix 0 0 = 0 :=
      toMatrix_thetaNeg_diag_pos_pos ![1, 0, -σ] Hbar W (by simp) (by simp)
    have hV11 : V.toMatrix 1 1 ≤ 0 := by
      have hd1 : (![1, 0, -σ] : Fin 3 → ℝ) 1 = 0 := by simp
      have hsub := diag_one_zero_neg_subsingleton hσ
      rw [show V = thetaNeg (diagSymm ![1, 0, -σ]) Hbar W from rfl,
        toMatrix_thetaNeg_diag_zero_zero ![1, 0, -σ] Hbar W hd1 hd1,
        firstDirDeriv_negPart_subsingleton, firstDirDeriv_min_zero]
      simp only [toMatrix_principalSubmatrix_apply, Hbar, exampleTwoHbar, symm3_11]
      rcases eq_or_lt_of_le hh₂₂ with rfl | hpos
      · simp
      · simp [hpos]
    have hVpX : inner ℝ V pX ≤ 0 := by
      rw [real_inner_comm, inner_symm3, hV00]; simp only [mul_zero, zero_mul, add_zero, zero_add]
      have hnn : 0 ≤ 1 / σ * h₂₃ ^ 2 := by positivity
      nlinarith
    linarith
  · rw [exampleTwoSdp_opeP hσ hh₂₂, symm3_sub, real_inner_comm, inner_symm3]
    simp only [symm3_00, symm3_01, symm3_02, symm3_11, symm3_12, symm3_22]; ring
  · rw [StandardSdp.coneKP_def, ProperCone.mem_polar_iff]; intro Y hY
    let W₀ := symm3 (-2 * h₁₂ ^ 2) 0 (2 / σ * h₁₂ * h₂₃) 0 0 (-(1 / σ * h₂₃ ^ 2))
    have hW₀_pos : thetaPos Zbar Hbar W₀ =
        symm3 (-2 * h₁₂ ^ 2) 0 (2 / σ * h₁₂ * h₂₃ / (1 + σ)) 0 0 0 :=
      thetaPos_exampleTwoHbar_symm3 hσ hh₂₂ _ _ _ _ _ _ (Or.inr le_rfl)
    have hW₀_neg : thetaNeg Zbar Hbar W₀ =
        symm3 0 0 (2 / (1 + σ) * h₁₂ * h₂₃) 0 0 (-(1 / σ * h₂₃ ^ 2)) := by
      have hsum := thetaPos_add_thetaNeg Zbar Hbar W₀
      rw [hW₀_pos] at hsum; rw [eq_sub_of_add_eq' hsum]
      have hne : 1 + σ ≠ 0 := by linarith
      dsimp only [W₀]
      rw [symm3_sub, symm3_inj]
      exact ⟨by ring, by ring, by field_simp [hσ.ne', hne]; ring, by ring, by ring, by ring⟩
    have hmem : exampleTwoSdp.opeP Zbar Hbar - p ∈ exampleTwoSdp.coneK Zbar Hbar := by
      rw [← SetLike.mem_coe, exampleTwoSdp.coneK_coe]
      refine subset_closure ⟨W₀, ?_⟩
      dsimp only [p]
      rw [exampleTwoSdp_projA_one, exampleTwoSdp_projAPerp_one, hW₀_pos, hW₀_neg,
        exampleTwoSdp_opeP hσ hh₂₂, exampleTwoA₁_eq_symm3, exampleTwoA₂_eq_symm3]
      simp only [symm3_00, symm3_11, symm3_22, symm3_12, symm3_smul, symm3_add, symm3_sub,
        symm3_inj]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    rw [real_inner_comm]; exact ProperCone.mem_polar_iff.mp hY _ hmem

/-- Primal component $\dot{X} = \Theta(\bar{Z}, \bar{H}; \Psi(\bar{Z}; \bar{H}))$ for $a = 1$
(`toy_2.tex:159-162, 174-177`). -/
theorem exampleTwoSdp_thetaPos_mdvZ {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    thetaPos (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)
        (exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)) =
      symm3 (-(1 / σ * h₂₃ ^ 2)) 0 0 (1 / σ * h₂₃ ^ 2) 0 0 := by
  rw [exampleTwoSdp_mdvZ hσ hh₂₂,
    thetaPos_exampleTwoHbar_symm3 hσ hh₂₂ _ _ _ _ _ _ (Or.inr (by positivity))]
  simp

/-- Dual component $\dot{S} = -\sigma^{-1} \Theta^\perp(\bar{Z}, \bar{H}; \Psi(\bar{Z}; \bar{H}))$
for $a = 1$ (`toy_2.tex:185-189, 217-221`). -/
theorem exampleTwoSdp_neg_inv_thetaNeg_mdvZ {σ h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    -(σ⁻¹) • thetaNeg (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)
        (exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)) =
      symm3 0 0 0 0 (2 / σ ^ 2 * h₂₂ * h₂₃) 0 := by
  have hsum := thetaPos_add_thetaNeg (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)
    (exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃))
  rw [exampleTwoSdp_thetaPos_mdvZ hσ hh₂₂, exampleTwoSdp_mdvZ hσ hh₂₂] at hsum
  rw [exampleTwoSdp_mdvZ hσ hh₂₂, eq_sub_of_add_eq' hsum, symm3_sub, symm3_smul, symm3_inj]
  exact ⟨by ring, by ring, by ring, by ring, by field_simp [hσ.ne']; ring, by ring⟩

/-- Updated direction $\bar{H}' = \Pi_+'(\bar{Z}; \bar{H}) + \frac{\sigma'}{\sigma}
\Pi_-'(\bar{Z}; \bar{H})$ (`toy_2.tex:204-210`, `eq:mdvZ-sigma:Hbar-prime`). -/
theorem exampleTwoHbar_sigma_update {σ σ' h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hh₂₂ : 0 ≤ h₂₂) :
    firstDirDeriv SymmFrobenius.posPart (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃) +
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart (diagSymm ![1, 0, -σ])
          (exampleTwoHbar h₁₂ h₂₂ h₂₃) =
      exampleTwoHbar h₁₂ h₂₂ (σ' / σ * h₂₃) := by
  rw [exampleTwo_firstDirDeriv_posPart hσ, exampleTwo_firstDirDeriv_negPart hσ]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [exampleTwoHbar, max_eq_left hh₂₂, min_eq_right hh₂₂]

/-- Primal $\sigma$-scaling law
$\dot{X}' = \frac{\sigma'}{\sigma} \dot{X}$ (`toy_2.tex:212-216`). -/
theorem exampleTwoSdp_thetaPos_sigma_update {σ σ' h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (hh₂₂ : 0 ≤ h₂₂) :
    let Hbar' := exampleTwoHbar h₁₂ h₂₂ (σ' / σ * h₂₃);
    thetaPos (diagSymm ![1, 0, -σ']) Hbar' (exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ']) Hbar') =
      (σ' / σ) • thetaPos (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)
        (exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)) := by
  dsimp only; rw [exampleTwoSdp_thetaPos_mdvZ hσ' hh₂₂, exampleTwoSdp_thetaPos_mdvZ hσ hh₂₂,
    symm3_smul, symm3_inj]
  exact ⟨by field_simp [hσ.ne', hσ'.ne'], by ring, by ring,
    by field_simp [hσ.ne', hσ'.ne'], by ring, by ring⟩

/-- Dual $\sigma$-scaling law $\dot{S}' = \frac{\sigma}{\sigma'} \dot{S}$ (`toy_2.tex:217-221`). -/
theorem exampleTwoSdp_neg_inv_thetaNeg_sigma_update {σ σ' h₁₂ h₂₂ h₂₃ : ℝ} (hσ : 0 < σ)
    (hσ' : 0 < σ') (hh₂₂ : 0 ≤ h₂₂) :
    let Hbar' := exampleTwoHbar h₁₂ h₂₂ (σ' / σ * h₂₃);
    -(σ'⁻¹) • thetaNeg (diagSymm ![1, 0, -σ']) Hbar'
        (exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ']) Hbar') =
      (σ / σ') • (-(σ⁻¹) • thetaNeg (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃)
        (exampleTwoSdp.mdvZ (diagSymm ![1, 0, -σ]) (exampleTwoHbar h₁₂ h₂₂ h₂₃))) := by
  dsimp only
  rw [exampleTwoSdp_neg_inv_thetaNeg_mdvZ hσ' hh₂₂,
    exampleTwoSdp_neg_inv_thetaNeg_mdvZ hσ hh₂₂, symm3_smul, symm3_inj]
  exact ⟨by ring, by ring, by ring, by ring, by field_simp [hσ.ne', hσ'.ne'], by ring⟩

end SecondOrderAndSigmaScaling

/-! ### 6. Joint non-vacuity witness (`a = 1, σ = 1, h₁₂ = 1, h₂₂ = 1, h₂₃ = 1`) -/

section NonVacuity

/-- Joint non-vacuity witness at `a = 1`, `σ = 1`, `h₁₂ = 1`, `h₂₂ = 1`, `h₂₃ = 1`:
`exampleTwoSdp` satisfies strict complementarity and alignment, `Hbar ∈ coneC \ coneT`, and
`mdvZ ≠ 0`. -/
theorem exampleTwoSdp_joint_nonvacuity :
    let Zbar := diagSymm ![1, 0, -(1 : ℝ)];
    let Hbar := exampleTwoHbar 1 1 1;
    exampleTwoSdp.HasStrictComplementarity ∧
      (exampleTwoSdp.conjOrth (exampleTwoQ (a := 1) (s := 1) ⟨zero_le_one, le_rfl⟩
        (one_pow 2))).IsAlignedDiag 1 Zbar (diagSymm ![1 / 2, 1 / 2, 0]) exampleTwoC
          (fun i : Fin 3 ↦ i ≠ 2) ![1, 0, -1] ∧
      Hbar ∈ (exampleTwoSdp.coneC Zbar : Set (SymmFrobenius (Fin 3))) \
        exampleTwoSdp.coneT 1 Zbar ∧
      exampleTwoSdp.mdvZ Zbar Hbar ≠ 0 := by
  refine ⟨exampleTwoSdp_hasStrictComplementarity,
    exampleTwoRotSdp_isAlignedDiag (a := 1) (s := 1) (σ := 1)
      ⟨zero_le_one, le_rfl⟩ (one_pow 2) zero_lt_one, ?_, ?_⟩
  · refine ⟨exampleTwoHbar_mem_coneC zero_lt_one zero_le_one, ?_⟩
    rw [exampleTwoSdp_mem_coneT_one_iff zero_lt_one]
    simp [exampleTwoHbar]
  · rw [exampleTwoSdp_mdvZ zero_lt_one zero_le_one]
    intro h0; have h00 := congrArg (fun M : SymmFrobenius _ ↦ M.toMatrix 0 0) h0; simp at h00

end NonVacuity

end Papers.arxiv_2602_20103
