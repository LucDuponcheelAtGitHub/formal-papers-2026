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

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Example I, Erratum 1 Counterexample, and Joint Non-Vacuity

Formalizes Section 10.1 (`sections/toy_1.tex`) of Kang & Yang (`arXiv:2602.20103v3`) under standard
Lean axioms, constructs the counterexample to the printed dual tangent cone sign in
`eq:soa:coneT-XS` (`sections/second_order_analysis.tex:472`), and establishes joint non-vacuity
of strict-complementarity alignment with nontrivial second-order drift.

## Formalization Notes

In `eq:soa:coneT-XS` (`prop:soa:coneT`, `sections/second_order_analysis.tex:472`), the paper
prints $H_{\alpha_0^D \alpha_0^D} \preceq 0$ for
$\mathcal{T}_S = \mathcal{T}_{\mathcal{S}_\star}(\bar{S})$.
`prop_soa_coneT_XS_printed_counterexample` refutes this printed sign on a $2 \times 2$
strictly complementary SDP with nonempty $\alpha_0^D$.
-/

public section

namespace Papers.arxiv_2602_20103

open Matrix (SymmFrobenius)
open scoped Matrix Pointwise

/-! ### 1. $2 \times 2$ symmetric matrix helpers -/

section Symm2Helpers

/-- Construct a $2 \times 2$ symmetric matrix `[[a, b], [b, c]]` in `SymmFrobenius (Fin 2)`. -/
def symm2 (a b c : ℝ) : SymmFrobenius (Fin 2) :=
  SymmFrobenius.ofIsSymm !![a, b; b, c] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

lemma symm2_def (a b c : ℝ) :
    symm2 a b c = SymmFrobenius.ofIsSymm !![a, b; b, c]
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl) := by rfl

@[simp] lemma toMatrix_symm2 (a b c : ℝ) : (symm2 a b c).toMatrix = !![a, b; b, c] := by
  rw [symm2_def, SymmFrobenius.toMatrix_ofIsSymm]

lemma eq_symm2 (X : SymmFrobenius (Fin 2)) :
    X = symm2 (X.toMatrix 0 0) (X.toMatrix 0 1) (X.toMatrix 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X.toMatrix_apply_comm]

private lemma symmFrob_fin2_eq {X Y : SymmFrobenius (Fin 2)}
    (h00 : X.toMatrix 0 0 = Y.toMatrix 0 0) (h01 : X.toMatrix 0 1 = Y.toMatrix 0 1)
    (h11 : X.toMatrix 1 1 = Y.toMatrix 1 1) : X = Y := by
  rw [eq_symm2 X, eq_symm2 Y, h00, h01, h11]

lemma symm2_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} :
    symm2 a₁ b₁ c₁ = symm2 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ by simpa using ⟨congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) h,
    congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 0 1) h,
    congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 1 1) h⟩,
    fun ⟨ha, hb, hc⟩ ↦ by subst ha; subst hb; subst hc; rfl⟩

@[simp] lemma symm2_zero : symm2 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma symm2_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    symm2 a₁ b₁ c₁ + symm2 a₂ b₂ c₂ = symm2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma symm2_neg (a b c : ℝ) : -symm2 a b c = symm2 (-a) (-b) (-c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma symm2_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    symm2 a₁ b₁ c₁ - symm2 a₂ b₂ c₂ = symm2 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma symm2_smul (r a b c : ℝ) : r • symm2 a b c = symm2 (r * a) (r * b) (r * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul]
@[simp] lemma diagSymm_fin2 (a c : ℝ) : diagSymm ![a, c] = symm2 a 0 c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma inner_symm2 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    inner ℝ (symm2 a₁ b₁ c₁) (symm2 a₂ b₂ c₂) = a₁ * a₂ + 2 * b₁ * b₂ + c₁ * c₂ := by
  rw [SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp; ring

private lemma symm2_dotProduct_mulVec (a b c : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((symm2 a b c).toMatrix *ᵥ x) = a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, toMatrix_symm2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

lemma symm2_posSemidef_iff (a b c : ℝ) :
    (symm2 a b c).toMatrix.PosSemidef ↔ 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hq⟩ ↦ ?_, fun ⟨ha, hc, hdet⟩ ↦ ⟨(symm2 a b c).isHermitian_toMatrix, fun x ↦ ?_⟩⟩
  · have h0 := hq ![1, 0]; have h1 := hq ![0, 1]
    simp only [star_trivial, symm2_dotProduct_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, zero_add] at h0 h1
    refine ⟨h0, h1, ?_⟩
    rcases eq_or_lt_of_le h0 with rfl | ha_pos
    · have ht := hq ![c + 1, -2 * b]
      simp only [star_trivial, symm2_dotProduct_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at ht
      have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      simp [hb0]
    · have ht := hq ![b, -a]
      simp only [star_trivial, symm2_dotProduct_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at ht
      nlinarith
  · rw [star_trivial, symm2_dotProduct_mulVec]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg b))
      subst hb; simp only [zero_mul, mul_zero, zero_add]; positivity
    · have hmul : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) =
          (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by ring
      have hnn : 0 ≤ (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * x 1 ^ 2 := by
        nlinarith [sq_nonneg (a * x 0 + b * x 1), sq_nonneg (x 1)]
      nlinarith

private lemma principalSubmatrix_singleton (p : Fin 2 → Prop) (k : Fin 2) (hpk : p k)
    (hpn : ∀ j, p j → j = k) (M : SymmFrobenius (Fin 2)) :
    principalSubmatrix p M = diagSymm (fun _ : {i // p i} ↦ M.toMatrix k k) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩; obtain rfl := hpn i hi; obtain rfl := hpn j hj; simp

private lemma posDef_principalSubmatrix_singleton (p : Fin 2 → Prop)
    (k : Fin 2) (hpk : p k) (hpn : ∀ j, p j → j = k) {M : SymmFrobenius (Fin 2)}
    (hpos : 0 < M.toMatrix k k) : (principalSubmatrix p M).toMatrix.PosDef := by
  rw [principalSubmatrix_singleton p k hpk hpn M, toMatrix_diagSymm, Matrix.posDef_diagonal_iff]
  exact fun _ ↦ hpos

private lemma posSemidef_principalSubmatrix_singleton_iff (p : Fin 2 → Prop)
    (k : Fin 2) (hpk : p k) (hpn : ∀ j, p j → j = k) (M : SymmFrobenius (Fin 2)) :
    (principalSubmatrix p M).toMatrix.PosSemidef ↔ 0 ≤ M.toMatrix k k := by
  rw [principalSubmatrix_singleton p k hpk hpn M, toMatrix_diagSymm, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h ↦ h ⟨k, hpk⟩, fun h _ ↦ h⟩

private lemma sum_subtype_singleton (p : Fin 2 → Prop) [Fintype {i // p i}] (k : Fin 2)
    (hpk : p k) (hpn : ∀ j, p j → j = k) (f : {i // p i} → ℝ) :
    ∑ i : {i // p i}, f i = f ⟨k, hpk⟩ := by
  let _ : Unique {i // p i} := ⟨⟨⟨k, hpk⟩⟩, fun a ↦ Subtype.ext (hpn a.1 a.2)⟩
  exact Fintype.sum_unique f

end Symm2Helpers

/-! ### 2. Example I (`toy_1.tex`): SDP data, projections, optimal sets, strict complementarity -/

section ExampleOneSetup

/-- Example I standard-form SDP (`eq:toy:example-1`):
$C = \mathrm{diag}(0, 1)$, $A_1 = \begin{pmatrix} 0 & 1 \\ 1 & -1 \end{pmatrix}$, $b = 0$. -/
noncomputable def exampleOneSdp : StandardSdp (Fin 2) (Fin 1) :=
  StandardSdp.ofFamily (fun _ ↦ symm2 0 1 (-1)) 0 (diagSymm ![0, 1])

lemma exampleOneSdp_def :
    exampleOneSdp = StandardSdp.ofFamily (fun _ ↦ symm2 0 1 (-1)) 0 (diagSymm ![0, 1]) := by rfl

/-- Rank-deficient optimal point $\bar{Z} = \mathrm{diag}(0, -\sigma)$ for Example I. -/
def exampleOneZbar (σ : ℝ) : SymmFrobenius (Fin 2) := diagSymm ![0, -σ]

lemma exampleOneZbar_def (σ : ℝ) : exampleOneZbar σ = diagSymm ![0, -σ] := by rfl

/-- First-order direction $\bar{H}(a, b) = \begin{pmatrix} a & b \\ b & -b \end{pmatrix}$
(`eq:toy1:Hbar`). -/
def exampleOneH (a b : ℝ) : SymmFrobenius (Fin 2) := symm2 a b (-b)

lemma exampleOneH_def (a b : ℝ) : exampleOneH a b = symm2 a b (-b) := by rfl

@[simp] theorem exampleOneSdp_A_apply (X : SymmFrobenius (Fin 2)) :
    (exampleOneSdp.A X).ofLp 0 = 2 * X.toMatrix 0 1 - X.toMatrix 1 1 := by
  rw [exampleOneSdp_def, StandardSdp.ofFamily_A_apply]
  nth_rw 1 [eq_symm2 X]; rw [inner_symm2]; ring

theorem exampleOneSdp_surjective_A : Function.Surjective exampleOneSdp.A := fun z ↦
  ⟨symm2 0 0 (-(z.ofLp 0)), by ext i; fin_cases i; simp⟩

@[simp] theorem exampleOneSdp_adjoint_apply (y : EuclideanSpace ℝ (Fin 1)) :
    exampleOneSdp.A.adjoint y = symm2 0 (y.ofLp 0) (-(y.ofLp 0)) := by
  rw [exampleOneSdp_def, StandardSdp.ofFamily_adjoint, Fin.sum_univ_one]; simp

theorem exampleOneSdp_projA_apply (X : SymmFrobenius (Fin 2)) :
    exampleOneSdp.projA X =
      symm2 0 ((2 * X.toMatrix 0 1 - X.toMatrix 1 1) / 3)
        (-(2 * X.toMatrix 0 1 - X.toMatrix 1 1) / 3) := by
  set c := (2 * X.toMatrix 0 1 - X.toMatrix 1 1) / 3
  have hmem : symm2 0 c (-c) ∈ LinearMap.range exampleOneSdp.A.adjoint :=
    ⟨WithLp.toLp 2 ![c], by simp⟩
  have hker : exampleOneSdp.A (X - symm2 0 c (-c)) = 0 := by
    ext i; fin_cases i
    change (exampleOneSdp.A (X - symm2 0 c (-c))).ofLp 0 = 0
    rw [map_sub, PiLp.sub_apply, exampleOneSdp_A_apply, exampleOneSdp_A_apply]; simp [c]; ring
  have hp : exampleOneSdp.projA (X - symm2 0 c (-c)) = 0 :=
    (exampleOneSdp.projA_eq_zero_iff _).mpr hker
  rw [map_sub, sub_eq_zero] at hp
  have heq := hp.trans (exampleOneSdp.projA_eq_self_of_mem_range_adjoint hmem)
  rwa [show -c = -(2 * X.toMatrix 0 1 - X.toMatrix 1 1) / 3 by dsimp [c]; ring] at heq

theorem exampleOneSdp_projAPerp_apply (X : SymmFrobenius (Fin 2)) :
    exampleOneSdp.projAPerp X =
      symm2 (X.toMatrix 0 0) ((X.toMatrix 0 1 + X.toMatrix 1 1) / 3)
        (2 * (X.toMatrix 0 1 + X.toMatrix 1 1) / 3) := by
  rw [exampleOneSdp.projAPerp_apply, exampleOneSdp_projA_apply]
  nth_rw 1 [eq_symm2 X]; rw [symm2_sub, symm2_inj]; refine ⟨by ring, by ring, by ring⟩

private lemma kkt_exampleOne_sc :
    exampleOneSdp.IsKktPoint (symm2 1 0 0) 0 (symm2 0 0 1) := by
  rw [exampleOneSdp.isKktPoint_iff]
  refine ⟨by ext i; fin_cases i; simp [exampleOneSdp_def],
    by rw [map_zero, zero_add]; simp [exampleOneSdp_def], by simp,
    ProperCone.mem_psdCone_iff.mpr ((symm2_posSemidef_iff 1 0 0).mpr (by norm_num)),
    ProperCone.mem_psdCone_iff.mpr ((symm2_posSemidef_iff 0 0 1).mpr (by norm_num))⟩

theorem exampleOneSdp_hasStrictComplementarity : exampleOneSdp.HasStrictComplementarity := by
  rw [exampleOneSdp.hasStrictComplementarity_iff]
  refine ⟨exampleOneSdp_surjective_A, symm2 1 0 0, 0, symm2 0 0 1, ?_⟩
  rw [exampleOneSdp.isStrictlyComplementary_iff]; refine ⟨kkt_exampleOne_sc, ?_⟩
  rw [show (symm2 1 0 0).toMatrix + (symm2 0 0 1).toMatrix = Matrix.diagonal ![1, 1] by
    ext i j; fin_cases i <;> fin_cases j <;> simp]
  exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

theorem mem_exampleOneSdp_primalOptSet_iff (X : SymmFrobenius (Fin 2)) :
    X ∈ exampleOneSdp.primalOptSet ↔ ∃ x ≥ 0, X = symm2 x 0 0 := by
  rw [exampleOneSdp.primalOptSet_eq_of_kkt (Xtilde := 0)
    (by ext i; fin_cases i; simp [exampleOneSdp_def]) kkt_exampleOne_sc]
  simp only [Set.mem_ofPred_eq, sub_zero, ProperCone.mem_psdCone_iff]
  refine ⟨fun ⟨hA, hpsd, hinner⟩ ↦ ?_, fun ⟨x, hx, hX⟩ ↦ ?_⟩
  · have hA0 : 2 * X.toMatrix 0 1 - X.toMatrix 1 1 = 0 := by
      have := congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 0 1) hA
      rw [exampleOneSdp_projA_apply] at this; simpa using this
    have h11 : X.toMatrix 1 1 = 0 := by nth_rw 1 [eq_symm2 X] at hinner; simpa using hinner
    have h01 : X.toMatrix 0 1 = 0 := by linarith
    have hX : X = symm2 (X.toMatrix 0 0) 0 0 := by nth_rw 1 [eq_symm2 X, h01, h11]
    rw [hX, symm2_posSemidef_iff] at hpsd; exact ⟨X.toMatrix 0 0, hpsd.1, hX⟩
  · rw [hX]; refine ⟨by rw [exampleOneSdp_projA_apply]; simp,
      (symm2_posSemidef_iff x 0 0).mpr ⟨hx, le_rfl, by norm_num⟩, by simp⟩

theorem mem_exampleOneSdp_dualOptSet_iff (S : SymmFrobenius (Fin 2)) :
    S ∈ exampleOneSdp.dualOptSet ↔ S = symm2 0 0 1 := by
  rw [exampleOneSdp.dualOptSet_eq_of_kkt kkt_exampleOne_sc]
  simp only [Set.mem_ofPred_eq, ProperCone.mem_psdCone_iff]
  refine ⟨fun ⟨hP, hpsd, hinner⟩ ↦ ?_, fun hS ↦ ?_⟩
  · have h00 : S.toMatrix 0 0 = 0 := by nth_rw 1 [eq_symm2 S] at hinner; simpa using hinner
    have hC : exampleOneSdp.C = symm2 0 0 1 := by simp [exampleOneSdp_def]
    have h01 : (S.toMatrix 0 1 + (S.toMatrix 1 1 - 1)) / 3 = 0 := by
      have := congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 0 1) hP
      rw [hC, show S - symm2 0 0 1 = symm2 (S.toMatrix 0 0) (S.toMatrix 0 1) (S.toMatrix 1 1 - 1)
        by nth_rw 1 [eq_symm2 S]; simp, exampleOneSdp_projAPerp_apply] at this
      simpa using this
    have hS_eq : S = symm2 0 (S.toMatrix 0 1) (S.toMatrix 1 1) := by nth_rw 1 [eq_symm2 S, h00]
    rw [hS_eq, symm2_posSemidef_iff] at hpsd
    have hb0 : S.toMatrix 0 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    rw [hS_eq, hb0, show S.toMatrix 1 1 = 1 by linarith]
  · subst hS; have hC : exampleOneSdp.C = symm2 0 0 1 := by simp [exampleOneSdp_def]
    refine ⟨by rw [hC, sub_self, map_zero], (symm2_posSemidef_iff 0 0 1).mpr (by norm_num), by simp⟩

theorem mem_exampleOneSdp_diffOptSet_iff (σ : ℝ) (Z : SymmFrobenius (Fin 2)) :
    Z ∈ exampleOneSdp.diffOptSet σ ↔ ∃ z ≥ 0, Z = symm2 z 0 (-σ) := by
  rw [exampleOneSdp.mem_diffOptSet_iff]
  refine ⟨?_, fun ⟨z, hz, hZ⟩ ↦ ⟨symm2 z 0 0, (mem_exampleOneSdp_primalOptSet_iff _).mpr
    ⟨z, hz, rfl⟩, symm2 0 0 1, (mem_exampleOneSdp_dualOptSet_iff _).mpr rfl, by rw [hZ]; simp⟩⟩
  rintro ⟨X, hX, S, hS, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_exampleOneSdp_primalOptSet_iff X).mp hX
  rw [(mem_exampleOneSdp_dualOptSet_iff S).mp hS]; exact ⟨x, hx, by simp⟩

theorem exampleOneSdp_isAlignedDiag {σ : ℝ} (hσ : 0 < σ) :
    exampleOneSdp.IsAlignedDiag σ (exampleOneZbar σ) (symm2 1 0 0) (symm2 0 0 1)
      (fun i ↦ i = 0) ![0, -σ] where
  surjective_A := exampleOneSdp_surjective_A
  sigma_pos := hσ
  Xsc_mem := (mem_exampleOneSdp_primalOptSet_iff _).mpr ⟨1, zero_le_one, rfl⟩
  Ssc_mem := (mem_exampleOneSdp_dualOptSet_iff _).mpr rfl
  Zbar_eq := exampleOneZbar_def σ
  Zbar_mem := (mem_exampleOneSdp_diffOptSet_iff σ _).mpr ⟨0, le_rfl, by simp [exampleOneZbar_def]⟩
  d_nonneg_of_isP i hi := by subst hi; simp
  d_nonpos_of_not_isP i hi := by fin_cases i <;> [exact absurd rfl hi; simp [hσ.le]]
  Xsc_posDef := posDef_principalSubmatrix_singleton (fun i ↦ i = 0) 0 rfl (fun _ hj ↦ hj)
    (by norm_num)
  Xsc_zero i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  Ssc_posDef := posDef_principalSubmatrix_singleton (fun i ↦ ¬ i = 0) 1 (by simp)
    (fun j hj ↦ by fin_cases j <;> simp_all) (by norm_num)
  Ssc_zero i j hij := by fin_cases i <;> fin_cases j <;> simp_all

end ExampleOneSetup

/-! ### 3. First-order directional derivatives, $\mathcal{C}$, and $\mathcal{T}$ -/

section FirstOrderCones

private lemma principalSubmatrix_fin1_zero_posPart (p : Fin 2 → Prop) [Fintype {i // p i}]
    (hp0 : p 0) (hp1 : ¬ p 1) (H : SymmFrobenius (Fin 2)) :
    (principalSubmatrix p H).posPart.toMatrix ⟨0, hp0⟩ ⟨0, hp0⟩ = max (H.toMatrix 0 0) 0 := by
  classical
  rw [principalSubmatrix_singleton p 0 hp0
      (fun j hj ↦ by fin_cases j <;> [rfl; exact absurd hj hp1]) H,
    posPart_diagSymm, toMatrix_diagSymm, Matrix.diagonal_apply_eq]

private lemma principalSubmatrix_fin1_zero_negPart (p : Fin 2 → Prop) [Fintype {i // p i}]
    (hp0 : p 0) (hp1 : ¬ p 1) (H : SymmFrobenius (Fin 2)) :
    (principalSubmatrix p H).negPart.toMatrix ⟨0, hp0⟩ ⟨0, hp0⟩ = min (H.toMatrix 0 0) 0 := by
  classical
  rw [principalSubmatrix_singleton p 0 hp0
      (fun j hj ↦ by fin_cases j <;> [rfl; exact absurd hj hp1]) H,
    negPart_diagSymm, toMatrix_diagSymm, Matrix.diagonal_apply_eq]

theorem firstDirDeriv_posPart_exampleOneZbar {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 2)) :
    firstDirDeriv SymmFrobenius.posPart (exampleOneZbar σ) H =
      symm2 (max (H.toMatrix 0 0) 0) 0 0 := by
  rw [exampleOneZbar_def, firstDirDeriv_posPart_diag]
  have hd0 : (![0, -σ] : Fin 2 → ℝ) 0 = 0 := rfl
  have hd1 : (![0, -σ] : Fin 2 → ℝ) 1 < 0 := by simp [hσ]
  refine symmFrob_fin2_eq ?_ ?_ ?_
  · rw [toMatrix_posPartFirstDerivDiag_zero_zero ![0, -σ] H hd0 hd0]
    simpa using principalSubmatrix_fin1_zero_posPart _ hd0 (by simp [hσ.ne']) H
  · simp [toMatrix_posPartFirstDerivDiag_zero_neg ![0, -σ] H hd0 hd1]
  · simp [toMatrix_posPartFirstDerivDiag_neg_nonpos ![0, -σ] H hd1 hd1.le]

theorem firstDirDeriv_negPart_exampleOneZbar {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 2)) :
    firstDirDeriv SymmFrobenius.negPart (exampleOneZbar σ) H =
      symm2 (min (H.toMatrix 0 0) 0) (H.toMatrix 0 1) (H.toMatrix 1 1) := by
  rw [exampleOneZbar_def, firstDirDeriv_negPart_diag]
  have hd0 : (![0, -σ] : Fin 2 → ℝ) 0 = 0 := rfl
  have hd1 : (![0, -σ] : Fin 2 → ℝ) 1 < 0 := by simp [hσ]
  refine symmFrob_fin2_eq ?_ ?_ ?_
  · rw [toMatrix_negPartFirstDerivDiag_zero_zero ![0, -σ] H hd0 hd0]
    simpa using principalSubmatrix_fin1_zero_negPart _ hd0 (by simp [hσ.ne']) H
  · simp [toMatrix_negPartFirstDerivDiag_zero_neg ![0, -σ] H hd0 hd1]
  · simp [toMatrix_negPartFirstDerivDiag_neg_nonpos ![0, -σ] H hd1 hd1.le]

theorem mem_exampleOneSdp_coneC_iff {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 2)) :
    H ∈ exampleOneSdp.coneC (exampleOneZbar σ) ↔ ∃ a b : ℝ, 0 ≤ a ∧ H = exampleOneH a b := by
  rw [exampleOneSdp.mem_coneC_iff_proj, firstDirDeriv_posPart_exampleOneZbar hσ,
    firstDirDeriv_negPart_exampleOneZbar hσ, exampleOneSdp_projA_apply,
    exampleOneSdp_projAPerp_apply]
  simp only [toMatrix_symm2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero, zero_div, neg_zero, symm2_zero, true_and]
  rw [← symm2_zero, symm2_inj]
  refine ⟨fun ⟨hmin, hsum, _⟩ ↦ ?_, fun ⟨a, b, ha, hH⟩ ↦ by rw [hH]; simp [exampleOneH_def, ha]⟩
  have ha : 0 ≤ H.toMatrix 0 0 := min_eq_right_iff.mp hmin
  have hb : H.toMatrix 1 1 = -H.toMatrix 0 1 := by linarith
  refine ⟨H.toMatrix 0 0, H.toMatrix 0 1, ha, ?_⟩
  rw [exampleOneH_def]; nth_rw 1 [eq_symm2 H]; rw [hb]

theorem exampleOneH_mem_coneC_iff {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    exampleOneH a b ∈ exampleOneSdp.coneC (exampleOneZbar σ) ↔ 0 ≤ a := by
  rw [mem_exampleOneSdp_coneC_iff hσ]
  refine ⟨?_, fun ha ↦ ⟨a, b, ha, rfl⟩⟩
  rintro ⟨a', b', ha', h⟩; rw [exampleOneH_def, exampleOneH_def, symm2_inj] at h; linarith [h.1]

theorem mem_exampleOneSdp_coneT_iff {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 2)) :
    H ∈ exampleOneSdp.coneT σ (exampleOneZbar σ) ↔ ∃ a : ℝ, 0 ≤ a ∧ H = symm2 a 0 0 := by
  rw [exampleOneSdp.coneT_eq_coneC_inter_zero_blocks (exampleOneSdp_isAlignedDiag hσ)]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq,
    mem_exampleOneSdp_coneC_iff hσ]
  refine ⟨?_, fun ⟨a, ha, hH⟩ ↦ ⟨⟨a, 0, ha, by rw [hH, exampleOneH_def, neg_zero]⟩,
    fun i j hi _ _ ↦ by fin_cases i <;> [simp at hi; simp [hσ.not_gt] at hi],
    fun i j _ hi hj ↦ by
      subst hi; have hj1 : j = 1 := by fin_cases j <;> [simp at hj; rfl]
      subst hj1; rw [hH]; simp⟩⟩
  rintro ⟨⟨a, b, ha, rfl⟩, _, h24⟩
  have hb : b = 0 := by simpa [exampleOneH_def] using h24 0 1 rfl rfl (by simp [hσ])
  exact ⟨a, ha, by simp [exampleOneH_def, hb]⟩

theorem exampleOneH_mem_coneT_iff {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    exampleOneH a b ∈ exampleOneSdp.coneT σ (exampleOneZbar σ) ↔ 0 ≤ a ∧ b = 0 := by
  rw [mem_exampleOneSdp_coneT_iff hσ, exampleOneH_def]
  refine ⟨fun ⟨a', ha', h⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ⟨a, ha, by subst hb; simp⟩⟩
  rw [symm2_inj] at h; exact ⟨h.1 ▸ ha', h.2.1⟩

end FirstOrderCones

/-! ### 4. Second-order operators, cones $\mathcal{K}, \mathcal{K}^\circ$, $\Psi, \Phi_X, \Phi_S$,
and $\sigma$ scaling -/

section SecondOrderCalculations

private lemma exampleOne_hpn {σ : ℝ} (hσ : 0 < σ) (H : SymmFrobenius (Fin 2)) :
    ∀ i j : Fin 2, (0 < (![0, -σ] : Fin 2 → ℝ) i ∧ (![0, -σ] : Fin 2 → ℝ) j < 0) ∨
      ((![0, -σ] : Fin 2 → ℝ) i < 0 ∧ 0 < (![0, -σ] : Fin 2 → ℝ) j) → H.toMatrix i j = 0 := by
  intro i j h; rcases h with ⟨hi, _⟩ | ⟨_, hj⟩
  · fin_cases i <;> [simp at hi; simp [hσ.not_gt] at hi]
  · fin_cases j <;> [simp at hj; simp [hσ.not_gt] at hj]

theorem upsilon_exampleOne {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    upsilon (exampleOneZbar σ) (exampleOneH a b) = symm2 (-2 * b ^ 2 / σ) 0 0 := by
  rw [exampleOneZbar_def, exampleOneH_def]
  refine symmFrob_fin2_eq ?_ ?_ ?_ <;> rw [toMatrix_upsilon_diag]
  · simp only [Matrix.cons_val_zero, and_self, ↓reduceIte, toMatrix_symm2, Matrix.of_apply]
    rw [Finset.sum_filter, Fin.sum_univ_two]; simp [hσ.ne']; ring
  · simp [hσ.ne']
  · simp [hσ.ne']

theorem calE_exampleOne {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    calE (exampleOneZbar σ) (exampleOneH a b) = symm2 0 (2 * a * b / σ) 0 := by
  rw [exampleOneZbar_def]
  have hpn := exampleOne_hpn hσ (exampleOneH a b)
  have hd0 : (![0, -σ] : Fin 2 → ℝ) 0 = 0 := rfl
  have hd1 : (![0, -σ] : Fin 2 → ℝ) 1 < 0 := by simp [hσ]
  refine symmFrob_fin2_eq ?_ ?_ ?_
  · rw [toMatrix_calE_diag_zero_zero _ _ hd0 hd0]
    simp only [toMatrix_symm2, Matrix.of_apply, Matrix.cons_val_zero]
    rw [Finset.sum_filter, Fin.sum_univ_two]; simp [hσ.not_gt]
  · rw [toMatrix_calE_diag_zero_neg _ hpn hd0 hd1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg, toMatrix_symm2,
      Matrix.of_apply, Matrix.cons_val_zero]
    rw [sum_subtype_singleton _ 0 hd0 (fun j hj ↦ by fin_cases j <;> [rfl; simp [hσ.ne'] at hj])]
    rw [principalSubmatrix_fin1_zero_posPart _ hd0 (by simp [hσ.ne'])]
    simp [exampleOneH_def, max_eq_left ha]; ring
  · rw [toMatrix_calE_diag_neg_neg _ hpn hd1 hd1]; simp

theorem calEP_exampleOne {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    calEP (exampleOneZbar σ) (exampleOneH a b) =
      symm2 (-2 * b ^ 2 / σ) (-2 * a * b / σ) 0 := by
  have hsum := calE_add_calEP (exampleOneZbar σ) (exampleOneH a b)
  rw [calE_exampleOne hσ ha b, upsilon_exampleOne hσ a b] at hsum
  rw [eq_sub_of_add_eq' hsum, symm2_sub, symm2_inj]; refine ⟨by ring, by ring, by ring⟩

theorem opeP_exampleOne {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    exampleOneSdp.opeP (exampleOneZbar σ) (exampleOneH a b) =
      symm2 (2 * b ^ 2 / σ) (-2 * a * b / (3 * σ)) (8 * a * b / (3 * σ)) := by
  rw [exampleOneSdp.opeP_def, calE_exampleOne hσ ha b, calEP_exampleOne hσ ha b,
    exampleOneSdp_projA_apply, exampleOneSdp_projAPerp_apply]
  simp only [toMatrix_symm2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [symm2_neg, symm2_sub, symm2_inj]; refine ⟨by ring, by ring, by ring⟩

private lemma thetaPos_exampleOne_diag {σ : ℝ} (hσ : 0 < σ) (a b : ℝ)
    (W : SymmFrobenius (Fin 2)) :
    thetaPos (exampleOneZbar σ) (exampleOneH a b) W =
      symm2 ((firstDirDeriv SymmFrobenius.posPart
        (principalSubmatrix (fun m ↦ (![0, -σ] : Fin 2 → ℝ) m = 0) (exampleOneH a b))
        (principalSubmatrix (fun m ↦ (![0, -σ] : Fin 2 → ℝ) m = 0) W)).toMatrix
          ⟨0, rfl⟩ ⟨0, rfl⟩) 0 0 := by
  rw [exampleOneZbar_def]
  have hd0 : (![0, -σ] : Fin 2 → ℝ) 0 = 0 := rfl
  have hd1 : (![0, -σ] : Fin 2 → ℝ) 1 < 0 := by simp [hσ]
  refine symmFrob_fin2_eq ?_ ?_ ?_
  · rw [toMatrix_thetaPos_diag_zero_zero (![0, -σ] : Fin 2 → ℝ) (exampleOneH a b) W hd0 hd0]; simp
  · rw [toMatrix_thetaPos_diag_zero_neg (![0, -σ] : Fin 2 → ℝ) (exampleOneH a b) W hd0 hd1]; simp
  · rw [toMatrix_thetaPos_diag_neg_neg (![0, -σ] : Fin 2 → ℝ) (exampleOneH a b) W hd1 hd1]; simp

theorem thetaPos_exampleOne_pos {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (W : SymmFrobenius (Fin 2)) :
    thetaPos (exampleOneZbar σ) (exampleOneH a b) W = symm2 (W.toMatrix 0 0) 0 0 := by
  rw [thetaPos_exampleOne_diag hσ]
  have hH : principalSubmatrix (fun m ↦ (![0, -σ] : Fin 2 → ℝ) m = 0) (exampleOneH a b) =
      diagSymm (fun _ ↦ a) := by
    rw [principalSubmatrix_singleton (fun m ↦ (![0, -σ] : Fin 2 → ℝ) m = 0) 0 rfl
      (fun j hj ↦ by fin_cases j <;> [rfl; simp [hσ.ne'] at hj])]; simp [exampleOneH_def]
  rw [hH, firstDirDeriv_posPart_diag, toMatrix_posPartFirstDerivDiag_pos_nonneg _ _ ha ha.le]; simp

theorem thetaNeg_exampleOne_pos {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (W : SymmFrobenius (Fin 2)) :
    thetaNeg (exampleOneZbar σ) (exampleOneH a b) W =
      symm2 0 (W.toMatrix 0 1) (W.toMatrix 1 1) := by
  have h := thetaPos_add_thetaNeg (exampleOneZbar σ) (exampleOneH a b) W
  rw [thetaPos_exampleOne_pos hσ ha b W] at h
  rw [eq_sub_of_add_eq' h]; nth_rw 1 [eq_symm2 W]; simp

theorem coneK_exampleOne_pos {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (exampleOneSdp.coneK (exampleOneZbar σ) (exampleOneH a b) : Set (SymmFrobenius (Fin 2))) =
      {Y | ∃ t : ℝ, Y = symm2 0 t (2 * t)} := by
  rw [exampleOneSdp.coneK_coe]
  have hr : Set.range (fun W : SymmFrobenius (Fin 2) ↦
      exampleOneSdp.projA (thetaPos (exampleOneZbar σ) (exampleOneH a b) W) +
        exampleOneSdp.projAPerp (thetaNeg (exampleOneZbar σ) (exampleOneH a b) W)) =
      {Y | ∃ t : ℝ, Y = symm2 0 t (2 * t)} := by
    ext Y; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨t, hY⟩ ↦ ⟨symm2 0 0 (3 * t), ?_⟩⟩
    · rintro ⟨W, rfl⟩
      rw [thetaPos_exampleOne_pos hσ ha b W, thetaNeg_exampleOne_pos hσ ha b W,
        exampleOneSdp_projA_apply, exampleOneSdp_projAPerp_apply]
      refine ⟨(W.toMatrix 0 1 + W.toMatrix 1 1) / 3, ?_⟩
      rw [symm2_add, symm2_inj]; exact ⟨by simp, by simp, by simp; ring⟩
    · rw [thetaPos_exampleOne_pos hσ ha b, thetaNeg_exampleOne_pos hσ ha b,
        exampleOneSdp_projA_apply, exampleOneSdp_projAPerp_apply, hY]
      rw [symm2_add, symm2_inj]; exact ⟨by simp, by simp, by simp; ring⟩
  rw [hr, show {Y : SymmFrobenius (Fin 2) | ∃ t : ℝ, Y = symm2 0 t (2 * t)} =
      {Y | Y.toMatrix 0 0 = 0 ∧ Y.toMatrix 1 1 = 2 * Y.toMatrix 0 1} from by
    ext Y; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, hY⟩ ↦ by rw [hY]; simp,
      fun ⟨h00, h11⟩ ↦ ⟨Y.toMatrix 0 1, by nth_rw 1 [eq_symm2 Y]; rw [h00, h11]⟩⟩]
  exact ((isClosed_eq (SymmFrobenius.continuous_toMatrix_apply 0 0) continuous_const).inter
    (isClosed_eq (SymmFrobenius.continuous_toMatrix_apply 1 1)
      (continuous_const.mul (SymmFrobenius.continuous_toMatrix_apply 0 1)))).closure_eq

theorem proj_coneK_opeP_exampleOne_pos {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (exampleOneSdp.coneK (exampleOneZbar σ) (exampleOneH a b)).proj
        (exampleOneSdp.opeP (exampleOneZbar σ) (exampleOneH a b)) =
      symm2 0 (2 * a * b / (3 * σ)) (4 * a * b / (3 * σ)) := by
  symm; rw [ProperCone.eq_proj_iff_inner_le_zero, opeP_exampleOne hσ ha.le b]
  refine ⟨?_, fun Y hY ↦ ?_⟩
  · rw [← SetLike.mem_coe, coneK_exampleOne_pos hσ ha b]
    change ∃ t : ℝ, symm2 0 (2 * a * b / (3 * σ)) (4 * a * b / (3 * σ)) = symm2 0 t (2 * t)
    exact ⟨2 * a * b / (3 * σ), by rw [symm2_inj]; refine ⟨rfl, rfl, by ring⟩⟩
  · rw [← SetLike.mem_coe, coneK_exampleOne_pos hσ ha b] at hY
    obtain ⟨t, rfl⟩ := hY; rw [symm2_sub, symm2_sub, inner_symm2]
    linarith [show (2 * b ^ 2 / σ - 0) * (0 - 0) +
        2 * (-2 * a * b / (3 * σ) - 2 * a * b / (3 * σ)) * (t - 2 * a * b / (3 * σ)) +
        (8 * a * b / (3 * σ) - 4 * a * b / (3 * σ)) * (2 * t - 4 * a * b / (3 * σ)) = 0 by ring]

theorem thetaPos_exampleOne_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) (W : SymmFrobenius (Fin 2)) :
    thetaPos (exampleOneZbar σ) (exampleOneH 0 b) W = symm2 (max (W.toMatrix 0 0) 0) 0 0 := by
  rw [thetaPos_exampleOne_diag hσ]
  have hH : principalSubmatrix (fun m ↦ (![0, -σ] : Fin 2 → ℝ) m = 0) (exampleOneH 0 b) = 0 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by fin_cases i <;> [rfl; simp [hσ.ne'] at hi]
    have hj0 : j = 0 := by fin_cases j <;> [rfl; simp [hσ.ne'] at hj]
    subst hi0; subst hj0; simp [exampleOneH_def]
  have hW : principalSubmatrix (fun m ↦ (![0, -σ] : Fin 2 → ℝ) m = 0) W =
      diagSymm (fun _ ↦ W.toMatrix 0 0) :=
    principalSubmatrix_singleton (fun m ↦ (![0, -σ] : Fin 2 → ℝ) m = 0) 0 rfl
      (fun j hj ↦ by fin_cases j <;> [rfl; simp [hσ.ne'] at hj]) W
  have hderiv : firstDirDeriv SymmFrobenius.posPart
      (0 : SymmFrobenius {m : Fin 2 // (![0, -σ] : Fin 2 → ℝ) m = 0})
      (diagSymm (fun _ ↦ W.toMatrix 0 0)) = diagSymm (fun _ ↦ max (W.toMatrix 0 0) 0) :=
    HasFirstDirDeriv.firstDirDeriv_eq <| tendsto_const_nhds.congr' <|
      Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [zero_add, SymmFrobenius.posPart_zero, sub_zero]
        have hsm : t • diagSymm (fun _ : {m : Fin 2 // (![0, -σ] : Fin 2 → ℝ) m = 0} ↦
            W.toMatrix 0 0) = diagSymm (fun _ ↦ t * W.toMatrix 0 0) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy, smul_eq_mul]
        rw [hsm, posPart_diagSymm]
        ext x y; by_cases hxy : x = y
        · subst hxy
          rw [map_smul, Matrix.smul_apply, smul_eq_mul, toMatrix_diagSymm,
            Matrix.diagonal_apply_eq, toMatrix_diagSymm, Matrix.diagonal_apply_eq]
          rw [show max (t * W.toMatrix 0 0) 0 = t * max (W.toMatrix 0 0) 0 by
            simpa [mul_zero] using (mul_max_of_nonneg (W.toMatrix 0 0) 0 ht.le).symm,
            inv_mul_cancel_left₀ ht.ne']
        · simp [hxy]
  rw [hH, hW, hderiv]; simp

theorem thetaNeg_exampleOne_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) (W : SymmFrobenius (Fin 2)) :
    thetaNeg (exampleOneZbar σ) (exampleOneH 0 b) W =
      symm2 (min (W.toMatrix 0 0) 0) (W.toMatrix 0 1) (W.toMatrix 1 1) := by
  have h := thetaPos_add_thetaNeg (exampleOneZbar σ) (exampleOneH 0 b) W
  rw [thetaPos_exampleOne_zero hσ b W] at h
  rw [eq_sub_of_add_eq' h]; nth_rw 1 [eq_symm2 W]; rw [symm2_sub, symm2_inj]
  refine ⟨by linarith [max_add_min (W.toMatrix 0 0) 0], by ring, by ring⟩

theorem coneK_exampleOne_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    (exampleOneSdp.coneK (exampleOneZbar σ) (exampleOneH 0 b) : Set (SymmFrobenius (Fin 2))) =
      {Y | ∃ s t : ℝ, s ≤ 0 ∧ Y = symm2 s t (2 * t)} := by
  rw [exampleOneSdp.coneK_coe]
  have hr : Set.range (fun W : SymmFrobenius (Fin 2) ↦
      exampleOneSdp.projA (thetaPos (exampleOneZbar σ) (exampleOneH 0 b) W) +
        exampleOneSdp.projAPerp (thetaNeg (exampleOneZbar σ) (exampleOneH 0 b) W)) =
      {Y | ∃ s t : ℝ, s ≤ 0 ∧ Y = symm2 s t (2 * t)} := by
    ext Y; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨s, t, hs, hY⟩ ↦ ⟨symm2 s 0 (3 * t), ?_⟩⟩
    · rintro ⟨W, rfl⟩
      rw [thetaPos_exampleOne_zero hσ b W, thetaNeg_exampleOne_zero hσ b W,
        exampleOneSdp_projA_apply, exampleOneSdp_projAPerp_apply]
      refine ⟨min (W.toMatrix 0 0) 0, (W.toMatrix 0 1 + W.toMatrix 1 1) / 3,
        min_le_right _ _, ?_⟩
      rw [symm2_add, symm2_inj]; exact ⟨by simp, by simp, by simp; ring⟩
    · rw [thetaPos_exampleOne_zero hσ b, thetaNeg_exampleOne_zero hσ b,
        exampleOneSdp_projA_apply, exampleOneSdp_projAPerp_apply, hY]
      rw [symm2_add, symm2_inj]; exact ⟨by simp [min_eq_left hs], by simp, by simp; ring⟩
  rw [hr, show {Y : SymmFrobenius (Fin 2) | ∃ s t : ℝ, s ≤ 0 ∧ Y = symm2 s t (2 * t)} =
      {Y | Y.toMatrix 0 0 ≤ 0 ∧ Y.toMatrix 1 1 = 2 * Y.toMatrix 0 1} from by
    ext Y; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨s, t, hs, hY⟩ ↦ by rw [hY]; simp [hs],
      fun ⟨h00, h11⟩ ↦ ⟨Y.toMatrix 0 0, Y.toMatrix 0 1, h00,
        by nth_rw 1 [eq_symm2 Y]; rw [h11]⟩⟩]
  exact ((isClosed_le (SymmFrobenius.continuous_toMatrix_apply 0 0) continuous_const).inter
    (isClosed_eq (SymmFrobenius.continuous_toMatrix_apply 1 1)
      (continuous_const.mul (SymmFrobenius.continuous_toMatrix_apply 0 1)))).closure_eq

theorem proj_coneK_opeP_exampleOne_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    (exampleOneSdp.coneK (exampleOneZbar σ) (exampleOneH 0 b)).proj
        (exampleOneSdp.opeP (exampleOneZbar σ) (exampleOneH 0 b)) = 0 := by
  symm; rw [ProperCone.eq_proj_iff_inner_le_zero, opeP_exampleOne hσ le_rfl b]
  refine ⟨?_, fun Y hY ↦ ?_⟩
  · rw [← SetLike.mem_coe, coneK_exampleOne_zero hσ b]
    change ∃ s t : ℝ, s ≤ 0 ∧ 0 = symm2 s t (2 * t)
    exact ⟨0, 0, le_rfl, by simp⟩
  · rw [← SetLike.mem_coe, coneK_exampleOne_zero hσ b] at hY
    obtain ⟨s, t, hs, rfl⟩ := hY; rw [sub_zero, sub_zero, inner_symm2]
    have h1 : (2 * b ^ 2 / σ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
    linarith [show 2 * (-2 * 0 * b / (3 * σ)) * t + 8 * 0 * b / (3 * σ) * (2 * t) = 0 by ring]

theorem proj_coneK_opeP_exampleOne {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (exampleOneSdp.coneK (exampleOneZbar σ) (exampleOneH a b)).proj
        (exampleOneSdp.opeP (exampleOneZbar σ) (exampleOneH a b)) =
      symm2 0 (2 * a * b / (3 * σ)) (4 * a * b / (3 * σ)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using proj_coneK_opeP_exampleOne_zero hσ b
  · exact proj_coneK_opeP_exampleOne_pos hσ ha_pos b

theorem mdvZ_exampleOne {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    exampleOneSdp.mdvZ (exampleOneZbar σ) (exampleOneH a b) =
      symm2 (2 * b ^ 2 / σ) (-4 * a * b / (3 * σ)) (4 * a * b / (3 * σ)) := by
  rw [exampleOneSdp.mdvZ_eq_sub_proj_coneK, proj_coneK_opeP_exampleOne hσ ha b,
    opeP_exampleOne hσ ha b, symm2_sub, symm2_inj]; refine ⟨by ring, by ring, by ring⟩

theorem mdvZ_exampleOne_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    exampleOneSdp.mdvZ (exampleOneZbar σ) (exampleOneH 0 b) = symm2 (2 * b ^ 2 / σ) 0 0 := by
  simpa using mdvZ_exampleOne hσ le_rfl b

theorem mdvX_exampleOne {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    thetaPos (exampleOneZbar σ) (exampleOneH a b)
        (exampleOneSdp.mdvZ (exampleOneZbar σ) (exampleOneH a b)) =
      symm2 (2 * b ^ 2 / σ) 0 0 := by
  rw [mdvZ_exampleOne hσ ha b]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [thetaPos_exampleOne_zero hσ b]; simp [max_eq_left (by positivity : 0 ≤ 2 * b ^ 2 / σ)]
  · rw [thetaPos_exampleOne_pos hσ ha_pos b]; simp

theorem mdvS_exampleOne {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    -σ⁻¹ • thetaNeg (exampleOneZbar σ) (exampleOneH a b)
        (exampleOneSdp.mdvZ (exampleOneZbar σ) (exampleOneH a b)) =
      symm2 0 (4 * a * b / (3 * σ ^ 2)) (-4 * a * b / (3 * σ ^ 2)) := by
  have hsum := thetaPos_add_thetaNeg (exampleOneZbar σ) (exampleOneH a b)
    (exampleOneSdp.mdvZ (exampleOneZbar σ) (exampleOneH a b))
  rw [mdvX_exampleOne hσ ha b, mdvZ_exampleOne hσ ha b] at hsum
  rw [mdvZ_exampleOne hσ ha b, eq_sub_of_add_eq' hsum, symm2_sub, neg_smul, symm2_smul,
    symm2_neg, symm2_inj]
  refine ⟨by ring, by field_simp [hσ.ne']; ring, by field_simp [hσ.ne']; ring⟩

theorem exampleOne_sigma_update_H {σ σ' : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    firstDirDeriv SymmFrobenius.posPart (exampleOneZbar σ) (exampleOneH a b) +
        (σ' / σ) • firstDirDeriv SymmFrobenius.negPart (exampleOneZbar σ) (exampleOneH a b) =
      exampleOneH a ((σ' / σ) * b) := by
  rw [firstDirDeriv_posPart_exampleOneZbar hσ, firstDirDeriv_negPart_exampleOneZbar hσ]
  simp only [exampleOneH_def, toMatrix_symm2, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, max_eq_left ha, min_eq_right ha, symm2_smul,
    symm2_add, symm2_inj]
  refine ⟨by ring, by ring, by ring⟩

theorem exampleOne_sigma_update_still_stall {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {a : ℝ} (ha : 0 ≤ a) {b : ℝ} (hb : b ≠ 0) :
    exampleOneH a ((σ' / σ) * b) ∈ exampleOneSdp.coneC (exampleOneZbar σ') ∧
      exampleOneH a ((σ' / σ) * b) ∉ exampleOneSdp.coneT σ' (exampleOneZbar σ') := by
  rw [exampleOneH_mem_coneC_iff hσ', exampleOneH_mem_coneT_iff hσ']
  exact ⟨ha, fun ⟨_, h⟩ ↦ hb ((mul_eq_zero.mp h).resolve_left (div_pos hσ' hσ).ne')⟩

theorem exampleOne_sigma_update_mdvX_mdvS {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    let H' := exampleOneH a ((σ' / σ) * b)
    let mdvX := thetaPos (exampleOneZbar σ) (exampleOneH a b)
      (exampleOneSdp.mdvZ (exampleOneZbar σ) (exampleOneH a b))
    let mdvS := -σ⁻¹ • thetaNeg (exampleOneZbar σ) (exampleOneH a b)
      (exampleOneSdp.mdvZ (exampleOneZbar σ) (exampleOneH a b))
    thetaPos (exampleOneZbar σ') H' (exampleOneSdp.mdvZ (exampleOneZbar σ') H') =
        (σ' / σ) • mdvX ∧
      -σ'⁻¹ • thetaNeg (exampleOneZbar σ') H' (exampleOneSdp.mdvZ (exampleOneZbar σ') H') =
        (σ / σ') • mdvS := by
  dsimp only
  rw [mdvX_exampleOne hσ' ha, mdvX_exampleOne hσ ha, mdvS_exampleOne hσ' ha, mdvS_exampleOne hσ ha,
    symm2_smul, symm2_smul, mul_zero, mul_zero, symm2_inj, symm2_inj]
  refine ⟨⟨by field_simp [hσ.ne', hσ'.ne'], rfl, rfl⟩,
    ⟨rfl, by field_simp [hσ.ne', hσ'.ne'], by field_simp [hσ.ne', hσ'.ne']⟩⟩

end SecondOrderCalculations

/-! ### 5. Erratum 1 counterexample (`eq:soa:coneT-XS`) and joint non-vacuity -/

section ErratumAndNonVacuity

/-- **Erratum 1 counterexample (`eq:soa:coneT-XS`, `sections/second_order_analysis.tex:472`)**:
on a $2 \times 2$ strictly complementary SDP with nonempty $\alpha_0^D = \{1\}$, the printed
sign $H_{\alpha_0^D \alpha_0^D} \preceq 0$ defines a cone unequal to
$\mathcal{T}_{\mathcal{S}_\star}(\bar{S})$, and $\mathcal{T}_X - \mathcal{T}_{S,\mathrm{printed}}
\ne \mathcal{T}$. -/
theorem prop_soa_coneT_XS_printed_counterexample :
    ∃ (P : StandardSdp (Fin 2) (Fin 1)) (Zbar Xsc Ssc : SymmFrobenius (Fin 2))
      (isP : Fin 2 → Prop) (d : Fin 2 → ℝ),
      P.IsAlignedDiag 1 Zbar Xsc Ssc isP d ∧ P.HasStrictComplementarity ∧
      (∃ i, d i = 0 ∧ ¬ isP i) ∧
      let Sbar := (1 : ℝ)⁻¹ • (-Zbar.negPart)
      let coneTS_printed : Set (SymmFrobenius (Fin 2)) :=
        {H | P.projAPerp H = 0 ∧ (∀ i j, (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
          (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef}
      posTangentConeAt P.dualOptSet Sbar ≠ coneTS_printed ∧
        P.coneT 1 Zbar ≠ (P.coneTX isP d : Set (SymmFrobenius (Fin 2))) - coneTS_printed := by
  let P : StandardSdp (Fin 2) (Fin 1) := StandardSdp.ofFamily (fun _ ↦ symm2 0 0 1) 0 0
  let Zbar := diagSymm (![1, 0] : Fin 2 → ℝ)
  let Xsc := diagSymm (![1, 0] : Fin 2 → ℝ)
  let Ssc := diagSymm (![0, 1] : Fin 2 → ℝ)
  let isP : Fin 2 → Prop := fun i ↦ i = 0
  let d : Fin 2 → ℝ := ![1, 0]
  have hA : ∀ X : SymmFrobenius (Fin 2), (P.A X).ofLp 0 = X.toMatrix 1 1 := fun X ↦ by
    rw [StandardSdp.ofFamily_A_apply]; nth_rw 1 [eq_symm2 X]; rw [inner_symm2]; ring
  have hsurj : Function.Surjective P.A := fun z ↦
    ⟨symm2 0 0 (z.ofLp 0), by ext i; fin_cases i; simp [hA]⟩
  have hadj : ∀ y : EuclideanSpace ℝ (Fin 1), P.A.adjoint y = symm2 0 0 (y.ofLp 0) := fun y ↦ by
    rw [StandardSdp.ofFamily_adjoint, Fin.sum_univ_one]; simp
  have hprojA : ∀ X : SymmFrobenius (Fin 2), P.projA X = symm2 0 0 (X.toMatrix 1 1) := fun X ↦ by
    have hmem : symm2 0 0 (X.toMatrix 1 1) ∈ LinearMap.range P.A.adjoint :=
      ⟨WithLp.toLp 2 ![X.toMatrix 1 1], by simp [hadj]⟩
    have hp : P.projA (X - symm2 0 0 (X.toMatrix 1 1)) = 0 :=
      (P.projA_eq_zero_iff _).mpr (by ext i; fin_cases i; simp [hA])
    rw [map_sub, sub_eq_zero] at hp; exact hp.trans (P.projA_eq_self_of_mem_range_adjoint hmem)
  have hprojP : ∀ X : SymmFrobenius (Fin 2),
      P.projAPerp X = symm2 (X.toMatrix 0 0) (X.toMatrix 0 1) 0 := fun X ↦ by
    rw [P.projAPerp_apply, hprojA]; nth_rw 1 [eq_symm2 X]; simp
  have hKkt : P.IsKktPoint Xsc (WithLp.toLp 2 ![-1]) Ssc := by
    rw [P.isKktPoint_iff]
    refine ⟨by ext i; fin_cases i; simp [hA, Xsc, P],
      by rw [hadj]; simp [P, Ssc], by simp [Xsc, Ssc], ?_, ?_⟩
    · rw [ProperCone.mem_psdCone_iff, show Xsc = symm2 1 0 0 by simp [Xsc]]
      exact (symm2_posSemidef_iff 1 0 0).mpr (by norm_num)
    · rw [ProperCone.mem_psdCone_iff, show Ssc = symm2 0 0 1 by simp [Ssc]]
      exact (symm2_posSemidef_iff 0 0 1).mpr (by norm_num)
  have hKkt' := (P.isKktPoint_iff _ _ _).mp hKkt
  have hXsc_mem : Xsc ∈ P.primalOptSet := (P.mem_primalOptSet_iff _).mpr ⟨_, Ssc, hKkt⟩
  have hSsc_mem : Ssc ∈ P.dualOptSet := (P.mem_dualOptSet_iff _).mpr ⟨Xsc, _, hKkt⟩
  have h0_S : (0 : SymmFrobenius (Fin 2)) ∈ P.dualOptSet := (P.mem_dualOptSet_iff _).mpr
    ⟨Xsc, 0, (P.isKktPoint_iff _ _ _).mpr ⟨hKkt'.1, by simp [P], by simp, hKkt'.2.2.2.1, by simp⟩⟩
  have hAlign : P.IsAlignedDiag 1 Zbar Xsc Ssc isP d :=
    { surjective_A := hsurj, sigma_pos := zero_lt_one, Xsc_mem := hXsc_mem, Ssc_mem := hSsc_mem,
      Zbar_eq := rfl, Zbar_mem := (P.mem_diffOptSet_iff _ _).mpr ⟨Xsc, hXsc_mem, 0, h0_S,
        by simp [Zbar, Xsc]⟩
      d_nonneg_of_isP := fun i hi ↦ by subst hi; simp [d]
      d_nonpos_of_not_isP := fun i hi ↦ by fin_cases i <;> [exact absurd rfl hi; simp [d]]
      Xsc_posDef := posDef_principalSubmatrix_singleton isP 0 rfl (fun _ hj ↦ hj)
        (by simp [Xsc])
      Xsc_zero := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Xsc, isP]
      Ssc_posDef := posDef_principalSubmatrix_singleton (fun i ↦ ¬ isP i) 1 (by simp [isP])
        (fun j hj ↦ by fin_cases j <;> simp_all [isP]) (by simp [Ssc])
      Ssc_zero := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ssc, isP] }
  refine ⟨P, Zbar, Xsc, Ssc, isP, d, hAlign, hAlign.hasStrictComplementarity,
    ⟨1, by simp [d, isP]⟩, ?_⟩
  dsimp only
  have hsub1 : ∀ H : SymmFrobenius (Fin 2),
      (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix.PosSemidef ↔
        0 ≤ H.toMatrix 1 1 := fun H ↦
    posSemidef_principalSubmatrix_singleton_iff (fun i ↦ d i = 0 ∧ ¬ isP i) 1 (by simp [d, isP])
      (fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj.2; rfl]) H
  have hneg : ∀ H : SymmFrobenius (Fin 2),
      -(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix =
        (principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) (-H)).toMatrix := fun H ↦ by ext a b; simp
  have h1_mem_TS : symm2 0 0 1 ∈ P.coneTS isP d := (P.mem_coneTS_iff isP d _).mpr
    ⟨by simp [hprojP], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [isP],
      (hsub1 _).mpr (by simp)⟩
  have h1_not_printed : symm2 0 0 1 ∉
      {H | P.projAPerp H = 0 ∧ (∀ i j, (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
        (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef} := by
    rintro ⟨_, _, hnsd⟩; rw [hneg] at hnsd; have := (hsub1 _).mp hnsd; norm_num at this
  have htan := P.posTangentConeAt_dualOptSet_eq_coneTS hAlign
  refine ⟨fun heq ↦ h1_not_printed (heq ▸ htan ▸ h1_mem_TS), fun heq ↦ ?_⟩
  have hm1_in_printed : symm2 0 0 (-1) ∈
      {H | P.projAPerp H = 0 ∧ (∀ i j, (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
        (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef} :=
    ⟨by simp [hprojP], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [isP],
      by rw [hneg]; exact (hsub1 _).mpr (by simp)⟩
  have h1_in_diff : symm2 0 0 1 ∈
      (P.coneTX isP d : Set (SymmFrobenius (Fin 2))) -
        {H | P.projAPerp H = 0 ∧ (∀ i j, (isP i ∨ isP j) → H.toMatrix i j = 0) ∧
          (-(principalSubmatrix (fun i ↦ d i = 0 ∧ ¬ isP i) H).toMatrix).PosSemidef} :=
    ⟨0, (P.coneTX isP d).zero_mem, symm2 0 0 (-1), hm1_in_printed, by simp⟩
  rw [← heq, P.coneT_eq_coneTX_sub_coneTS hAlign] at h1_in_diff
  obtain ⟨U, hU, V, hV, hUV⟩ := h1_in_diff
  have hU11 : U.toMatrix 1 1 = 0 :=
    ((P.mem_coneTX_iff isP d U).mp hU).2.1 1 1 (Or.inl (by simp [isP]))
  have hV11 : 0 ≤ V.toMatrix 1 1 := (hsub1 V).mp ((P.mem_coneTS_iff isP d V).mp hV).2.2
  have h11 := congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 1 1) hUV
  simp only [map_sub, Matrix.sub_apply, toMatrix_symm2, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hU11, zero_sub] at h11
  linarith

/-- Joint non-vacuity check for Example I: `exampleOneSdp` satisfies strict complementarity and
diagonal alignment at `exampleOneZbar 1`, with `exampleOneH 1 1 ∈ coneC \ coneT` and
`mdvZ ≠ 0`. -/
theorem exampleOne_joint_nonvacuity :
    exampleOneSdp.HasStrictComplementarity ∧
      exampleOneSdp.IsAlignedDiag 1 (exampleOneZbar 1) (symm2 1 0 0) (symm2 0 0 1)
        (fun i ↦ i = 0) ![0, -1] ∧
      exampleOneH 1 1 ∈ exampleOneSdp.coneC (exampleOneZbar 1) ∧
      exampleOneH 1 1 ∉ exampleOneSdp.coneT 1 (exampleOneZbar 1) ∧
      exampleOneSdp.mdvZ (exampleOneZbar 1) (exampleOneH 1 1) ≠ 0 := by
  refine ⟨exampleOneSdp_hasStrictComplementarity, exampleOneSdp_isAlignedDiag zero_lt_one,
    (exampleOneH_mem_coneC_iff zero_lt_one 1 1).mpr zero_le_one, ?_, ?_⟩
  · rw [exampleOneH_mem_coneT_iff zero_lt_one 1 1]; norm_num
  · rw [mdvZ_exampleOne zero_lt_one zero_le_one 1]
    intro h0; have h00 := congrArg (fun M : SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) h0
    norm_num at h00

end ErratumAndNonVacuity

end Papers.arxiv_2602_20103
