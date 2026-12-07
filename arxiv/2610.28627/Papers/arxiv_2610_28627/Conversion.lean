module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v2),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28627.ComputableScheme
public import Papers.arxiv_2610_28627.Constructions
import Batteries.Tactic.Lint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From Same-Left Packings to a Fixed Matrix Multiplication Identity

Formalizes Section 3.3 (`MM-rewritten-updated.tex:1178–1268`, Lemma 3.4) and Sections 4.1–4.2
plus Remark 4.5 (`sec:conversion`, `MM-rewritten-updated.tex:1269–1589`) of Rafael Pass,
*"Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of
$\omega \le 9/4$"* (`arXiv:2610.28627v2`), under standard Lean axioms, using inline Lagrange
left-input separation (`isSLDegen_separate`) and the computable identity constructor
(`fixedMatMulIdentity`).

## Main definitions

* `Papers.arxiv_2610_28627.generalRoundShape`: General symmetric round shape
  `Q^d(P) = T ⊗ (T^{12} ⊗ T^{13})` where `T = (P ⊗ P^{23})^{⊗ d}`
  (`MM-rewritten-updated.tex:1291,1562`, Lemma 4.1 and Remark 4.5).
* `Papers.arxiv_2610_28627.roundShape`: The symmetric round shape
  `Q^d_{a,b} = T^d_{a,b} ⊗ ((T^d_{a,b})^{12} ⊗ (T^d_{a,b})^{13})`
  (`MM-rewritten-updated.tex:1291`, Lemma 4.1).

## Main results

* `Papers.arxiv_2610_28627.sl_to_pp`, `compressionRate_sl_to_pp`: **Lemma 3.4** (`lem:sl-to-pp`) —
  converting an SL-PP modulo `ε` into a standard PP modulo `ε` with independent left inputs at cost
  `2 w - 1` sources and compression-rate factor `w / (2 w - 1)`.
* `Papers.arxiv_2610_28627.roundShape_iso_comm`, `effort_roundShape`, `roundShape_one_one`,
  `roundShape_one_one_eval`: **Lemma 4.1** (`lem:round-shape`) — parameter symmetry
  `Q_{a,b} ≅ Q_{b,a}`, scalar effort `(a + b - 1)^{6d}`, and matrix-multiplication base case
  `Q_{1,1}[p, q, r]` (along with their general dual-shape counterparts).
* `Papers.arxiv_2610_28627.round_packing_exact`, `round_packing_modEps`,
  `compressionRate_round_packing`: **Lemma 4.2** (`lem:round`) — exact and modulo-`ε` two-stage
  round packing of `w^3` copies of `Q_{L,L}[w^2 Λ x, w^2 Λ x, w^2 Λ x]` using `64 w^3` copies of
  `Q_{L',L'}[w^2 x, w^2 x, w^2 x]` with `Λ = ⌊w / u⌋^2`.
* `Papers.arxiv_2610_28627.general_dual_shapes_identity`: **Remark 4.5** — fixed rational matrix
  multiplication identity with exponent `τ > 3 κ log ρ / (2 log (m / n))` from any dual-shape
  family `P_{a,b}` with `P_{b,a} ≅ P_{a,b}^{12}`, `P_{1,1} = unitShape`, and
  `eff(P_{L,L}) ≤ C_eff · L^κ`.
* `Papers.arxiv_2610_28627.packing_identity`: **Theorem 4.3** (`thm:packing-identity`) — fixed
  rational matrix multiplication identity of side `v ≥ 2` and rank `r < v^τ` for every
  `τ > 3 log (1 + 3 / (n - 1)) / (2 log (m / n))` from scalar `Full`/`Mid` SL-PPs (`m > n ≥ 2`).
* `Papers.arxiv_2610_28627.fixed_matmul_identity`: **Corollary 4.4** (`thm:identity`) — for every
  `τ > 9 / 4`, existence of `v ≥ 2`, `r ≥ 1` with `r < v^τ` and an exact rational bilinear
  algorithm for `v × v` matrix multiplication using `r` scalar multiplications, obtained via the
  computable constructor `fixedMatMulIdentity` (and `fixed_matmul_identity_cslib` alias).
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix Polynomial

private theorem ite_one_congr {R : Type*} [Zero R] [One R] {P Q : Prop}
    [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : R) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · exact (ite_eq_left hp).trans (ite_eq_left (h.mp hp)).symm
  · exact (ite_eq_right hp).trans (ite_eq_right (mt h.mpr hp)).symm

private theorem ite_one_mul {R : Type*} [MulZeroOneClass R] {P₁ P₂ Q : Prop}
    [Decidable P₁] [Decidable P₂] [Decidable Q] (h : Q ↔ P₁ ∧ P₂) :
    (if P₁ then (1 : R) else 0) * (if P₂ then (1 : R) else 0) = if Q then 1 else 0 := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂
  · simp [h1, h2, h.mpr ⟨h1, h2⟩]
  · simp [h1, h2, mt (fun hq ↦ (h.mp hq).2) h2]
  · simp [h1, h2, mt (fun hq ↦ (h.mp hq).1) h1]
  · simp [h1, h2, mt (fun hq ↦ (h.mp hq).1) h1]

/-! ### Section 3.3: Eliminating the Shared Left Input (Lemma 3.4, `lem:sl-to-pp`) -/

/-- **Lemma 3.4: From SL-PP to PP** (`MM-rewritten-updated.tex:1183`, `lem:sl-to-pp`):
for all integers `u, w, p, q, r ≥ 1` and shapes `F_1, …, F_w, S` sharing common left support `I`,
an SL-PP modulo `ε` of `(F_i[p, q, r])_{i=1}^w` using `u` copies of `S[p, q, r]` over a field `K` of
characteristic zero (in particular `ℚ`) yields a standard PP modulo `ε` of
`(F_i[p, q, w r])_{i=1}^w` using `2 w - 1` copies of `S[p, q, u r]`. -/
theorem sl_to_pp {K : Type*} [Field K] [CharZero K] {v u w p q r : ℕ}
    (_hu : 1 ≤ u) (hw : 1 ≤ w) (_hp : 1 ≤ p) (_hq : 1 ≤ q) (_hr : 1 ≤ r)
    {I : Finset (Fin v → ℤ)} {F : Fin w → Shape v} {S : Shape v}
    (hF : ∀ i, (F i).leftSupp = I) (hS : S.leftSupp = I)
    (hpack : HasModEpsSLPP K (SameLeftWitness.ofShapes hF p q r)
      (SameLeftWitness.ofShapes (fun _ : Fin u ↦ hS) p q r)) :
    HasModEpsPP K (fun i ↦ (F i).withDims p q (w * r))
      (fun _ : Fin (2 * w - 1) ↦ S.withDims p q (u * r)) := by
  classical
  rw [hasModEpsSLPP_iff_exists_isSLDegen hw] at hpack
  rw [hasModEpsPP_iff_exists_isDegen]
  rcases hpack with ⟨h, hdeg⟩
  let hT := SameLeftWitness.ofShapes hF p q r
  let hSrc := SameLeftWitness.ofShapes (fun _ : Fin u ↦ hS) p q r
  let YR := FamilyRightIdx fun i ↦ (F i).withDims p q r
  let ZO := FamilyOutIdx fun i ↦ (F i).withDims p q r
  let Fpad : Fin w → Cslib.Tensor K (I × (Fin p × Fin q)) YR ZO := fun i x y z ↦
    if y.1 = i ∧ z.1 = i then hT.slTensor K x y z else 0
  let Spad : Cslib.Tensor K (I × (Fin p × Fin q)) (S.rightSupp × (Fin q × Fin r))
      (S.outSupp × (Fin p × Fin r)) := fun x y z ↦
    (if x.1.1 + y.1.1 = z.1.1 then 1 else 0) * Cslib.Tensor.mm p q r x.2 y.2 z.2
  have hsl : Cslib.Tensor.IsSLDegen id h (Cslib.Tensor.slSum Fpad)
      (Cslib.Tensor.slSum fun _ : Fin u ↦ Spad) := by
    let mR : Matrix YR (Fin w × YR) K[X] := Matrix.of fun y iy ↦
      if y = iy.2 ∧ y.1 = iy.1 then 1 else 0
    let mO : Matrix (Fin w × ZO) ZO K[X] := Matrix.of fun iz z ↦
      if z = iz.2 ∧ z.1 = iz.1 then 1 else 0
    have hpullT : Cslib.Tensor.restrict (1 : Matrix _ _ K[X]) mR mO ((hT.slTensor K).map C) =
        (Cslib.Tensor.slSum Fpad).map C := by
      funext x ⟨i₂, y⟩ ⟨i₃, z⟩
      simp only [Cslib.Tensor.restrict, Matrix.one_apply, mR, mO, Matrix.of_apply,
        Cslib.Tensor.map_apply, Cslib.Tensor.slSum_apply, Fpad]
      rw [Finset.sum_eq_single x
        (fun x' _ hx' ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx'])
        (by simp)]
      rw [Finset.sum_eq_single y
        (fun y' _ hy' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hy']) (by simp)]
      rw [Finset.sum_eq_single z (fun z' _ hz' ↦ by simp [hz']) (by simp)]
      by_cases h1 : i₂ = i₃
      · subst h1
        by_cases h2 : y.1 = i₂ <;> by_cases h3 : z.1 = i₂ <;> simp [h2, h3]
      · rcases y with ⟨iy, yp⟩
        rcases z with ⟨iz, zp⟩
        by_cases h2 : iy = i₂ <;> by_cases h3 : iz = i₃
        · subst h2 h3
          simp [h1, hT.slTensor_apply_of_ne K x h1 yp zp]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
    let eSR : (Fin u × (S.rightSupp × (Fin q × Fin r))) ≃
        FamilyRightIdx (fun _ : Fin u ↦ S.withDims p q r) :=
      (Equiv.sigmaEquivProd (Fin u) _).symm
    let eSO : (Fin u × (S.outSupp × (Fin p × Fin r))) ≃
        FamilyOutIdx (fun _ : Fin u ↦ S.withDims p q r) :=
      (Equiv.sigmaEquivProd (Fin u) _).symm
    have hreS : Cslib.Tensor.reindex (Equiv.refl _) eSR eSO
        (Cslib.Tensor.slSum fun _ : Fin u ↦ Spad) = hSrc.slTensor K := by
      funext x ⟨j₂, y⟩ ⟨j₃, z⟩
      change (if j₂ = j₃ then Spad x y z else 0) = hSrc.slTensor K x ⟨j₂, y⟩ ⟨j₃, z⟩
      by_cases hjj : j₂ = j₃
      · subst hjj
        rw [ite_eq_left rfl, hSrc.slTensor_apply_same K, hSrc.toTensor_leftIdxEquiv_symm K]
        dsimp only [Spad]
        refine congrArg₂ (· * ·) rfl ?_
        refine (Cslib.Tensor.mm_apply p q r x.2 y.2 z.2).trans
          (ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl))
        let b₀ : Fin q × Fin r := y.2; let c₀ : Fin p × Fin r := z.2
        change (x.2.1 = c₀.1 ∧ x.2.2 = b₀.1 ∧ b₀.2 = c₀.2) ↔
          (x.2.1.val = c₀.1.val ∧ x.2.2.val = b₀.1.val ∧ b₀.2.val = c₀.2.val)
        simp only [Fin.ext_iff]
      · rw [ite_eq_right hjj, hSrc.slTensor_apply_of_ne K x hjj]
    have hdeg' : Cslib.Tensor.IsSLDegen id h (hT.slTensor K)
        (Cslib.Tensor.slSum fun _ : Fin u ↦ Spad) := by
      rw [← hreS] at hdeg
      simpa using hdeg.of_reindex_source
    rcases hdeg' with ⟨β, γ, E, hE⟩
    refine ⟨β * mR, mO * γ, Cslib.Tensor.restrict (1 : Matrix _ _ K[X]) mR mO E, ?_⟩
    have hmul1 :
        (Cslib.Tensor.incl (id : I × (Fin p × Fin q) → _) : Matrix _ _ K[X]) * 1 =
          Cslib.Tensor.incl id := Matrix.mul_one _
    rw [← hpullT, ← Cslib.Tensor.restrict_smul, ← Cslib.Tensor.restrict_smul,
      ← Cslib.Tensor.restrict_add, ← hE, Cslib.Tensor.restrict_restrict, hmul1]
  have hsep := isSLDegen_separate hsl
  refine ⟨_, (Cslib.Tensor.IsRestriction.trans_isDegen ?_ hsep).trans_isRestriction ?_⟩
  · let fL : FamilyLeftIdx (fun i ↦ (F i).withDims p q (w * r)) →
        Fin w × ((I × (Fin p × Fin q)) × (Fin 1 × Fin 1)) :=
      fun ⟨i, u₀, a₀⟩ ↦ (i, ((⟨u₀.1, (hF i) ▸ u₀.2⟩, a₀), (0, 0)))
    let fR : FamilyRightIdx (fun i ↦ (F i).withDims p q (w * r)) →
        Fin w × (YR × (Fin 1 × Fin w)) :=
      fun ⟨i, v₀, b₁, b₂⟩ ↦
        (i, (⟨i, v₀, (b₁, (finProdFinEquiv.symm b₂).2)⟩, (0, (finProdFinEquiv.symm b₂).1)))
    let fO : FamilyOutIdx (fun i ↦ (F i).withDims p q (w * r)) →
        Fin w × (ZO × (Fin 1 × Fin w)) :=
      fun ⟨i, w₀, c₁, c₂⟩ ↦
        (i, (⟨i, w₀, (c₁, (finProdFinEquiv.symm c₂).2)⟩, (0, (finProdFinEquiv.symm c₂).1)))
    refine ⟨Cslib.Tensor.incl fL, Cslib.Tensor.incl fR, (Cslib.Tensor.incl fO)ᵀ, ?_⟩
    rw [Cslib.Tensor.restrict_incl]
    funext ⟨i₁, u₀, a₀⟩ ⟨i₂, v₀, b₁, b₂⟩ ⟨i₃, w₀, c₁, c₂⟩
    dsimp only [fL, fR, fO]
    rw [Cslib.Tensor.dsum_apply]
    by_cases hi : i₁ = i₂ ∧ i₂ = i₃
    · rcases hi with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, familyTensor_apply_same K, Cslib.Tensor.tprod_apply]
      dsimp only [Fpad]
      rw [ite_eq_left ⟨rfl, rfl⟩, hT.slTensor_apply_same K, hT.toTensor_leftIdxEquiv_symm K,
        SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply]
      let a' : Fin p × Fin q := a₀; let b₁' : Fin q := b₁; let b₂' : Fin (w * r) := b₂
      let c₁' : Fin p := c₁; let c₂' : Fin (w * r) := c₂
      refine (mul_assoc _ _ _).trans
        (congrArg₂ (· * ·) ((F i₁).toTensor_apply K u₀ v₀ w₀).symm ?_)
      refine (congrArg₂ (· * ·) rfl (Cslib.Tensor.mm_apply 1 1 w (0, 0)
          (0, (finProdFinEquiv.symm b₂').1) (0, (finProdFinEquiv.symm c₂').1))).trans
        ((ite_one_mul ?_).trans
          (Cslib.Tensor.mm_apply p q (w * r) a' (b₁', b₂') (c₁', c₂')).symm)
      change (a'.1 = c₁' ∧ a'.2 = b₁' ∧ b₂' = c₂') ↔
        (a'.1.val = c₁'.val ∧ a'.2.val = b₁'.val ∧
          (finProdFinEquiv.symm b₂').2.val = (finProdFinEquiv.symm c₂').2.val) ∧
          ((0 : Fin 1) = 0 ∧ (0 : Fin 1) = 0 ∧
            (finProdFinEquiv.symm b₂').1 = (finProdFinEquiv.symm c₂').1)
      simp only [← Fin.ext_iff, true_and]
      have hc : b₂' = c₂' ↔ (finProdFinEquiv.symm b₂').1 = (finProdFinEquiv.symm c₂').1 ∧
          (finProdFinEquiv.symm b₂').2 = (finProdFinEquiv.symm c₂').2 := by
        rw [← Prod.mk.injEq, Equiv.apply_eq_iff_eq]
      tauto
    · rw [ite_eq_right hi, familyTensor_apply_of_ne K _ hi]
  · let fL : Fin (2 * w - 1) × ((I × (Fin p × Fin q)) × (Fin 1 × Fin 1)) →
        FamilyLeftIdx (fun _ : Fin (2 * w - 1) ↦ S.withDims p q (u * r)) :=
      fun ⟨j, ⟨u₀, a₀⟩, _⟩ ↦ ⟨j, ⟨u₀.1, hS.symm ▸ u₀.2⟩, a₀⟩
    let fR : Fin (2 * w - 1) × ((S.rightSupp × (Fin q × Fin r)) × (Fin 1 × Fin u)) →
        FamilyRightIdx (fun _ : Fin (2 * w - 1) ↦ S.withDims p q (u * r)) :=
      fun ⟨j, ⟨v₀, b₁, b₂⟩, _, k⟩ ↦ ⟨j, v₀, (b₁, finProdFinEquiv (k, b₂))⟩
    let fO : Fin (2 * w - 1) × ((S.outSupp × (Fin p × Fin r)) × (Fin 1 × Fin u)) →
        FamilyOutIdx (fun _ : Fin (2 * w - 1) ↦ S.withDims p q (u * r)) :=
      fun ⟨j, ⟨w₀, c₁, c₂⟩, _, k⟩ ↦ ⟨j, w₀, (c₁, finProdFinEquiv (k, c₂))⟩
    refine ⟨Cslib.Tensor.incl fL, Cslib.Tensor.incl fR, (Cslib.Tensor.incl fO)ᵀ, ?_⟩
    rw [Cslib.Tensor.restrict_incl]
    funext ⟨j₁, ⟨u₀, a₀⟩, s₁⟩ ⟨j₂, ⟨v₀, b₁, b₂⟩, s₂, k₂⟩ ⟨j₃, ⟨w₀, c₁, c₂⟩, s₃, k₃⟩
    dsimp only [fL, fR, fO]
    rw [Cslib.Tensor.dsum_apply]
    by_cases hj : j₁ = j₂ ∧ j₂ = j₃
    · rcases hj with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, familyTensor_apply_same K, Cslib.Tensor.tprod_apply,
        SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply]
      dsimp only [Spad]
      refine (congrArg₂ (· * ·) (S.toTensor_apply K ⟨u₀.1, hS.symm ▸ u₀.2⟩ v₀ w₀) ?_).trans
        (mul_assoc _ _ _).symm
      refine (Cslib.Tensor.mm_apply p q (u * r) a₀ (b₁, finProdFinEquiv (k₂, b₂))
          (c₁, finProdFinEquiv (k₃, c₂))).trans
        ((ite_one_mul ?_).symm.trans (congrArg₂ (· * ·)
          (Cslib.Tensor.mm_apply p q r a₀ (b₁, b₂) (c₁, c₂)).symm
          (Cslib.Tensor.mm_apply 1 1 u s₁ (s₂, k₂) (s₃, k₃)).symm))
      have hs11 : s₁.1 = s₃ := Subsingleton.elim _ _
      have hs12 : s₁.2 = s₂ := Subsingleton.elim _ _
      simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, hs11, hs12, true_and]
      tauto
    · rw [ite_eq_right hj, familyTensor_apply_of_ne K _ hj]

/-- **Compression-rate effect of Lemma 3.4** (`MM-rewritten-updated.tex:1195`):
for all `u, w, p, q, r ≥ 1`, converting the SL-PP into a standard PP multiplies the compression
rate by `w / (2 w - 1)`. -/
theorem compressionRate_sl_to_pp {v u w p q r : ℕ} (hu : 1 ≤ u) (hw : 1 ≤ w)
    (F : Fin w → Shape v) (S : Shape v) :
    compressionRate (fun i ↦ (F i).withDims p q (w * r))
      (fun _ : Fin (2 * w - 1) ↦ S.withDims p q (u * r)) =
      ((w : ℝ) / ((2 * w - 1 : ℕ) : ℝ)) *
        compressionRate (fun i ↦ (F i).withDims p q r)
          (fun _ : Fin u ↦ S.withDims p q r) := by
  have htgt : totalEffort (fun i ↦ (F i).withDims p q (w * r)) =
      w * totalEffort (fun i ↦ (F i).withDims p q r) := by
    simp only [totalEffort_eq, SelectedProd.effort_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change p * q * (w * r) * (F i).effort = w * (p * q * r * (F i).effort); ring
  have hsrc1 : totalEffort (fun _ : Fin (2 * w - 1) ↦ S.withDims p q (u * r)) =
      (2 * w - 1) * (u * (p * q * r * S.effort)) := by
    simp only [totalEffort_eq, SelectedProd.effort_eq, Finset.sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    change (2 * w - 1) * (p * q * (u * r) * S.effort) = _; ring
  have hsrc2 : totalEffort (fun _ : Fin u ↦ S.withDims p q r) =
      u * (p * q * r * S.effort) := by
    simp only [totalEffort_eq, SelectedProd.effort_eq, Finset.sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    rfl
  rw [compressionRate_eq, compressionRate_eq, htgt, hsrc1, hsrc2]
  have _ : ((2 * w - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have _ : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [div_mul_div_comm]

/-! ### Section 4.1: The Symmetric Round Shape `Q_{a,b}` (Lemma 4.1, `lem:round-shape`) -/

/-- General symmetric round shape `Q^d(P) = T ⊗ (T^{12} ⊗ T^{13})` where
`T = (P ⊗ P^{23})^{⊗ d}` (`MM-rewritten-updated.tex:1295,1562`, Lemma 4.1 and Remark 4.5). -/
def generalRoundShape (d : ℕ) {v : ℕ} (P : Shape v) :
    Shape (d * (v + v) + (d * (v + v) + d * (v + v))) :=
  let T := generalPairedShape d P
  T.tprod (T.swap12.tprod T.swap13)

/-- The symmetric round shape `Q^d_{a,b} = T^d_{a,b} ⊗ ((T^d_{a,b})^{12} ⊗ (T^d_{a,b})^{13})`
(`MM-rewritten-updated.tex:1295`, Lemma 4.1, `lem:round-shape`). -/
abbrev roundShape (d a b : ℕ) :
    Shape (d * (1 + 1) + (d * (1 + 1) + d * (1 + 1))) :=
  generalRoundShape d (fullShape a b)

/-- Helper regrouping `((A₁ ⊗ B₁) ⊗ ((A₂ ⊗ B₂) ⊗ (A₃ ⊗ B₃))) ≅
((A₁ ⊗ A₂) ⊗ ((B₁ ⊗ B₃) ⊗ (A₃ ⊗ B₂)))`. -/
private theorem iso_regroup6 {v : ℕ} (A₁ B₁ A₂ B₂ A₃ B₃ : Shape v) :
    ((A₁.tprod B₁).tprod ((A₂.tprod B₂).tprod (A₃.tprod B₃))).Iso
      ((A₁.tprod A₂).tprod ((B₁.tprod B₃).tprod (A₃.tprod B₂))) := by
  -- Swap `B₂` and `A₃ ⊗ B₃` to bring `B₃` forward and pair `A₃` with `B₂`
  have h23 : ((A₂.tprod B₂).tprod (A₃.tprod B₃)).Iso
      (A₂.tprod (B₃.tprod (A₃.tprod B₂))) :=
    (Shape.Iso.tprod_assoc A₂ B₂ (A₃.tprod B₃)).trans
      (Shape.Iso.tprod (Shape.Iso.refl A₂)
        ((Shape.Iso.tprod_comm B₂ (A₃.tprod B₃)).trans
          ((Shape.Iso.tprod (Shape.Iso.tprod_comm A₃ B₃) (Shape.Iso.refl B₂)).trans
            (Shape.Iso.tprod_assoc B₃ A₃ B₂))))
  have hB : (B₁.tprod (A₂.tprod (B₃.tprod (A₃.tprod B₂)))).Iso
      (A₂.tprod ((B₁.tprod B₃).tprod (A₃.tprod B₂))) :=
    ((Shape.Iso.tprod_assoc B₁ A₂ _).symm.trans
      (Shape.Iso.tprod (Shape.Iso.tprod_comm B₁ A₂) (Shape.Iso.refl _))).trans
      ((Shape.Iso.tprod_assoc A₂ B₁ _).trans
        (Shape.Iso.tprod (Shape.Iso.refl A₂) (Shape.Iso.tprod_assoc B₁ B₃ _).symm))
  exact (Shape.Iso.tprod (Shape.Iso.refl _) h23).trans
    ((Shape.Iso.tprod_assoc A₁ B₁ _).trans
      ((Shape.Iso.tprod (Shape.Iso.refl A₁) hB).trans
        (Shape.Iso.tprod_assoc A₁ A₂ _).symm))

private theorem generalRoundShape_iso_pairs (d : ℕ) {v : ℕ} {P Q : Shape v}
    (hQ : Q.Iso P.swap12) :
    (generalRoundShape d P).Iso
      (((P.tprod Q).tprod ((P.dual.tprod Q.dual).tprod (P.swap13.tprod Q.swap13))).tpow d) := by
  have hd12 : P.dual.swap12 = P.swap12.swap13 :=
    (P.roleExchange_roleExchange (Equiv.swap 1 2) (Equiv.swap 0 1)).trans <|
      (congrArg (fun σ ↦ P.roleExchange σ) (by decide :
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 2 * Equiv.swap 0 1)).trans
        (P.roleExchange_roleExchange (Equiv.swap 0 1) (Equiv.swap 0 2)).symm
  have hd13 : P.dual.swap13 = P.swap12.dual :=
    (P.roleExchange_roleExchange (Equiv.swap 1 2) (Equiv.swap 0 2)).trans <|
      (congrArg (fun σ ↦ P.roleExchange σ) (by decide :
        Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1)).trans
        (P.roleExchange_roleExchange (Equiv.swap 0 1) (Equiv.swap 1 2)).symm
  have h12 : (generalPairedShape d P).swap12 = (P.swap12.tprod P.dual.swap12).tpow d := by
    rw [generalPairedShape_eq]
    exact (Shape.roleExchange_tpow d (Equiv.swap 0 1) _).trans
      (congrArg (Shape.tpow d) (Shape.roleExchange_tprod (Equiv.swap 0 1) P P.dual))
  have h13 : (generalPairedShape d P).swap13 = (P.swap13.tprod P.dual.swap13).tpow d := by
    rw [generalPairedShape_eq]
    exact (Shape.roleExchange_tpow d (Equiv.swap 0 2) _).trans
      (congrArg (Shape.tpow d) (Shape.roleExchange_tprod (Equiv.swap 0 2) P P.dual))
  have hpow : (generalRoundShape d P).Iso
      (((P.tprod P.dual).tprod
        ((P.swap12.tprod P.dual.swap12).tprod (P.swap13.tprod P.dual.swap13))).tpow d) := by
    dsimp only [generalRoundShape]
    rw [h12, h13, generalPairedShape_eq]
    exact (Shape.Iso.tprod (Shape.Iso.refl _) (Shape.Iso.tpow_tprod d _ _).symm).trans
      (Shape.Iso.tpow_tprod d _ _).symm
  have hsub : ((P.tprod P.dual).tprod
        ((P.swap12.tprod P.dual.swap12).tprod (P.swap13.tprod P.dual.swap13))).Iso
      ((P.tprod P.dual).tprod ((Q.tprod Q.swap13).tprod (P.swap13.tprod Q.dual))) := by
    rw [hd12, hd13]
    exact Shape.Iso.tprod (Shape.Iso.refl _)
      (Shape.Iso.tprod (Shape.Iso.tprod hQ.symm (hQ.symm.roleExchange _))
        (Shape.Iso.tprod (Shape.Iso.refl _) (hQ.symm.roleExchange _)))
  exact hpow.trans ((hsub.trans (iso_regroup6 P P.dual Q Q.swap13 P.swap13 Q.dual)).tpow d)

/-- **General parameter symmetry of `Q^d`** (`MM-rewritten-updated.tex:1299,1565`, Lemma 4.1 and
Remark 4.5): whenever `Q ≅ P^{12}`, we have `Q^d(P) ≅ Q^d(Q)`. -/
theorem generalRoundShape_iso_comm (d : ℕ) {v : ℕ} {P Q : Shape v} (hQ : Q.Iso P.swap12) :
    (generalRoundShape d P).Iso (generalRoundShape d Q) := by
  have hP : P.Iso Q.swap12 := by
    simpa only [Shape.swap12_swap12] using (hQ.roleExchange (Equiv.swap 0 1)).symm
  have hflip : ((P.tprod Q).tprod ((P.dual.tprod Q.dual).tprod (P.swap13.tprod Q.swap13))).Iso
      ((Q.tprod P).tprod ((Q.dual.tprod P.dual).tprod (Q.swap13.tprod P.swap13))) :=
    Shape.Iso.tprod (Shape.Iso.tprod_comm P Q)
      (Shape.Iso.tprod (Shape.Iso.tprod_comm P.dual Q.dual)
        (Shape.Iso.tprod_comm P.swap13 Q.swap13))
  exact (generalRoundShape_iso_pairs d hQ).trans
    ((hflip.tpow d).trans (generalRoundShape_iso_pairs d hP).symm)

/-- **Scalar effort of `generalRoundShape d P`** (`MM-rewritten-updated.tex:1300,1581`, Lemma 4.1
and Remark 4.5): `eff(Q^d(P)) = eff(P)^{6d}`. -/
theorem effort_generalRoundShape (d : ℕ) {v : ℕ} (P : Shape v) :
    (generalRoundShape d P).effort = P.effort ^ (6 * d) := by
  simp only [generalRoundShape, Shape.effort_tprod, Shape.effort_roleExchange,
    effort_generalPairedShape, ← pow_add]
  exact congrArg (P.effort ^ ·) (by ring)

private theorem invSupp_singleton_zero (m : ℕ) : invSupp ({0} : Finset (Fin m → ℤ)) = {0} := by
  ext u
  simp [mem_invSupp]

private theorem unitShape_roleExchange (σ : Equiv.Perm (Fin 3)) (m : ℕ) :
    (unitShape m).roleExchange σ = unitShape m := by
  have h12 : (unitShape m).swap12 = unitShape m :=
    Shape.ext
      (by rw [Shape.swap12_leftSupp, unitShape_rightSupp, unitShape_leftSupp])
      (by rw [Shape.swap12_rightSupp, unitShape_leftSupp, unitShape_rightSupp])
      (by rw [Shape.swap12_outSupp])
  have h23 : (unitShape m).dual = unitShape m :=
    Shape.ext
      (by rw [Shape.dual_leftSupp])
      (by rw [Shape.dual_rightSupp, unitShape_outSupp, invSupp_singleton_zero, unitShape_rightSupp])
      (by rw [Shape.dual_outSupp, unitShape_rightSupp, invSupp_singleton_zero, unitShape_outSupp])
  refine perm_fin3_ind (P := fun τ ↦ (unitShape m).roleExchange τ = unitShape m)
    (Shape.roleExchange_one _) (fun τ ih ↦ ?_) (fun τ ih ↦ ?_) σ
  · rw [← Shape.roleExchange_roleExchange, ih]; exact h12
  · rw [← Shape.roleExchange_roleExchange, ih]; exact h23

private theorem unitShape_tprod (m₁ m₂ : ℕ) :
    (unitShape m₁).tprod (unitShape m₂) = unitShape (m₁ + m₂) := by
  have hs : (({0} : Finset (Fin m₁ → ℤ)) ×ˢ ({0} : Finset (Fin m₂ → ℤ))).map
      (concatMonomialEmb m₁ m₂) = {0} := by
    have h0 : concatMonomialEmb m₁ m₂ (0, 0) = 0 := by
      funext k
      exact Fin.addCases (fun i ↦ concatMonomialEmb_castAdd _ _)
        (fun j ↦ concatMonomialEmb_natAdd _ _) k
    simp [h0]
  exact Shape.ext
    (by rw [Shape.tprod_leftSupp, unitShape_leftSupp, unitShape_leftSupp, hs, unitShape_leftSupp])
    (by rw [Shape.tprod_rightSupp, unitShape_rightSupp, unitShape_rightSupp, hs,
          unitShape_rightSupp])
    (by rw [Shape.tprod_outSupp, unitShape_outSupp, unitShape_outSupp, hs, unitShape_outSupp])

private theorem unitShape_tpow (d m : ℕ) :
    (unitShape m).tpow d = unitShape (d * m) := by
  have hs : (Fintype.piFinset fun _ : Fin d ↦ ({0} : Finset (Fin m → ℤ))).map
      (powMonomialEmb d m) = {0} := by
    ext u
    simp only [mem_map, Fintype.mem_piFinset, mem_singleton]
    constructor
    · rintro ⟨f, hf, rfl⟩
      funext k
      rcases finProdFinEquiv.surjective k with ⟨⟨t, j⟩, rfl⟩
      rw [powMonomialEmb_apply, hf t]; rfl
    · rintro rfl
      refine ⟨fun _ ↦ 0, fun _ ↦ rfl, ?_⟩
      funext k
      rcases finProdFinEquiv.surjective k with ⟨⟨t, j⟩, rfl⟩
      rw [powMonomialEmb_apply]; rfl
  exact Shape.ext
    (by rw [Shape.tpow_leftSupp, unitShape_leftSupp, hs, unitShape_leftSupp])
    (by rw [Shape.tpow_rightSupp, unitShape_rightSupp, hs, unitShape_rightSupp])
    (by rw [Shape.tpow_outSupp, unitShape_outSupp, hs, unitShape_outSupp])

/-- At `P = unitShape v`, `generalRoundShape d (unitShape v)` is `unitShape` (all three supports
are `{0}`). -/
theorem generalRoundShape_unitShape (d v : ℕ) :
    generalRoundShape d (unitShape v) = unitShape (d * (v + v) + (d * (v + v) + d * (v + v))) := by
  simp only [generalRoundShape, generalPairedShape_eq, unitShape_roleExchange, unitShape_tprod,
    unitShape_tpow]

/-- `fullShape 1 1` is the trivial monomial shape `unitShape 1` with all three supports `{0}`. -/
theorem fullShape_one_one : fullShape 1 1 = unitShape 1 := by
  have hu1 : uniIntervalSupp 0 1 = {0} := by
    ext u
    simp only [mem_uniIntervalSupp, mem_singleton, funext_iff, Fin.forall_fin_one, Pi.zero_apply]
    omega
  exact Shape.ext
    (by rw [fullShape_leftSupp, unitShape_leftSupp]; exact hu1)
    (by rw [fullShape_rightSupp, unitShape_rightSupp]; exact hu1)
    (by rw [fullShape_outSupp, unitShape_outSupp]; exact hu1)

/-- **Lemma 4.1: Parameter symmetry of `Q_{a,b}`** (`MM-rewritten-updated.tex:1299`,
`lem:round-shape`): for all integers `d, a, b ≥ 1`, `Q^d_{a,b} ≅ Q^d_{b,a}`. -/
theorem roundShape_iso_comm {d a b : ℕ} (_hd : 1 ≤ d) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (roundShape d a b).Iso (roundShape d b a) :=
  generalRoundShape_iso_comm d (by rw [fullShape_swap12]; exact Shape.Iso.refl _)

/-- **Lemma 4.1: Scalar effort of `Q_{a,b}`** (`MM-rewritten-updated.tex:1300`, `lem:round-shape`):
for all integers `d, a, b ≥ 1`, `eff(Q^d_{a,b}) = (a + b - 1)^{6d}`. -/
theorem effort_roundShape {d a b : ℕ} (_hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (roundShape d a b).effort = (a + b - 1) ^ (6 * d) := by
  rw [effort_generalRoundShape, Shape.effort_fullShape ha hb]

/-- **Lemma 4.1: Base case `Q_{1,1} = unitShape`** (`MM-rewritten-updated.tex:1302`,
`lem:round-shape`): all three monomial supports of `Q^d_{1,1}` are `{0}` (representing `{1}`). -/
theorem roundShape_one_one (d : ℕ) :
    roundShape d 1 1 = unitShape (d * (1 + 1) + (d * (1 + 1) + d * (1 + 1))) := by
  rw [roundShape, fullShape_one_one, generalRoundShape_unitShape]

/-- **Lemma 4.1: `Q_{1,1}[p, q, r]` computes ordinary `(p, q, r)` matrix multiplication**
(`MM-rewritten-updated.tex:1302`, `lem:round-shape`): evaluating `Q_{1,1}[p, q, r]` multiplies the
unique left matrix input `A 0` by the unique right matrix input `B 0`. -/
theorem roundShape_one_one_eval {R : Type*} [Semiring R] (d p q r : ℕ)
    (A : ((roundShape d 1 1).withDims p q r).LeftInput R)
    (B : ((roundShape d 1 1).withDims p q r).RightInput R)
    (w : ((roundShape d 1 1).withDims p q r).shape.outSupp) :
    ((roundShape d 1 1).withDims p q r).eval A B w =
      A ⟨0, show (0 : Fin _ → ℤ) ∈ (roundShape d 1 1).leftSupp by
          rw [roundShape_one_one, unitShape_leftSupp]; exact mem_singleton_self 0⟩ *
        B ⟨0, show (0 : Fin _ → ℤ) ∈ (roundShape d 1 1).rightSupp by
          rw [roundShape_one_one, unitShape_rightSupp]; exact mem_singleton_self 0⟩ := by
  rw [SelectedProd.eval_apply]
  rcases w with ⟨wval, hw⟩
  have hw0 : (wval : Fin _ → ℤ) = 0 := by
    change wval ∈ (roundShape d 1 1).outSupp at hw
    rw [roundShape_one_one, unitShape_outSupp] at hw
    exact mem_singleton.mp hw
  let u₀ : ((roundShape d 1 1).withDims p q r).shape.leftSupp :=
    ⟨0, show (0 : Fin _ → ℤ) ∈ (roundShape d 1 1).leftSupp by
      rw [roundShape_one_one, unitShape_leftSupp]; exact mem_singleton_self 0⟩
  let v₀ : ((roundShape d 1 1).withDims p q r).shape.rightSupp :=
    ⟨0, show (0 : Fin _ → ℤ) ∈ (roundShape d 1 1).rightSupp by
      rw [roundShape_one_one, unitShape_rightSupp]; exact mem_singleton_self 0⟩
  have hu : ∀ u : ((roundShape d 1 1).withDims p q r).shape.leftSupp, u = u₀ := by
    rintro ⟨uval, h⟩
    apply Subtype.ext
    change uval ∈ (roundShape d 1 1).leftSupp at h
    rw [roundShape_one_one, unitShape_leftSupp] at h
    exact mem_singleton.mp h
  have hv : ∀ v : ((roundShape d 1 1).withDims p q r).shape.rightSupp, v = v₀ := by
    rintro ⟨vval, h⟩
    apply Subtype.ext
    change vval ∈ (roundShape d 1 1).rightSupp at h
    rw [roundShape_one_one, unitShape_rightSupp] at h
    exact mem_singleton.mp h
  rw [Fintype.sum_eq_single u₀ (fun u hne ↦ (hne (hu u)).elim),
    Fintype.sum_eq_single v₀ (fun v hne ↦ (hne (hv v)).elim),
    ite_eq_left (by change (0 : Fin _ → ℤ) + 0 = wval; rw [hw0, add_zero])]

/-- `(unitShape m)[p, q, r]` and `matMulProd p q r` pack into each other exactly in either
direction (both represent ordinary `(p, q, r)` matrix multiplication). -/
theorem hasExactPP_matMulProd_unitShape {K : Type*} [CommRing K] (m p q r : ℕ) :
    HasExactPP K (fun _ : Fin 1 ↦ matMulProd p q r)
      (fun _ : Fin 1 ↦ (unitShape m).withDims p q r) := by
  rw [hasExactPP_iff_isRestriction]
  have h0L : (0 : Fin m → ℤ) ∈ (unitShape m).leftSupp := by
    rw [unitShape_leftSupp]; exact mem_singleton_self 0
  have h0R : (0 : Fin m → ℤ) ∈ (unitShape m).rightSupp := by
    rw [unitShape_rightSupp]; exact mem_singleton_self 0
  have h0O : (0 : Fin m → ℤ) ∈ (unitShape m).outSupp := by
    rw [unitShape_outSupp]; exact mem_singleton_self 0
  let fL : FamilyLeftIdx (fun _ : Fin 1 ↦ matMulProd p q r) →
      FamilyLeftIdx (fun _ : Fin 1 ↦ (unitShape m).withDims p q r) :=
    fun ⟨i, _, a⟩ ↦ ⟨i, ⟨0, h0L⟩, a⟩
  let fR : FamilyRightIdx (fun _ : Fin 1 ↦ matMulProd p q r) →
      FamilyRightIdx (fun _ : Fin 1 ↦ (unitShape m).withDims p q r) :=
    fun ⟨i, _, b⟩ ↦ ⟨i, ⟨0, h0R⟩, b⟩
  let fO : FamilyOutIdx (fun _ : Fin 1 ↦ matMulProd p q r) →
      FamilyOutIdx (fun _ : Fin 1 ↦ (unitShape m).withDims p q r) :=
    fun ⟨i, _, c⟩ ↦ ⟨i, ⟨0, h0O⟩, c⟩
  refine ⟨Cslib.Tensor.incl fL, Cslib.Tensor.incl fR, (Cslib.Tensor.incl fO)ᵀ, ?_⟩
  rw [Cslib.Tensor.restrict_incl]
  funext ⟨i₁, ⟨u, hu⟩, a⟩ ⟨i₂, ⟨v, hv⟩, b⟩ ⟨i₃, ⟨w, hw⟩, c⟩
  rw [Fin.fin_one_eq_zero i₁, Fin.fin_one_eq_zero i₂, Fin.fin_one_eq_zero i₃]
  dsimp only [fL, fR, fO]
  rw [familyTensor_apply_same K, familyTensor_apply_same K, SelectedProd.toTensor_eq,
    SelectedProd.toTensor_eq, Cslib.Tensor.tprod_apply, Cslib.Tensor.tprod_apply]
  have hu0 : (u : Fin 1 → ℤ) = 0 := by
    have h : (u : Fin 1 → ℤ) ∈ (unitShape 1).leftSupp := hu
    rw [unitShape_leftSupp] at h; exact mem_singleton.mp h
  have hv0 : (v : Fin 1 → ℤ) = 0 := by
    have h : (v : Fin 1 → ℤ) ∈ (unitShape 1).rightSupp := hv
    rw [unitShape_rightSupp] at h; exact mem_singleton.mp h
  have hw0 : (w : Fin 1 → ℤ) = 0 := by
    have h : (w : Fin 1 → ℤ) ∈ (unitShape 1).outSupp := hw
    rw [unitShape_outSupp] at h; exact mem_singleton.mp h
  refine congrArg₂ (· * ·) ?_ rfl
  refine ((unitShape m).toTensor_apply K ⟨0, h0L⟩ ⟨0, h0R⟩ ⟨0, h0O⟩).trans
    (?_ : _ = (unitShape 1).toTensor K ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩)
  refine Eq.trans ?_ ((unitShape 1).toTensor_apply K ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩).symm
  change (if (0 : Fin m → ℤ) + 0 = 0 then (1 : K) else 0) = if u + v = w then 1 else 0
  rw [hu0, hv0, hw0, ite_eq_left (add_zero _), ite_eq_left (add_zero _)]

/-- Right-unit isomorphism `S ⊗ unitShape 0 ≅ S` for any shape `S : Shape m`. -/
private theorem shape_tprod_unitShape_zero_iso {m : ℕ} (S : Shape m) :
    (S.tprod (unitShape 0)).Iso S := by
  let e : Fin (m + 0) ≃ Fin m := finCongr (Nat.add_zero m)
  refine Shape.iso_iff.mpr ⟨e, ?_⟩
  have hsupp : ∀ A : Finset (Fin m → ℤ),
      ((A ×ˢ ({0} : Finset (Fin 0 → ℤ))).map (concatMonomialEmb m 0)).map
        (renameMonomialEmb e) = A := by
    intro A
    ext u
    simp only [mem_map, mem_product, mem_singleton]
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, rfl⟩, rfl⟩, rfl⟩
      have heq : renameMonomialEmb e (concatMonomialEmb m 0 (a, 0)) = a := by
        funext i
        have hcast : e.symm i = Fin.castAdd 0 i := rfl
        rw [renameMonomialEmb_apply, hcast, concatMonomialEmb_castAdd]
      rwa [heq]
    · intro hu
      refine ⟨concatMonomialEmb m 0 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
      funext i
      have hcast : e.symm i = Fin.castAdd 0 i := rfl
      rw [renameMonomialEmb_apply, hcast, concatMonomialEmb_castAdd]
  exact Shape.ext
    (by rw [Shape.rename_leftSupp, Shape.tprod_leftSupp, unitShape_leftSupp, hsupp])
    (by rw [Shape.rename_rightSupp, Shape.tprod_rightSupp, unitShape_rightSupp, hsupp])
    (by rw [Shape.rename_outSupp, Shape.tprod_outSupp, unitShape_outSupp, hsupp])

/-! ### Section 4.2: Round Packing (Lemma 4.2, `lem:round`) -/

private theorem hasExactPP_refl {K : Type*} [CommRing K] {m : ℕ} (T : Fin m → SelectedProd) :
    HasExactPP K T T :=
  (hasExactPP_iff_isRestriction T T).mpr (Cslib.Tensor.IsRestriction.refl _)

private theorem hasExactPP_reindex_counts {K : Type*} [CommRing K] {m m' n n' : ℕ}
    {T : SelectedProd} {S : SelectedProd} (hm : m' = m) (hn : n = n')
    (h : HasExactPP K (fun _ : Fin m ↦ T) (fun _ : Fin n ↦ S)) :
    HasExactPP K (fun _ : Fin m' ↦ T) (fun _ : Fin n' ↦ S) := by
  subst hm hn; exact h

private theorem hasModEpsPP_reindex_counts {K : Type*} [CommRing K] {m m' n n' : ℕ}
    {T : SelectedProd} {S : SelectedProd} (hm : m' = m) (hn : n = n')
    (h : HasModEpsPP K (fun _ : Fin m ↦ T) (fun _ : Fin n ↦ S)) :
    HasModEpsPP K (fun _ : Fin m' ↦ T) (fun _ : Fin n' ↦ S) := by
  subst hm hn; exact h

private theorem triple_step_iso {v : ℕ} (P : Shape v) (d k p q r : ℕ) :
    (((generalPairedShape d P).withDims 1 1 k).tprod
      ((((generalPairedShape d P).withDims 1 1 k).swap12.tprod
        ((generalPairedShape d P).withDims 1 1 k).swap13).tprod
        ((unitShape 0).withDims p q r))).Iso
      ((generalRoundShape d P).withDims (k * p) (k * q) (k * r)) := by
  let T := generalPairedShape d P
  refine SelectedProd.iso_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · change (T.tprod ((T.swap12.tprod T.swap13).tprod (unitShape 0))).Iso (generalRoundShape d P)
    exact ((Shape.Iso.tprod_assoc T (T.swap12.tprod T.swap13) (unitShape 0)).symm).trans
      (shape_tprod_unitShape_zero_iso (generalRoundShape d P))
  · rw [SelectedProd.swap12_withDims, SelectedProd.swap13_withDims]
    simp only [SelectedProd.tprod_p, Shape.withDims_p]; ring
  · rw [SelectedProd.swap12_withDims, SelectedProd.swap13_withDims]
    simp only [SelectedProd.tprod_q, Shape.withDims_q]; ring
  · rw [SelectedProd.swap12_withDims, SelectedProd.swap13_withDims]
    simp only [SelectedProd.tprod_r, Shape.withDims_r]; ring

private theorem triple_packing_exact {K : Type*} [CommRing K] {v d u w n : ℕ} (hn : n ≤ 2 * w)
    {Pt Ps : Shape v} (p q r : ℕ)
    (h : HasExactPP K (fun _ : Fin w ↦ (generalPairedShape d Pt).withDims 1 1 w)
      (fun _ : Fin n ↦ (generalPairedShape d Ps).withDims 1 1 u)) :
    HasExactPP K (fun _ : Fin (w ^ 3) ↦ (generalRoundShape d Pt).withDims (w * p) (w * q) (w * r))
      (fun _ : Fin (8 * w ^ 3) ↦ (generalRoundShape d Ps).withDims (u * p) (u * q) (u * r)) := by
  have hpad : HasExactPP K (fun _ : Fin w ↦ (generalPairedShape d Pt).withDims 1 1 w)
      (fun _ : Fin (2 * w) ↦ (generalPairedShape d Ps).withDims 1 1 u) :=
    HasExactPP.addUnusedSources (Fin.castLE hn) (Fin.castLE_injective hn) h
  have h12 := hpad.roleExchange (Equiv.swap 0 1)
  have h13 := hpad.roleExchange (Equiv.swap 0 2)
  have hid := hasExactPP_refl (K := K) (fun _ : Fin 1 ↦ (unitShape 0).withDims p q r)
  have hcomb := hpad.tprod ((h12.tprod h13).tprod hid)
  have hiso := hcomb.congr_iso
    (fun _ ↦ triple_step_iso Pt d w p q r)
    (fun _ ↦ triple_step_iso Ps d u p q r)
  exact hasExactPP_reindex_counts (by ring) (by ring) hiso

private theorem triple_packing_modEps {K : Type*} [CommRing K] {v d u w n : ℕ} (hn : n ≤ 2 * w)
    {Pt Ps : Shape v} (p q r : ℕ)
    (h : HasModEpsPP K (fun _ : Fin w ↦ (generalPairedShape d Pt).withDims 1 1 w)
      (fun _ : Fin n ↦ (generalPairedShape d Ps).withDims 1 1 u)) :
    HasModEpsPP K
      (fun _ : Fin (w ^ 3) ↦ (generalRoundShape d Pt).withDims (w * p) (w * q) (w * r))
      (fun _ : Fin (8 * w ^ 3) ↦ (generalRoundShape d Ps).withDims (u * p) (u * q) (u * r)) := by
  have hpad : HasModEpsPP K (fun _ : Fin w ↦ (generalPairedShape d Pt).withDims 1 1 w)
      (fun _ : Fin (2 * w) ↦ (generalPairedShape d Ps).withDims 1 1 u) :=
    HasModEpsPP.addUnusedSources (Fin.castLE hn) (Fin.castLE_injective hn) h
  have h12 := hpad.roleExchange (Equiv.swap 0 1)
  have h13 := hpad.roleExchange (Equiv.swap 0 2)
  have hid :=
    (hasExactPP_refl (K := K) (fun _ : Fin 1 ↦ (unitShape 0).withDims p q r)).toHasModEpsPP
  have hcomb := hpad.tprod ((h12.tprod h13).tprod hid)
  have hiso := hcomb.congr_iso
    (fun _ ↦ triple_step_iso Pt d w p q r)
    (fun _ ↦ triple_step_iso Ps d u p q r)
  exact hasModEpsPP_reindex_counts (by ring) (by ring) hiso

/-- **General round packing (exact form)** (`MM-rewritten-updated.tex:1358,1579`, Lemma 4.2 and
Remark 4.5). -/
theorem general_round_packing_exact {K : Type*} [CommRing K] {v d u w n₁ n₂ x : ℕ}
    (_hd : 1 ≤ d) (_hu : 1 ≤ u) (_hw : 1 ≤ w) (_huw : u ≤ w) (_hx : 1 ≤ x)
    (hn₁ : n₁ ≤ 2 * w) (hn₂ : n₂ ≤ 2 * w)
    {P_LL P_LL' P_L'L P_L'L' : Shape v} (hsym : P_L'L.Iso P_LL'.swap12)
    (h₁ : HasExactPP K (fun _ : Fin w ↦ (generalPairedShape d P_LL).withDims 1 1 w)
      (fun _ : Fin n₁ ↦ (generalPairedShape d P_LL').withDims 1 1 u))
    (h₂ : HasExactPP K (fun _ : Fin w ↦ (generalPairedShape d P_L'L).withDims 1 1 w)
      (fun _ : Fin n₂ ↦ (generalPairedShape d P_L'L').withDims 1 1 u)) :
    let Λ := (w / u) ^ 2
    HasExactPP K
      (fun _ : Fin (w ^ 3) ↦
        (generalRoundShape d P_LL).withDims (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
      (fun _ : Fin (64 * w ^ 3) ↦
        (generalRoundShape d P_L'L').withDims (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) := by
  intro Λ
  have hstage1 : HasExactPP K
      (fun _ : Fin (w ^ 3) ↦
        (generalRoundShape d P_LL).withDims (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
      (fun _ : Fin (8 * w ^ 3) ↦
        (generalRoundShape d P_L'L).withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x))) := by
    have ht1 := triple_packing_exact hn₁ (w * Λ * x) (w * Λ * x) (w * Λ * x) h₁
    have hd1 : w * (w * Λ * x) = w ^ 2 * Λ * x := by ring
    have hd2 : u * (w * Λ * x) = w * (u * Λ * x) := by ring
    rw [hd1, hd2] at ht1
    have hS_iso : ∀ _ : Fin (8 * w ^ 3),
        ((generalRoundShape d P_LL').withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x))).Iso
        ((generalRoundShape d P_L'L).withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x))) :=
      fun _ ↦ SelectedProd.iso_iff.mpr ⟨generalRoundShape_iso_comm d hsym, rfl, rfl, rfl⟩
    exact HasExactPP.congr_iso (fun _ ↦ SelectedProd.Iso.refl _) hS_iso ht1
  have hstage2 : HasExactPP K
      (fun _ : Fin (8 * w ^ 3) ↦
        (generalRoundShape d P_L'L).withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x)))
      (fun _ : Fin (64 * w ^ 3) ↦
        (generalRoundShape d P_L'L').withDims
          (u * (u * Λ * x)) (u * (u * Λ * x)) (u * (u * Λ * x))) :=
    hasExactPP_reindex_counts rfl (by ring)
      ((triple_packing_exact hn₂ (u * Λ * x) (u * Λ * x) (u * Λ * x) h₂).repeat 8)
  have hside : u * (u * Λ * x) ≤ w ^ 2 * x := by
    have hdu : u * (w / u) ≤ w := Nat.mul_div_le w u
    have hsq : u * (u * Λ) ≤ w ^ 2 := by
      calc u * (u * Λ) = (u * (w / u)) ^ 2 := by dsimp only [Λ]; ring
        _ ≤ w ^ 2 := Nat.pow_le_pow_left hdu 2
    calc u * (u * Λ * x) = u * (u * Λ) * x := by ring
      _ ≤ w ^ 2 * x := Nat.mul_le_mul_right x hsq
  exact HasExactPP.padSource
    (S := fun _ ↦
      (generalRoundShape d P_L'L').withDims (u * (u * Λ * x)) (u * (u * Λ * x)) (u * (u * Λ * x)))
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ hside) (fun _ ↦ hside) (fun _ ↦ hside)
    (hstage1.comp hstage2)

/-- **General round packing (modulo-`ε` form)** (`MM-rewritten-updated.tex:1358,1579`, Lemma 4.2 and
Remark 4.5). -/
theorem general_round_packing_modEps {K : Type*} [CommRing K] {v d u w n₁ n₂ x : ℕ}
    (_hd : 1 ≤ d) (_hu : 1 ≤ u) (_hw : 1 ≤ w) (_huw : u ≤ w) (_hx : 1 ≤ x)
    (hn₁ : n₁ ≤ 2 * w) (hn₂ : n₂ ≤ 2 * w)
    {P_LL P_LL' P_L'L P_L'L' : Shape v} (hsym : P_L'L.Iso P_LL'.swap12)
    (h₁ : HasModEpsPP K (fun _ : Fin w ↦ (generalPairedShape d P_LL).withDims 1 1 w)
      (fun _ : Fin n₁ ↦ (generalPairedShape d P_LL').withDims 1 1 u))
    (h₂ : HasModEpsPP K (fun _ : Fin w ↦ (generalPairedShape d P_L'L).withDims 1 1 w)
      (fun _ : Fin n₂ ↦ (generalPairedShape d P_L'L').withDims 1 1 u)) :
    let Λ := (w / u) ^ 2
    HasModEpsPP K
      (fun _ : Fin (w ^ 3) ↦
        (generalRoundShape d P_LL).withDims (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
      (fun _ : Fin (64 * w ^ 3) ↦
        (generalRoundShape d P_L'L').withDims (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) := by
  intro Λ
  have hstage1 : HasModEpsPP K
      (fun _ : Fin (w ^ 3) ↦
        (generalRoundShape d P_LL).withDims (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
      (fun _ : Fin (8 * w ^ 3) ↦
        (generalRoundShape d P_L'L).withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x))) := by
    have ht1 := triple_packing_modEps hn₁ (w * Λ * x) (w * Λ * x) (w * Λ * x) h₁
    have hd1 : w * (w * Λ * x) = w ^ 2 * Λ * x := by ring
    have hd2 : u * (w * Λ * x) = w * (u * Λ * x) := by ring
    rw [hd1, hd2] at ht1
    have hS_iso : ∀ _ : Fin (8 * w ^ 3),
        ((generalRoundShape d P_LL').withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x))).Iso
        ((generalRoundShape d P_L'L).withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x))) :=
      fun _ ↦ SelectedProd.iso_iff.mpr ⟨generalRoundShape_iso_comm d hsym, rfl, rfl, rfl⟩
    exact HasModEpsPP.congr_iso (fun _ ↦ SelectedProd.Iso.refl _) hS_iso ht1
  have hstage2 : HasModEpsPP K
      (fun _ : Fin (8 * w ^ 3) ↦
        (generalRoundShape d P_L'L).withDims
          (w * (u * Λ * x)) (w * (u * Λ * x)) (w * (u * Λ * x)))
      (fun _ : Fin (64 * w ^ 3) ↦
        (generalRoundShape d P_L'L').withDims
          (u * (u * Λ * x)) (u * (u * Λ * x)) (u * (u * Λ * x))) :=
    hasModEpsPP_reindex_counts rfl (by ring)
      ((triple_packing_modEps hn₂ (u * Λ * x) (u * Λ * x) (u * Λ * x) h₂).repeat 8)
  have hside : u * (u * Λ * x) ≤ w ^ 2 * x := by
    have hdu : u * (w / u) ≤ w := Nat.mul_div_le w u
    have hsq : u * (u * Λ) ≤ w ^ 2 := by
      calc u * (u * Λ) = (u * (w / u)) ^ 2 := by dsimp only [Λ]; ring
        _ ≤ w ^ 2 := Nat.pow_le_pow_left hdu 2
    calc u * (u * Λ * x) = u * (u * Λ) * x := by ring
      _ ≤ w ^ 2 * x := Nat.mul_le_mul_right x hsq
  exact HasModEpsPP.padSource
    (S := fun _ ↦
      (generalRoundShape d P_L'L').withDims (u * (u * Λ * x)) (u * (u * Λ * x)) (u * (u * Λ * x)))
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ hside) (fun _ ↦ hside) (fun _ ↦ hside)
    (hstage1.comp hstage2)

/-- **Lemma 4.2: A round (exact form)** (`MM-rewritten-updated.tex:1358`, `lem:round`):
for all `d, L, L', u, w ≥ 1` with `u ≤ w`, `n₁, n₂ ≤ 2 w`, and `x ≥ 1`, exact PPs packing `w`
copies of `T^d_{L,L}[1,1,w]` using `n₁` copies of `T^d_{L,L'}[1,1,u]` and `w` copies of
`T^d_{L',L}[1,1,w]` using `n₂` copies of `T^d_{L',L'}[1,1,u]` yield an exact PP packing `w^3` copies
of `Q^d_{L,L}[w^2 Λ x, w^2 Λ x, w^2 Λ x]` using `64 w^3` copies of
`Q^d_{L',L'}[w^2 x, w^2 x, w^2 x]`, where `Λ = ⌊w / u⌋^2`. -/
theorem round_packing_exact {K : Type*} [CommRing K] {d L L' u w n₁ n₂ x : ℕ}
    (hd : 1 ≤ d) (_hL : 1 ≤ L) (_hL' : 1 ≤ L') (hu : 1 ≤ u) (hw : 1 ≤ w) (huw : u ≤ w)
    (hx : 1 ≤ x) (hn₁ : n₁ ≤ 2 * w) (hn₂ : n₂ ≤ 2 * w)
    (h₁ : HasExactPP K (fun _ : Fin w ↦ (pairedShape d L L).withDims 1 1 w)
      (fun _ : Fin n₁ ↦ (pairedShape d L L').withDims 1 1 u))
    (h₂ : HasExactPP K (fun _ : Fin w ↦ (pairedShape d L' L).withDims 1 1 w)
      (fun _ : Fin n₂ ↦ (pairedShape d L' L').withDims 1 1 u)) :
    let Λ := (w / u) ^ 2
    HasExactPP K
      (fun _ : Fin (w ^ 3) ↦
        (roundShape d L L).withDims (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
      (fun _ : Fin (64 * w ^ 3) ↦
        (roundShape d L' L').withDims (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) :=
  general_round_packing_exact hd hu hw huw hx hn₁ hn₂
    (by rw [fullShape_swap12]; exact Shape.Iso.refl _) h₁ h₂

/-- **Lemma 4.2: A round (modulo-`ε` form)** (`MM-rewritten-updated.tex:1358`, `lem:round`):
for all `d, L, L', u, w ≥ 1` with `u ≤ w`, `n₁, n₂ ≤ 2 w`, and `x ≥ 1`, PPs modulo `ε` packing `w`
copies of `T^d_{L,L}[1,1,w]` using `n₁` copies of `T^d_{L,L'}[1,1,u]` and `w` copies of
`T^d_{L',L}[1,1,w]` using `n₂` copies of `T^d_{L',L'}[1,1,u]` yield a PP modulo `ε` packing `w^3`
copies of `Q^d_{L,L}[w^2 Λ x, w^2 Λ x, w^2 Λ x]` using `64 w^3` copies of
`Q^d_{L',L'}[w^2 x, w^2 x, w^2 x]`, where `Λ = ⌊w / u⌋^2`. -/
theorem round_packing_modEps {K : Type*} [CommRing K] {d L L' u w n₁ n₂ x : ℕ}
    (hd : 1 ≤ d) (_hL : 1 ≤ L) (_hL' : 1 ≤ L') (hu : 1 ≤ u) (hw : 1 ≤ w) (huw : u ≤ w)
    (hx : 1 ≤ x) (hn₁ : n₁ ≤ 2 * w) (hn₂ : n₂ ≤ 2 * w)
    (h₁ : HasModEpsPP K (fun _ : Fin w ↦ (pairedShape d L L).withDims 1 1 w)
      (fun _ : Fin n₁ ↦ (pairedShape d L L').withDims 1 1 u))
    (h₂ : HasModEpsPP K (fun _ : Fin w ↦ (pairedShape d L' L).withDims 1 1 w)
      (fun _ : Fin n₂ ↦ (pairedShape d L' L').withDims 1 1 u)) :
    let Λ := (w / u) ^ 2
    HasModEpsPP K
      (fun _ : Fin (w ^ 3) ↦
        (roundShape d L L).withDims (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
      (fun _ : Fin (64 * w ^ 3) ↦
        (roundShape d L' L').withDims (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) :=
  general_round_packing_modEps hd hu hw huw hx hn₁ hn₂
    (by rw [fullShape_swap12]; exact Shape.Iso.refl _) h₁ h₂

/-- Compression rate of a single round (`MM-rewritten-updated.tex:1457`):
`(Λ^3 / 64) · ((2 L - 1) / (2 L' - 1))^{6d}`, independent of `x ≥ 1`. -/
theorem compressionRate_round_packing {d L L' u w x : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hw : 1 ≤ w) (hx : 1 ≤ x) :
    let Λ := (w / u) ^ 2
    compressionRate
      (fun _ : Fin (w ^ 3) ↦
        (roundShape d L L).withDims (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
      (fun _ : Fin (64 * w ^ 3) ↦
        (roundShape d L' L').withDims (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) =
      ((Λ : ℝ) ^ 3 / 64) * (((2 * L - 1 : ℕ) : ℝ) / ((2 * L' - 1 : ℕ) : ℝ)) ^ (6 * d) := by
  intro Λ
  simp only [compressionRate_eq, totalEffort_eq, SelectedProd.effort_eq, Finset.sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]
  change ((w ^ 3 * ((w ^ 2 * Λ * x) * (w ^ 2 * Λ * x) * (w ^ 2 * Λ * x) *
      (roundShape d L L).effort) : ℕ) : ℝ) /
    (((64 * w ^ 3) * ((w ^ 2 * x) * (w ^ 2 * x) * (w ^ 2 * x) *
      (roundShape d L' L').effort) : ℕ) : ℝ) = _
  rw [effort_roundShape hd hL hL, effort_roundShape hd hL' hL',
    show L + L = 2 * L by ring, show L' + L' = 2 * L' by ring]
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL'0 : ((2 * L' - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_pow]
  push_cast
  field_simp

/-! ### Section 4.2: Remark 4.5, Theorem 4.3, and Corollary 4.4 -/

/-- Choosing an amplification exponent `d ≥ 1` so that `2 ≤ w / u` (hence `4 ≤ Λ`) and
`64 · (ρ^κ)^{6d} < Λ^τ` (`MM-rewritten-updated.tex:1444`, eq. (10)). -/
private theorem exists_round_exponent {m n : ℕ} {ρ κ τ : ℝ}
    (hn : 1 ≤ n) (hmn : n < m) (hρ : 1 < ρ) (hκ : 0 < κ)
    (hτ : 3 * κ * Real.log ρ / (2 * Real.log ((m : ℝ) / (n : ℝ))) < τ) :
    ∃ d : ℕ, 1 ≤ d ∧
      let u := n ^ (2 * d)
      let w := ⌈((m : ℝ) ^ (2 * d)) / ((d : ℝ) + 1)⌉₊
      let Λ := (w / u) ^ 2
      2 ≤ w / u ∧ 64 * (ρ ^ κ) ^ (6 * d) < (Λ : ℝ) ^ τ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : 1 < (m : ℝ) / (n : ℝ) := (one_lt_div hn_pos).mpr (by exact_mod_cast hmn)
  set α := Real.log ((m : ℝ) / (n : ℝ))
  have hα : 0 < α := Real.log_pos hratio
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have h2α : 0 < 2 * α := by linarith
  have hnum_pos : 0 < 3 * κ * Real.log ρ := mul_pos (mul_pos (by norm_num) hκ) hlogρ
  have hτ_pos : 0 < τ := lt_trans (div_pos hnum_pos h2α) hτ
  have hgap : 3 * κ * Real.log ρ < 2 * α * τ := by
    have := (div_lt_iff₀ h2α).mp hτ
    linarith
  set δ := 2 * α * τ - 3 * κ * Real.log ρ
  have hδ : 0 < δ := by linarith
  -- Use `log (2(d+1)) ≤ 2 β d + C₀` via `Real.log_le_sub_one_of_pos` at `β · 2(d+1)`
  let β : ℝ := min (α / 2) (δ / (4 * τ))
  have hβ : 0 < β := lt_min (by linarith) (div_pos hδ (by linarith))
  have hβ1 : β ≤ α / 2 := min_le_left _ _
  have hβ2 : 4 * τ * β ≤ δ := by
    have := mul_le_mul_of_nonneg_left (min_le_right (α / 2) (δ / (4 * τ)))
      (by positivity : 0 ≤ 4 * τ)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  let C₀ : ℝ := 2 * β - Real.log β
  have hlog_bound : ∀ d : ℕ, Real.log (2 * ((d : ℝ) + 1)) ≤ 2 * β * (d : ℝ) + C₀ := fun d ↦ by
    have hx : 0 < β * (2 * ((d : ℝ) + 1)) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_mul hβ.ne' (by positivity)] at h1
    linarith
  obtain ⟨D, hD⟩ := exists_nat_gt
    (max 1 (max ((C₀ + Real.log 4) / α) ((2 * τ * C₀ + Real.log 64) / δ)))
  have hD1 : 1 ≤ D := by
    have : (1 : ℝ) < (D : ℝ) := lt_of_le_of_lt (le_max_left _ _) hD
    exact_mod_cast this.le
  have hD_α : C₀ + Real.log 4 < α * (D : ℝ) := by
    have : (C₀ + Real.log 4) / α < (D : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hD
    have := (div_lt_iff₀ hα).mp this
    linarith
  have hD_δ : 2 * τ * C₀ + Real.log 64 < δ * (D : ℝ) := by
    have : (2 * τ * C₀ + Real.log 64) / δ < (D : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hD
    have := (div_lt_iff₀ hδ).mp this
    linarith
  refine ⟨D, hD1, ?_⟩
  set u := n ^ (2 * D)
  set w := ⌈((m : ℝ) ^ (2 * D)) / ((D : ℝ) + 1)⌉₊
  set Λ := (w / u) ^ 2
  have hu_pos : (0 : ℝ) < (u : ℝ) := by dsimp only [u]; positivity
  -- Lower bound `(w : ℝ) / (u : ℝ) ≥ ((m/n)^{2D}) / (D + 1) > 4`
  have hw_div_ge : ((m : ℝ) / (n : ℝ)) ^ (2 * D) / ((D : ℝ) + 1) ≤ (w : ℝ) / (u : ℝ) := by
    have hceil : ((m : ℝ) ^ (2 * D)) / ((D : ℝ) + 1) ≤ (w : ℝ) := Nat.le_ceil _
    have hdiv := div_le_div_of_nonneg_right hceil hu_pos.le
    have hlhs : ((m : ℝ) ^ (2 * D)) / ((D : ℝ) + 1) / (u : ℝ) =
        ((m : ℝ) / (n : ℝ)) ^ (2 * D) / ((D : ℝ) + 1) := by
      have hu_cast : (u : ℝ) = (n : ℝ) ^ (2 * D) := by dsimp only [u]; push_cast; rfl
      rw [hu_cast, div_pow, div_right_comm]
    rwa [hlhs] at hdiv
  have hlog_lhs : ∀ (x : ℝ), 0 < x → Real.log (((m : ℝ) / (n : ℝ)) ^ (2 * D) / x) =
      2 * (D : ℝ) * α - Real.log x := fun x hx ↦ by
    rw [Real.log_div (by positivity) hx.ne', Real.log_pow]; push_cast; ring
  have hgt4 : (4 : ℝ) < ((m : ℝ) / (n : ℝ)) ^ (2 * D) / ((D : ℝ) + 1) := by
    have hlb := hlog_bound D
    have hld : Real.log ((D : ℝ) + 1) ≤ Real.log (2 * ((D : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog4 : Real.log 4 < Real.log (((m : ℝ) / (n : ℝ)) ^ (2 * D) / ((D : ℝ) + 1)) := by
      rw [hlog_lhs _ (by positivity)]
      have hβD : 2 * β * (D : ℝ) ≤ α * (D : ℝ) := by nlinarith
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog4
  have hwu_gt4 : (4 : ℝ) < (w : ℝ) / (u : ℝ) := lt_of_lt_of_le hgt4 hw_div_ge
  -- Deduce `2 ≤ w / u` and `(w : ℝ) / (2 * u) ≤ ((w / u : ℕ) : ℝ)`
  have hq_gt : (w : ℝ) / (u : ℝ) - 1 < ((w / u : ℕ) : ℝ) := by
    have hlt : w < (w / u + 1) * u := by
      have h1 := Nat.div_add_mod w u
      have h2 : w % u < u := Nat.mod_lt w (by dsimp only [u]; positivity)
      nlinarith
    have hltR : (w : ℝ) < (((w / u : ℕ) : ℝ) + 1) * (u : ℝ) := by exact_mod_cast hlt
    have := (div_lt_iff₀ hu_pos).mpr hltR
    linarith
  have hwu_ge2 : 2 ≤ w / u := by
    have : (3 : ℝ) < ((w / u : ℕ) : ℝ) := by linarith
    have hn3 : 3 < w / u := by exact_mod_cast this
    omega
  have hq_half : ((m : ℝ) / (n : ℝ)) ^ (2 * D) / (2 * ((D : ℝ) + 1)) ≤ ((w / u : ℕ) : ℝ) := by
    have h1 : (w : ℝ) / (2 * (u : ℝ)) ≤ (w : ℝ) / (u : ℝ) - 1 := by
      have : (w : ℝ) / (2 * (u : ℝ)) = ((w : ℝ) / (u : ℝ)) / 2 := by ring
      linarith
    have h2 : ((m : ℝ) / (n : ℝ)) ^ (2 * D) / (2 * ((D : ℝ) + 1)) ≤ (w : ℝ) / (2 * (u : ℝ)) := by
      have ha : ((m : ℝ) / (n : ℝ)) ^ (2 * D) / (2 * ((D : ℝ) + 1)) =
          (((m : ℝ) / (n : ℝ)) ^ (2 * D) / ((D : ℝ) + 1)) / 2 := by
        rw [div_div, mul_comm ((D : ℝ) + 1) 2]
      have hb : (w : ℝ) / (2 * (u : ℝ)) = ((w : ℝ) / (u : ℝ)) / 2 := by
        rw [div_div, mul_comm (u : ℝ) 2]
      linarith
    linarith
  refine ⟨hwu_ge2, ?_⟩
  have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by
    have : 1 ≤ Λ := by dsimp only [Λ]; nlinarith
    exact_mod_cast (by omega : 0 < Λ)
  have hlogΛ : 4 * α * (D : ℝ) - 2 * Real.log (2 * ((D : ℝ) + 1)) ≤ Real.log (Λ : ℝ) := by
    have hcast : (Λ : ℝ) = ((w / u : ℕ) : ℝ) ^ 2 := by dsimp only [Λ]; push_cast; rfl
    have hq_pos : (0 : ℝ) < ((m : ℝ) / (n : ℝ)) ^ (2 * D) / (2 * ((D : ℝ) + 1)) := by positivity
    have hlogq := Real.log_le_log hq_pos hq_half
    rw [hlog_lhs _ (by positivity)] at hlogq
    rw [hcast, Real.log_pow]
    push_cast
    linarith
  have hlog_ineq : Real.log (64 * (ρ ^ κ) ^ (6 * D)) < Real.log ((Λ : ℝ) ^ τ) := by
    have hρ_pos : 0 < ρ := by linarith
    have hρκ_pos : 0 < ρ ^ κ := Real.rpow_pos_of_pos hρ_pos κ
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hρ_pos,
      Real.log_rpow hΛ_pos]
    push_cast
    have hlb := hlog_bound D
    have h1 : τ * (4 * α * (D : ℝ) - 2 * Real.log (2 * ((D : ℝ) + 1))) ≤ τ * Real.log (Λ : ℝ) :=
      mul_le_mul_of_nonneg_left hlogΛ hτ_pos.le
    have h2 : τ * Real.log (2 * ((D : ℝ) + 1)) ≤ 2 * τ * β * (D : ℝ) + τ * C₀ := by
      have := mul_le_mul_of_nonneg_left hlb hτ_pos.le
      linarith
    have h3 : 4 * τ * β * (D : ℝ) ≤ δ * (D : ℝ) :=
      mul_le_mul_of_nonneg_right hβ2 (Nat.cast_nonneg D)
    have h4 : 4 * α * τ = 6 * κ * Real.log ρ + 2 * δ := by dsimp only [δ]; ring
    nlinarith
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_ineq

/-- **Remark 4.5: Fixed matrix multiplication identity from general dual shape families**
(`MM-rewritten-updated.tex:1562–1589`):
let `m > n ≥ 1`, `ρ > 1`, `C ≥ 0`, `κ > 0`, `C_eff > 0`, and let `P : ℕ → ℕ → Shape v` be shapes
such that:
1. for each fixed first index `a ≥ 1`, all `P a b` (`b ≥ 1`) share left monomial support `I a`,
2. `P b a ≅ (P a b)^{12}` for all `a, b ≥ 1`,
3. `P 1 1 = unitShape v` (so `P_{1,1}[p, q, r]` is ordinary matrix multiplication),
4. `eff(P_{L,L}) ≤ C_eff · L^κ` for all `L ≥ 1`, and
5. for every `L ≥ 1`, there exists `L' ≥ 1` with `L' ≤ ρ L + C` such that for both `a = L` and
   `a = L'`, there exists a rational SL-PP modulo `ε` packing `m` scalar targets (each `P_{a,L}` or
   `P_{a,L}^{23}`) using `n` scalar sources `P_{a,L'}`.

Then for every `τ > 3 κ log ρ / (2 log (m / n))`, there exist integers `V ≥ 2` and `R ≥ 1` with
`R < V^τ` and an exact rational bilinear algorithm for `V × V` matrix multiplication using `R`
scalar multiplications. -/
theorem general_dual_shapes_identity {v m n : ℕ} {ρ C κ C_eff τ : ℝ}
    (hn : 1 ≤ n) (hmn : n < m) (hρ : 1 < ρ) (hC : 0 ≤ C) (hκ : 0 < κ) (hCeff : 0 < C_eff)
    (P : ℕ → ℕ → Shape v) (I : ℕ → Finset (Fin v → ℤ))
    (hleft : ∀ a b, 1 ≤ a → 1 ≤ b → (P a b).leftSupp = I a)
    (hsym : ∀ a b, 1 ≤ a → 1 ≤ b → (P b a).Iso (P a b).swap12)
    (hunit : P 1 1 = unitShape v)
    (heff : ∀ L, 1 ≤ L → ((P L L).effort : ℝ) ≤ C_eff * (L : ℝ) ^ κ)
    (hstep : ∀ (L : ℕ) (hL : 1 ≤ L), ∃ (L' : ℕ) (hL' : 1 ≤ L'), (L' : ℝ) ≤ ρ * (L : ℝ) + C ∧
      (∃ (T₁ : Fin m → SelectedProd) (hT₁ : SameLeftWitness v (I L) 1 1 T₁),
        (∀ i, T₁ i = (P L L).withDims 1 1 1 ∨ T₁ i = (P L L).dual.withDims 1 1 1) ∧
        HasModEpsSLPP ℚ hT₁
          (SameLeftWitness.ofShapes (fun _ : Fin n ↦ hleft L L' hL hL') 1 1 1)) ∧
      (∃ (T₂ : Fin m → SelectedProd) (hT₂ : SameLeftWitness v (I L') 1 1 T₂),
        (∀ i, T₂ i = (P L' L).withDims 1 1 1 ∨ T₂ i = (P L' L).dual.withDims 1 1 1) ∧
        HasModEpsSLPP ℚ hT₂
          (SameLeftWitness.ofShapes (fun _ : Fin n ↦ hleft L' L' hL' hL') 1 1 1)))
    (hτ : 3 * κ * Real.log ρ / (2 * Real.log ((m : ℝ) / (n : ℝ))) < τ) :
    ∃ V R : ℕ, 2 ≤ V ∧ 1 ≤ R ∧ (R : ℝ) < (V : ℝ) ^ τ ∧ HasMatMulBilinearAlgo V R := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨d, hd, hwu2, hgrowth⟩ := exists_round_exponent hn hmn hρ hκ hτ
  set u := n ^ (2 * d)
  set w := ⌈((m : ℝ) ^ (2 * d)) / ((d : ℝ) + 1)⌉₊
  set Λ := (w / u) ^ 2
  have hu1 : 1 ≤ u := Nat.one_le_pow _ _ hn
  have huw : u ≤ w := by
    have := Nat.mul_div_le w u
    nlinarith
  have hw1 : 1 ≤ w := hu1.trans huw
  have hΛ4 : 4 ≤ Λ := by dsimp only [Λ]; nlinarith
  have hΛ1 : 1 ≤ Λ := by omega
  -- Helper producing one `(1, 1, w)` PP from one scalar SL-PP via Lemmas 3.2, 3.4, and 2.10
  have mk_pp : ∀ {a b b' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hb' : 1 ≤ b'),
      (∃ (T : Fin m → SelectedProd) (hT : SameLeftWitness v (I a) 1 1 T),
        (∀ i, T i = (P a b).withDims 1 1 1 ∨ T i = (P a b).dual.withDims 1 1 1) ∧
        HasModEpsSLPP ℚ hT
          (SameLeftWitness.ofShapes (fun _ : Fin n ↦ hleft a b' ha hb') 1 1 1)) →
      HasModEpsPP ℚ (fun _ : Fin w ↦ (generalPairedShape d (P a b)).withDims 1 1 w)
        (fun _ : Fin (2 * w - 1) ↦ (generalPairedShape d (P a b')).withDims 1 1 u) := by
    rintro a b b' ha hb hb' ⟨T, hT, hPD, hsl⟩
    obtain ⟨U, hUL, hUIso, hamp⟩ := same_left_amplification_general_modEps hd hm1 hn
      le_rfl le_rfl le_rfl (hleft a b ha hb) (hleft a b' ha hb') hPD hT hsl
    have h1pow : (1 * 1) ^ d = 1 := by simp
    have h1pow2 : 1 ^ (2 * d) = 1 := by simp
    have hamp1 : HasModEpsSLPP ℚ (SameLeftWitness.ofShapes hUL 1 1 1)
        (SameLeftWitness.ofShapes
          (fun _ : Fin u ↦ generalPairedShape_leftSupp d (hleft a b' ha hb')) 1 1 1) := by
      simpa only [h1pow, h1pow2] using hamp
    have hsep : HasModEpsPP ℚ (fun i ↦ (U i).withDims 1 1 w)
        (fun _ : Fin (2 * w - 1) ↦ (generalPairedShape d (P a b')).withDims 1 1 u) := by
      simpa only [mul_one] using sl_to_pp hu1 hw1 le_rfl le_rfl le_rfl hUL
        (generalPairedShape_leftSupp d (hleft a b' ha hb')) hamp1
    have hT_iso : ∀ i : Fin w,
        ((U i).withDims 1 1 w).Iso ((generalPairedShape d (P a b)).withDims 1 1 w) :=
      fun i ↦ SelectedProd.iso_iff.mpr ⟨hUIso i, rfl, rfl, rfl⟩
    exact HasModEpsPP.congr_iso hT_iso (fun _ ↦ SelectedProd.Iso.refl _) hsep
  -- One round from `L` to its successor `L'` for any `x ≥ 1`
  have one_round : ∀ (L : ℕ) (hL : 1 ≤ L),
      let L' := Classical.choose (hstep L hL)
      ∀ {x : ℕ}, 1 ≤ x →
        HasModEpsPP ℚ
          (fun _ : Fin (w ^ 3) ↦
            (generalRoundShape d (P L L)).withDims
              (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
          (fun _ : Fin (64 * w ^ 3) ↦
            (generalRoundShape d (P L' L')).withDims (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) := by
    intro L hL L' x hx
    rcases Classical.choose_spec (hstep L hL) with ⟨hL', _, h1, h2⟩
    exact general_round_packing_modEps (n₁ := 2 * w - 1) (n₂ := 2 * w - 1)
      (P_LL := P L L) (P_LL' := P L L') (P_L'L := P L' L) (P_L'L' := P L' L')
      hd hu1 hw1 huw hx (by omega) (by omega)
      (hsym L L' hL hL') (mk_pp hL hL hL' h1) (mk_pp hL' hL hL' h2)
  -- Recursive sequence `Lseq 0 = 1`, `Lseq (j + 1) = (Lseq j)'`
  let Lseq : ∀ _ : ℕ, {L : ℕ // 1 ≤ L} :=
    Nat.rec ⟨1, le_rfl⟩ fun _ cur ↦
      ⟨Classical.choose (hstep cur.1 cur.2), (Classical.choose_spec (hstep cur.1 cur.2)).1⟩
  have hLseq0 : (Lseq 0).1 = 1 := rfl
  have hLseq_bound : ∀ k : ℕ,
      ((Lseq k).1 : ℝ) + C / (ρ - 1) ≤ (1 + C / (ρ - 1)) * ρ ^ k := by
    have hρ1 : 0 < ρ - 1 := by linarith
    intro k
    induction k with
    | zero => simp [hLseq0]
    | succ j ih =>
      have hst : ((Lseq (j + 1)).1 : ℝ) ≤ ρ * ((Lseq j).1 : ℝ) + C :=
        (Classical.choose_spec (hstep (Lseq j).1 (Lseq j).2)).2.1
      have hmul : ρ * (((Lseq j).1 : ℝ) + C / (ρ - 1)) ≤ ρ * ((1 + C / (ρ - 1)) * ρ ^ j) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hid : ρ * (C / (ρ - 1)) = C + C / (ρ - 1) := by field_simp; ring
      calc ((Lseq (j + 1)).1 : ℝ) + C / (ρ - 1)
          ≤ ρ * ((Lseq j).1 : ℝ) + (C + C / (ρ - 1)) := by linarith
        _ = ρ * (((Lseq j).1 : ℝ) + C / (ρ - 1)) := by rw [← hid]; ring
        _ ≤ ρ * ((1 + C / (ρ - 1)) * ρ ^ j) := hmul
        _ = (1 + C / (ρ - 1)) * ρ ^ (j + 1) := by rw [pow_succ]; ring
  -- Iterate `k` rounds: `w^3` copies of `Q(P 1 1)[w^2 Λ^k, ...]` from `64^k w^3` copies of
  -- `Q(P (L_k) (L_k))[w^2, w^2, w^2]`
  have iter_rounds : ∀ k : ℕ,
      HasModEpsPP ℚ
        (fun _ : Fin (w ^ 3) ↦
          (generalRoundShape d (P 1 1)).withDims
            (w ^ 2 * Λ ^ k) (w ^ 2 * Λ ^ k) (w ^ 2 * Λ ^ k))
        (fun _ : Fin (64 ^ k * w ^ 3) ↦
          (generalRoundShape d (P (Lseq k).1 (Lseq k).1)).withDims (w ^ 2) (w ^ 2) (w ^ 2)) := by
    suffices hgen : ∀ (m x : ℕ), 1 ≤ x →
        HasModEpsPP ℚ
          (fun _ : Fin (w ^ 3) ↦
            (generalRoundShape d (P 1 1)).withDims
              (w ^ 2 * Λ ^ m * x) (w ^ 2 * Λ ^ m * x) (w ^ 2 * Λ ^ m * x))
          (fun _ : Fin (64 ^ m * w ^ 3) ↦
            (generalRoundShape d (P (Lseq m).1 (Lseq m).1)).withDims
              (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) from
      fun k ↦ by simpa only [mul_one] using hgen k 1 le_rfl
    intro m
    induction m with
    | zero =>
      intro x _
      have hd0 : w ^ 2 * Λ ^ 0 * x = w ^ 2 * x := by simp
      rw [hLseq0, hd0]
      exact hasModEpsPP_reindex_counts rfl (one_mul _).symm
        (hasExactPP_refl (K := ℚ)
          (fun _ : Fin (w ^ 3) ↦
            (generalRoundShape d (P 1 1)).withDims
              (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x))).toHasModEpsPP
    | succ t iht =>
      intro x hx
      have hhead : HasModEpsPP ℚ
          (fun _ : Fin (w ^ 3) ↦
            (generalRoundShape d (P 1 1)).withDims
              (w ^ 2 * Λ ^ (t + 1) * x) (w ^ 2 * Λ ^ (t + 1) * x) (w ^ 2 * Λ ^ (t + 1) * x))
          (fun _ : Fin (64 ^ t * w ^ 3) ↦
            (generalRoundShape d (P (Lseq t).1 (Lseq t).1)).withDims
              (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x)) := by
        have hi := iht (Λ * x) (Nat.mul_le_mul hΛ1 hx)
        have hd1 : w ^ 2 * Λ ^ t * (Λ * x) = w ^ 2 * Λ ^ (t + 1) * x := by rw [pow_succ]; ring
        have hd2 : w ^ 2 * (Λ * x) = w ^ 2 * Λ * x := by ring
        rwa [hd1, hd2] at hi
      have htail : HasModEpsPP ℚ
          (fun _ : Fin (64 ^ t * w ^ 3) ↦
            (generalRoundShape d (P (Lseq t).1 (Lseq t).1)).withDims
              (w ^ 2 * Λ * x) (w ^ 2 * Λ * x) (w ^ 2 * Λ * x))
          (fun _ : Fin (64 ^ (t + 1) * w ^ 3) ↦
            (generalRoundShape d (P (Lseq (t + 1)).1 (Lseq (t + 1)).1)).withDims
              (w ^ 2 * x) (w ^ 2 * x) (w ^ 2 * x)) :=
        hasModEpsPP_reindex_counts rfl (by rw [pow_succ]; ring)
          ((one_round (Lseq t).1 (Lseq t).2 hx).repeat (64 ^ t))
      exact hhead.comp htail
  -- Turn each `k ≥ 1` into a `HasMatMulBilinearAlgoModEps (w^2 * Λ^k) r_k`
  have eval_round : ∀ k : ℕ,
      let vk := w ^ 2 * Λ ^ k
      let ek := 64 ^ k * w ^ 9 * (P (Lseq k).1 (Lseq k).1).effort ^ (6 * d)
      HasMatMulBilinearAlgoModEps vk (max ek 1) := by
    intro k vk ek
    rw [hasMatMulBilinearAlgoModEps_iff]
    have h0 : HasExactPP ℚ (fun _ : Fin 1 ↦ matMulProd vk vk vk)
        (fun _ : Fin 1 ↦ (generalRoundShape d (P 1 1)).withDims vk vk vk) := by
      rw [hunit, generalRoundShape_unitShape]
      exact hasExactPP_matMulProd_unitShape _ vk vk vk
    have hw3_pos : 0 < w ^ 3 := by positivity
    have h1 : HasModEpsPP ℚ
        (fun _ : Fin 1 ↦ (generalRoundShape d (P 1 1)).withDims vk vk vk)
        (fun _ : Fin (64 ^ k * w ^ 3) ↦
          (generalRoundShape d (P (Lseq k).1 (Lseq k).1)).withDims (w ^ 2) (w ^ 2) (w ^ 2)) :=
      (iter_rounds k).deleteTargets (fun _ : Fin 1 ↦ ⟨0, hw3_pos⟩)
        (fun i j _ ↦ Subsingleton.elim i j)
    let srcP := (generalRoundShape d (P (Lseq k).1 (Lseq k).1)).withDims (w ^ 2) (w ^ 2) (w ^ 2)
    have hsrc1 : HasExactPP ℚ (fun _ : Fin 1 ↦ srcP) (fun _ : Fin srcP.effort ↦ scalarMulProd) :=
      (hasRationalBilinearAlgo_iff_hasExactPP srcP srcP.effort).mp
        (hasRationalBilinearAlgo_effort srcP)
    have heff_eq : (64 ^ k * w ^ 3) * srcP.effort = ek := by
      dsimp only [srcP, ek]
      rw [SelectedProd.effort_eq]
      change 64 ^ k * w ^ 3 * (w ^ 2 * w ^ 2 * w ^ 2 *
        (generalRoundShape d (P (Lseq k).1 (Lseq k).1)).effort) = _
      rw [effort_generalRoundShape]
      ring
    have h2 : HasExactPP ℚ (fun _ : Fin (64 ^ k * w ^ 3) ↦ srcP)
        (fun _ : Fin (max ek 1) ↦ scalarMulProd) :=
      HasExactPP.addUnusedSources (Fin.castLE (le_max_left ek 1))
        (Fin.castLE_injective (le_max_left ek 1))
        (hasExactPP_reindex_counts (by ring) heff_eq (hsrc1.repeat (64 ^ k * w ^ 3)))
    exact h0.toHasModEpsPP.comp (h1.comp h2.toHasModEpsPP)
  -- Pick `k ≥ 1` large enough that `max ek 1 < vk ^ τ`, then apply Bini's Lemma 2.4!
  let A : ℝ := 1 + C / (ρ - 1)
  have hA_pos : 0 < A := by
    have : 0 ≤ C / (ρ - 1) := div_nonneg hC (by linarith)
    dsimp only [A]; linarith
  let M : ℝ := max ((w : ℝ) ^ 9 * (C_eff * A ^ κ) ^ (6 * d)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let base : ℝ := 64 * (ρ ^ κ) ^ (6 * d)
  have hρ_pos : 0 < ρ := by linarith
  have hbase_pos : 0 < base := by
    have : 0 < ρ ^ κ := Real.rpow_pos_of_pos hρ_pos κ
    dsimp only [base]; positivity
  have hbase_ge1 : 1 ≤ base := by
    have h1 : 1 ≤ ρ ^ κ := Real.one_le_rpow hρ.le hκ.le
    have h2 : 1 ≤ (ρ ^ κ) ^ (6 * d) := one_le_pow₀ h1
    dsimp only [base]; nlinarith
  let q : ℝ := (Λ : ℝ) ^ τ / base
  have hq_gt1 : 1 < q := (one_lt_div hbase_pos).mpr hgrowth
  have hw2_pos : (0 : ℝ) < ((w ^ 2 : ℕ) : ℝ) ^ τ := by
    refine Real.rpow_pos_of_pos ?_ τ
    exact_mod_cast (show 0 < w ^ 2 by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((M / ((w ^ 2 : ℕ) : ℝ) ^ τ) / (q - 1))
  let k := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hqk : M / ((w ^ 2 : ℕ) : ℝ) ^ τ < q ^ k := by
    have hkq : M / ((w ^ 2 : ℕ) : ℝ) ^ τ < (k : ℝ) * (q - 1) := by
      have hklt : (M / ((w ^ 2 : ℕ) : ℝ) ^ τ) / (q - 1) < (k : ℝ) :=
        lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_left k₀ 1)
      have := (div_lt_iff₀ (by linarith : 0 < q - 1)).mp hklt
      linarith
    have hbern : 1 + (k : ℝ) * (q - 1) ≤ q ^ k :=
      one_add_mul_sub_le_pow (by linarith : -1 ≤ q) k
    linarith
  set vk := w ^ 2 * Λ ^ k
  set ek := 64 ^ k * w ^ 9 * (P (Lseq k).1 (Lseq k).1).effort ^ (6 * d)
  have hvk2 : 2 ≤ vk := by
    have hΛk : 4 ≤ Λ ^ k := hΛ4.trans (Nat.le_self_pow (by omega) Λ)
    have hw2 : 1 ≤ w ^ 2 := Nat.one_le_pow 2 w hw1
    dsimp only [vk]; nlinarith
  have hek_le : ((max ek 1 : ℕ) : ℝ) ≤ M * base ^ k := by
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le ?_ ?_
    · have hLk : ((Lseq k).1 : ℝ) ≤ A * ρ ^ k := by
        have := hLseq_bound k
        have hnn : 0 ≤ C / (ρ - 1) := div_nonneg hC (by linarith)
        dsimp only [A] at this ⊢; linarith
      have hLk_pos : (0 : ℝ) ≤ ((Lseq k).1 : ℝ) := Nat.cast_nonneg _
      have hrpow_le : ((Lseq k).1 : ℝ) ^ κ ≤ A ^ κ * (ρ ^ κ) ^ k := by
        calc ((Lseq k).1 : ℝ) ^ κ ≤ (A * ρ ^ k) ^ κ :=
              Real.rpow_le_rpow hLk_pos hLk hκ.le
          _ = A ^ κ * (ρ ^ k) ^ κ := Real.mul_rpow hA_pos.le (by positivity)
          _ = A ^ κ * (ρ ^ κ) ^ k := by
              rw [← Real.rpow_natCast ρ k, ← Real.rpow_mul hρ_pos.le, mul_comm (k : ℝ) κ,
                Real.rpow_mul hρ_pos.le, Real.rpow_natCast]
      have heff_k : ((P (Lseq k).1 (Lseq k).1).effort : ℝ) ≤ C_eff * A ^ κ * (ρ ^ κ) ^ k := by
        calc ((P (Lseq k).1 (Lseq k).1).effort : ℝ) ≤ C_eff * ((Lseq k).1 : ℝ) ^ κ :=
              heff _ (Lseq k).2
          _ ≤ C_eff * (A ^ κ * (ρ ^ κ) ^ k) := mul_le_mul_of_nonneg_left hrpow_le hCeff.le
          _ = C_eff * A ^ κ * (ρ ^ κ) ^ k := by ring
      have hpow_le : ((P (Lseq k).1 (Lseq k).1).effort : ℝ) ^ (6 * d) ≤
          (C_eff * A ^ κ) ^ (6 * d) * ((ρ ^ κ) ^ (6 * d)) ^ k := by
        calc ((P (Lseq k).1 (Lseq k).1).effort : ℝ) ^ (6 * d)
            ≤ (C_eff * A ^ κ * (ρ ^ κ) ^ k) ^ (6 * d) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) heff_k _
          _ = (C_eff * A ^ κ) ^ (6 * d) * ((ρ ^ κ) ^ (6 * d)) ^ k := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k (6 * d)]
      have hek_cast : (ek : ℝ) =
          64 ^ k * (w : ℝ) ^ 9 * ((P (Lseq k).1 (Lseq k).1).effort : ℝ) ^ (6 * d) := by
        dsimp only [ek]; push_cast; rfl
      have hM1 : (w : ℝ) ^ 9 * (C_eff * A ^ κ) ^ (6 * d) ≤ M := le_max_left _ _
      calc (ek : ℝ)
          ≤ 64 ^ k * (w : ℝ) ^ 9 * ((C_eff * A ^ κ) ^ (6 * d) * ((ρ ^ κ) ^ (6 * d)) ^ k) := by
            rw [hek_cast]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ((w : ℝ) ^ 9 * (C_eff * A ^ κ) ^ (6 * d)) * base ^ k := by
            dsimp only [base]; rw [mul_pow]; ring
        _ ≤ M * base ^ k := mul_le_mul_of_nonneg_right hM1 (pow_nonneg hbase_pos.le k)
    · have h1M : (1 : ℝ) ≤ M := le_max_right _ _
      have h1b : (1 : ℝ) ≤ base ^ k := one_le_pow₀ hbase_ge1
      nlinarith
  have hvk_rpow : (vk : ℝ) ^ τ = ((w ^ 2 : ℕ) : ℝ) ^ τ * ((Λ : ℝ) ^ τ) ^ k := by
    have hcast : (vk : ℝ) = ((w ^ 2 : ℕ) : ℝ) * ((Λ : ℝ) ^ k) := by
      dsimp only [vk]; push_cast; rfl
    have hΛ_nn : (0 : ℝ) ≤ (Λ : ℝ) := Nat.cast_nonneg Λ
    rw [hcast, Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hΛ_nn k),
      ← Real.rpow_natCast (Λ : ℝ) k, ← Real.rpow_mul hΛ_nn, mul_comm (k : ℝ) τ,
      Real.rpow_mul hΛ_nn, Real.rpow_natCast]
  have hlt_vk : ((max ek 1 : ℕ) : ℝ) < (vk : ℝ) ^ τ := by
    have h1 := mul_lt_mul_of_pos_left hqk hw2_pos
    rw [mul_div_cancel₀ _ hw2_pos.ne'] at h1
    have h2 := mul_lt_mul_of_pos_right h1 (pow_pos hbase_pos k)
    rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_pos hbase_pos k).ne', ← hvk_rpow] at h2
    exact lt_of_le_of_lt hek_le h2
  exact bini_approx_to_exact hvk2 (le_max_right ek 1) hlt_vk (eval_round k)

/-- **Theorem 4.3: A finite identity from scalar polynomial packings**
(`MM-rewritten-updated.tex:1407`, `thm:packing-identity`):
fix integers `m > n ≥ 2`. Suppose that for every triple of integers `a, b, δ ≥ 1` with
`a + 2 b - 1 ≤ n δ`, there exists a rational SL-PP modulo `ε` of `m` scalar targets, each
`Full_{a,b}[1,1,1]` or `Mid_{a,b}[1,1,1]`, using `n` scalar sources `Full_{a,b+δ}[1,1,1]`. Then for
every `τ > 3 log (1 + 3 / (n - 1)) / (2 log (m / n))`, there exist integers `v ≥ 2` and `r ≥ 1` with
`r < v^τ` and an exact rational bilinear algorithm for `v × v` matrix multiplication using `r`
scalar multiplications. -/
theorem packing_identity {m n : ℕ} (hn : 2 ≤ n) (hmn : n < m)
    (hpack : ∀ {a b δ : ℕ}, 1 ≤ a → 1 ≤ b → 1 ≤ δ → a + 2 * b - 1 ≤ n * δ →
      ∃ (T : Fin m → SelectedProd) (hT : SameLeftWitness 1 (uniIntervalSupp 0 a) 1 1 T),
        (∀ i, T i = (fullShape a b).withDims 1 1 1 ∨ T i = (midShape a b).withDims 1 1 1) ∧
        HasModEpsSLPP ℚ hT
          (SameLeftWitness.ofShapes (fun _ : Fin n ↦ fullShape_leftSupp a (b + δ)) 1 1 1))
    {τ : ℝ}
    (hτ : 3 * Real.log (1 + 3 / ((n : ℝ) - 1)) / (2 * Real.log ((m : ℝ) / (n : ℝ))) < τ) :
    ∃ v r : ℕ, 2 ≤ v ∧ 1 ≤ r ∧ (r : ℝ) < (v : ℝ) ^ τ ∧ HasMatMulBilinearAlgo v r := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let ρ : ℝ := 1 + 3 / ((n : ℝ) - 1)
  have hρ : 1 < ρ := by dsimp only [ρ]; linarith [show (0 : ℝ) < 3 / ((n : ℝ) - 1) by positivity]
  refine general_dual_shapes_identity (v := 1) (ρ := ρ) (C := 1) (κ := 1) (C_eff := 2)
    (by omega) hmn hρ zero_le_one zero_lt_one (by norm_num)
    fullShape (fun a ↦ uniIntervalSupp 0 a)
    (fun a b _ _ ↦ fullShape_leftSupp a b)
    (fun a b _ _ ↦ by rw [fullShape_swap12]; exact Shape.Iso.refl _)
    fullShape_one_one
    (fun L hL ↦ by
      rw [Real.rpow_one, Shape.effort_fullShape hL hL]
      have : L + L - 1 ≤ 2 * L := by omega
      exact_mod_cast this)
    (fun L hL ↦ ?_)
    (by simpa only [mul_one] using hτ)
  let δ : ℕ := ⌈((3 * L - 1 : ℕ) : ℝ) / ((n : ℝ) - 1)⌉₊
  have h3L_pos : 0 < 3 * L - 1 := by omega
  have hδ1 : 1 ≤ δ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hn1_δ : 3 * L - 1 ≤ (n - 1) * δ := by
    have hceil : ((3 * L - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) ≤ (δ : ℝ) := Nat.le_ceil _
    have hmul : ((3 * L - 1 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) * (δ : ℝ) := by
      have := (div_le_iff₀ hn1_pos).mp hceil
      linarith
    have hcast : ((n : ℝ) - 1) * (δ : ℝ) = (((n - 1) * δ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast] at hmul
    exact_mod_cast hmul
  have hδ_ub : (δ : ℝ) ≤ 3 * (L : ℝ) / ((n : ℝ) - 1) + 1 := by
    have h1 : (δ : ℝ) < ((3 * L - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : ((3 * L - 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
      have : 3 * L - 1 ≤ 3 * L := Nat.sub_le _ _
      exact_mod_cast this
    have h3 : ((3 * L - 1 : ℕ) : ℝ) / ((n : ℝ) - 1) ≤ 3 * (L : ℝ) / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right h2 hn1_pos.le
    linarith
  have hL'_ub : ((L + δ : ℕ) : ℝ) ≤ ρ * (L : ℝ) + 1 := by
    rw [Nat.cast_add]
    have : ρ * (L : ℝ) = (L : ℝ) + 3 * (L : ℝ) / ((n : ℝ) - 1) := by dsimp only [ρ]; ring
    linarith
  have hreq1 : L + 2 * L - 1 ≤ n * δ := by
    calc L + 2 * L - 1 = 3 * L - 1 := by omega
      _ ≤ (n - 1) * δ := hn1_δ
      _ ≤ n * δ := Nat.mul_le_mul_right δ (Nat.sub_le n 1)
  have hreq2 : (L + δ) + 2 * L - 1 ≤ n * δ := by
    have heq : n * δ = (n - 1) * δ + δ := by
      have h1 : n - 1 + 1 = n := by omega
      calc n * δ = (n - 1 + 1) * δ := by rw [h1]
        _ = (n - 1) * δ + δ := by ring
    omega
  refine ⟨L + δ, by omega, hL'_ub, ?_, ?_⟩
  · rcases hpack hL hL hδ1 hreq1 with ⟨T₁, hT₁, hFM₁, hp₁⟩
    exact ⟨T₁, hT₁, fun i ↦ by simpa only [midShape_eq_dual] using hFM₁ i, hp₁⟩
  · rcases hpack (by omega : 1 ≤ L + δ) hL hδ1 hreq2 with ⟨T₂, hT₂, hFM₂, hp₂⟩
    exact ⟨T₂, hT₂, fun i ↦ by simpa only [midShape_eq_dual] using hFM₂ i, hp₂⟩

/-- **Corollary 4.4: A fixed matrix multiplication identity** (`MM-rewritten-updated.tex:1506`,
`thm:identity`): for every `τ > 9 / 4`, there exist integers `v ≥ 2` and `r ≥ 1` with `r < v^τ`
and an exact rational bilinear algorithm for `v × v` matrix multiplication using `r` scalar
multiplications, obtained from the computable witness `fixedMatMulIdentity`. -/
theorem fixed_matmul_identity {τ : ℝ} (hτ : (9 : ℝ) / 4 < τ) :
    ∃ v r : ℕ, 2 ≤ v ∧ 1 ≤ r ∧ (r : ℝ) < (v : ℝ) ^ τ ∧ HasMatMulBilinearAlgo v r := by
  obtain ⟨τ₀, hτ₀_gt, hτ₀_lt⟩ := exists_rat_btwn hτ
  have hτ₀ : (9 : ℚ) / 4 < τ₀ := by
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact hτ₀_gt
  let w := fixedMatMulIdentity τ₀ hτ₀
  have hv1 : (1 : ℝ) ≤ (w.v : ℝ) := by exact_mod_cast le_trans (by omega : 1 ≤ 2) w.hv
  have hrv' : (w.r : ℝ) < (w.v : ℝ) ^ τ :=
    w.hrv.trans_le (Real.rpow_le_rpow_of_exponent_le hv1 hτ₀_lt.le)
  exact ⟨w.v, w.r, w.hv, w.hr, hrv', w.scheme.toHasMatMulBilinearAlgo⟩

/-- Compatibility alias for `fixed_matmul_identity` (derived inline without delegating to
upstream `Cslib.Tensor.exists_rank_mm_lt_rpow`). -/
theorem fixed_matmul_identity_cslib {τ : ℝ} (hτ : (9 : ℝ) / 4 < τ) :
    ∃ v r : ℕ, 2 ≤ v ∧ 1 ≤ r ∧ (r : ℝ) < (v : ℝ) ^ τ ∧ HasMatMulBilinearAlgo v r :=
  fixed_matmul_identity hτ

attribute [nolint defsWithUnderscore] generalRoundShape roundShape

end Papers.arxiv_2610_28627
