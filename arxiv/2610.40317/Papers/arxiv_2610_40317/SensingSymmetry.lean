module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Ghaemi-Dizicheh, Shahram Dehdashti,
   Janis Nötzel, "Transport in spinful non-Hermitian gauge lattices", arXiv:2610.40317 (v2),
   https://arxiv.org/abs/2610.40317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_40317.SpinfulAlgebra
public import Papers.arxiv_2610_40317.SpinfulModel
public import Papers.arxiv_2610_40317.TransferFramework
public import Papers.arxiv_2610_40317.AbelianSpectra
public import Papers.arxiv_2610_40317.AbelianTransport
public import Papers.arxiv_2610_40317.SpinorsAndResiduals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Implications for Sensing: Mirror Symmetry, Contrast, and Polarimetry

Formalizes Section V (*Implications for sensing*) of `arXiv:2610.40317v2` (`V3.tex`, L3017–3241):
chain Green's blocks (`effectiveChainMatrix`), mirror-transpose symmetry
(`eq:sensing_mirror_transpose`), directional contrast (`eq:sensing_directional_contrast`),
polarimetry near invisibility (`eq:polarimetric_response`), threshold response
(`eq:sensing_threshold_response`), and joint non-vacuity witnesses.
-/

public section
namespace Papers.arxiv_2610_40317
open Matrix Complex
open scoped ComplexConjugate

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev M4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
private abbrev MC (N : ℕ) := Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ
private abbrev C2 := Fin 2 → ℂ
private abbrev C3 := Fin 3 → ℂ

/-! ### Section V.a: Effective chain Green's matrix and scattering equivalence -/
section EffectiveChain
/-- Site block `(i, j)` of a `2N × 2N` chain operator on `Fin N × Fin 2`. -/
def chainBlock {N : ℕ} (M : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) (i j : Fin N) : Matrix (Fin 2)
    (Fin 2) ℂ := Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩
/-- Definitional unfolding lemma for `chainBlock`. -/
theorem chainBlock_def {N : ℕ} (M : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) (i j : Fin N) :
    chainBlock M i j = Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩ := by unfold chainBlock; rfl
/-- Entry formula for `chainBlock`. -/
@[simp] theorem chainBlock_apply {N : ℕ} (M : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)
    (i j : Fin N) (a b : Fin 2) : chainBlock M i j a b = M ⟨i, a⟩ ⟨j, b⟩ := by
  unfold chainBlock; rfl
/-- Flattened site-spinor vector `Fin N × Fin 2 → ℂ` associated to `v : Fin N → Fin 2 → ℂ`. -/
def chainVec {N : ℕ} (v : Fin N → Fin 2 → ℂ) : Fin N × Fin 2 → ℂ := fun p ↦ v p.1 p.2
/-- Definitional unfolding lemma for `chainVec`. -/
theorem chainVec_def {N : ℕ} (v : Fin N → Fin 2 → ℂ) : chainVec v = fun p ↦ v p.1 p.2 := by
  unfold chainVec; rfl
/-- Entry formula for `chainVec`. -/
@[simp] theorem chainVec_apply {N : ℕ} (v : Fin N → Fin 2 → ℂ) (i : Fin N) (a : Fin 2) : chainVec v
    ⟨i, a⟩ = v i a := by unfold chainVec; rfl
private theorem chainVec_inj {N : ℕ} : Function.Injective (@chainVec N) :=
  fun _ _ h ↦ funext fun i ↦ funext fun a ↦ congrFun h ⟨i, a⟩
/-- Effective `2N × 2N` block-tridiagonal chain matrix `E I - H_eff` with boundary `-i w I₂`. -/
noncomputable def effectiveChainMatrix (N : ℕ) (E : ℂ) (L R V : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ := Matrix.of fun p q ↦ if p.1 = q.1 then (E • (1 :
    Matrix (Fin 2) (Fin 2) ℂ) - V - if p.1.val = 0 ∨ p.1.val + 1 = N then (I * w) • 1 else 0) p.2
    q.2 else if p.1.val + 1 = q.1.val then (-L) p.2 q.2 else if q.1.val + 1 = p.1.val then (-R) p.2
    q.2 else 0
/-- Definitional unfolding lemma for `effectiveChainMatrix`. -/
theorem effectiveChainMatrix_def (N : ℕ) (E : ℂ) (L R V : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) :
    effectiveChainMatrix N E L R V w = Matrix.of fun p q ↦ if p.1 = q.1 then (E • (1 : Matrix
    (Fin 2) (Fin 2) ℂ) - V - if p.1.val = 0 ∨ p.1.val + 1 = N then (I * w) • 1 else 0) p.2 q.2 else
    if p.1.val + 1 = q.1.val then (-L) p.2 q.2 else if q.1.val + 1 = p.1.val then (-R) p.2 q.2 else
    0 := by unfold effectiveChainMatrix; rfl
private theorem chainVec_mulVec {N : ℕ} (M : MC N) (v : Fin N → C2) : M *ᵥ chainVec v = chainVec fun
    i ↦ ∑ j : Fin N, chainBlock M i j *ᵥ v j := by
  ext ⟨i, a⟩; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
private theorem chainBlock_effectiveChainMatrix {N : ℕ} (E : ℂ) (L R V : M2) (w : ℂ) (i j : Fin N) :
    chainBlock (effectiveChainMatrix N E L R V w) i j = (if j = i then E • (1 : M2) - V - if i.val =
    0 ∨ i.val + 1 = N then (I * w) • 1 else 0 else 0) + (if i.val + 1 = j.val then -L else 0) + (if
    j.val + 1 = i.val then -R else 0) := by
  ext a b; simp only [chainBlock_apply, effectiveChainMatrix_def, Matrix.of_apply, Matrix.add_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hup : i.val + 1 = j.val
    · simp [hij, Ne.symm hij, hup, show ¬(j.val + 1 = i.val) by omega]
    · by_cases hdn : j.val + 1 = i.val <;> simp [hij, Ne.symm hij, hup, hdn]
private theorem effectiveChainMatrix_mulVec_site {N : ℕ} (E : ℂ) (L R V : M2) (w : ℂ)
    (ψ : Fin N → C2) (i : Fin N) : (∑ j : Fin N, chainBlock (effectiveChainMatrix N E L R V w) i j
    *ᵥ ψ j) = (E • 1 - V - if i.val = 0 ∨ i.val + 1 = N then (I * w) • 1 else 0) *ᵥ ψ i + (if h :
    i.val + 1 < N then (-L) *ᵥ ψ ⟨i.val + 1, h⟩ else 0) + (if h : 0 < i.val then (-R) *ᵥ ψ
    ⟨i.val - 1, by omega⟩ else 0) := by
  have hite (P : Prop) [Decidable P] (X : M2) (v : C2) :
      (if P then X else 0) *ᵥ v = if P then X *ᵥ v else 0 := by split_ifs <;> simp
  simp_rw [chainBlock_effectiveChainMatrix, Matrix.add_mulVec, hite, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp) ?_) ?_ <;> split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i.val + 1, h⟩ fun j hj ↦
      ite_eq_right fun e ↦ hj (Fin.ext e.symm)]; simp
  · exact Fintype.sum_eq_zero _ fun j ↦ ite_eq_right fun e ↦ by omega
  · rw [Fintype.sum_eq_single ⟨i.val - 1, by omega⟩ fun j hj ↦
      ite_eq_right fun e ↦ hj (Fin.ext (by dsimp; omega))]
    simp [Nat.sub_add_cancel h]
  · exact Fintype.sum_eq_zero _ fun j ↦ ite_eq_right fun e ↦ by omega
private theorem effectiveChainMatrix_mulVec_iff {N : ℕ} (hN : 2 ≤ N) (E : ℂ) (L R V : M2) (w : ℂ)
    (ψ rhs : Fin N → C2) : effectiveChainMatrix N E L R V w *ᵥ chainVec ψ = chainVec rhs ↔ ((E • 1 -
    V - (I * w) • 1) *ᵥ ψ ⟨0, by omega⟩ - L *ᵥ ψ ⟨1, by omega⟩ = rhs ⟨0, by omega⟩) ∧ (∀ k : ℕ,
    (hk : k < N - 2) → -R *ᵥ ψ ⟨k, by omega⟩ + (E • 1 - V) *ᵥ ψ ⟨k + 1, by omega⟩ - L *ᵥ ψ
    ⟨k + 2, by omega⟩ = rhs ⟨k + 1, by omega⟩) ∧ (-R *ᵥ ψ ⟨N - 2, by omega⟩ + (E • 1 - V - (I * w) •
    1) *ᵥ ψ ⟨N - 1, by omega⟩ = rhs ⟨N - 1, by omega⟩) := by
  let S (i : Fin N) := ∑ j : Fin N, chainBlock (effectiveChainMatrix N E L R V w) i j *ᵥ ψ j
  have hs := effectiveChainMatrix_mulVec_site E L R V w ψ; have r0 : S ⟨0, by omega⟩ =
      (E • 1 - V - (I * w) • 1) *ᵥ ψ ⟨0, by omega⟩ - L *ᵥ ψ ⟨1, by omega⟩ := by
    dsimp [S]; rw [hs]; simp [show (0 : ℕ) + 1 < N by omega, sub_eq_add_neg, Matrix.neg_mulVec]
  have rk (k : ℕ) (hk : k < N - 2) : S ⟨k + 1, by omega⟩ =
      -R *ᵥ ψ ⟨k, by omega⟩ + (E • 1 - V) *ᵥ ψ ⟨k + 1, by omega⟩ - L *ᵥ ψ ⟨k + 2, by omega⟩ := by
    dsimp [S]; rw [hs]; simp only [show ¬((k + 1 : ℕ) = 0 ∨ k + 1 + 1 = N) by omega, ↓reduceIte,
      sub_zero, show k + 1 + 1 < N by omega, show (0 : ℕ) < k + 1 by omega, ↓reduceDIte,
      Matrix.neg_mulVec, show (⟨k + 1 + 1, by omega⟩ : Fin N) = ⟨k + 2, by omega⟩ from rfl,
      show (⟨k + 1 - 1, by omega⟩ : Fin N) = ⟨k, by omega⟩ from rfl]; abel
  have rN : S ⟨N - 1, by omega⟩ =
      -R *ᵥ ψ ⟨N - 2, by omega⟩ + (E • 1 - V - (I * w) • 1) *ᵥ ψ ⟨N - 1, by omega⟩ := by
    dsimp [S]; rw [hs]; simp only [show (N - 1 : ℕ) = 0 ∨ N - 1 + 1 = N from Or.inr (by omega),
      ↓reduceIte, show ¬(N - 1 + 1 < N) by omega, show (0 : ℕ) < N - 1 by omega, ↓reduceDIte,
      add_zero, Matrix.neg_mulVec,
      show (⟨N - 1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ from rfl]; abel
  rw [chainVec_mulVec, chainVec_inj.eq_iff, funext_iff]; change (∀ i, S i = rhs i) ↔ _
  refine ⟨fun h ↦ ⟨r0 ▸ h _, fun k hk ↦ rk k hk ▸ h _, rN ▸ h _⟩, fun ⟨h0, hb, hn⟩ i ↦ ?_⟩
  rcases i with ⟨_ | i, hi⟩
  · exact r0 ▸ h0
  · by_cases hin : i + 2 = N
    · rw [show (⟨i + 1, hi⟩ : Fin N) = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega), rN]
      exact hn
    · exact rk i (by omega) ▸ hb i (by omega)
private theorem modalBasisQ_mulVec_elim (a b : C2) : modalBasisQ (Fin 2) *ᵥ Sum.elim a b = Sum.elim
    (I • a + b) (a + I • b) := by rw [modalBasisQ_def, fromBlocks_mulVec]; simp [Matrix.smul_mulVec]
private theorem modal_rel_iff_transport_rel (M : M4) (χL ηL ηR χR : C2) : Sum.elim ηR χR =
    modalTransfer M *ᵥ Sum.elim χL ηL ↔ Sum.elim (I • ηR + χR) (ηR + I • χR) = M *ᵥ Sum.elim
    (I • χL + ηL) (χL + I • ηL) := by
  rw [← modalBasisQ_mulVec_elim ηR χR, ← modalBasisQ_mulVec_elim χL ηL, modalTransfer_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [congrArg (modalBasisQ (Fin 2) *ᵥ ·) h]; simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      modalBasisQ_mul_modalBasisQInv, one_mul]
  · rw [← Matrix.one_mulVec (Sum.elim ηR χR), ← modalBasisQInv_mul_modalBasisQ (ρAct := Fin 2),
      ← Matrix.mulVec_mulVec, h]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
private theorem wave_id (w : ℂ) (χ η : C2) : w • (χ + I • η) - (I * w) • (I • χ + η) = (2 * w) •
    χ := by ext i; simp [smul_eq_mul]; linear_combination -(w * χ i) * I_sq
private theorem bdyL_wave (E : ℂ) (L V : M2) (w : ℂ) (χ η ψ₂ : C2) : (E • 1 - V - (I * w) • 1) *ᵥ
    (I • χ + η) - L *ᵥ ψ₂ = (2 * w) • χ ↔ E • (I • χ + η) = V *ᵥ (I • χ + η) + L *ᵥ ψ₂ + w •
    (χ + I • η) := by
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← wave_id w χ η]
  exact ⟨fun h ↦ eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel), fun h ↦ by rw [h]; abel⟩
private theorem bulk_eq_iff (E : ℂ) (L R V : M2) (u₀ u₁ u₂ : C2) : -R *ᵥ u₀ + (E • 1 - V) *ᵥ u₁ - L
    *ᵥ u₂ = 0 ↔ E • u₁ = V *ᵥ u₁ + L *ᵥ u₂ + R *ᵥ u₀ := by
  simp only [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact ⟨fun h ↦ eq_of_sub_eq_zero (by rw [← h]; abel), fun h ↦ by rw [h]; abel⟩
private theorem bdyR_wave (E : ℂ) (R V : M2) (w : ℂ) (ψp η χ : C2) : -R *ᵥ ψp + (E • 1 - V - (I * w)
    • 1) *ᵥ (η + I • χ) = (2 * w) • χ ↔ E • (η + I • χ) = V *ᵥ (η + I • χ) + w • (I • η + χ) + R *ᵥ
    ψp := by
  simp only [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [add_comm (I • η) χ, add_comm η (I • χ), ← wave_id w χ η]
  exact ⟨fun h ↦ eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel), fun h ↦ by rw [h]; abel⟩
private theorem fromBlocks_bot_mulVec (A B : M2) (v : Fin 2 ⊕ Fin 2 → ℂ) (a : Fin 2) : (fromBlocks A
    B 1 0 *ᵥ v) (Sum.inr a) = v (Sum.inl a) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
/-- Equivalence between `(η_R, χ_R)ᵀ = ℳ (χ_L, η_L)ᵀ` and `K_eff ψ = (2w χ_L, 0, …, 2w χ_R)ᵀ`
with `ψ_0 = i χ_L + η_L` and `ψ_{N-1} = η_R + i χ_R`. -/
theorem modalTransfer_relation_iff_effectiveChainMatrix {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V : Matrix
    (Fin 2) (Fin 2) ℂ) (χL ηL ηR χR : Fin 2 → ℂ) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V
    let K := effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ) V w
    Sum.elim ηR χR = ℳ *ᵥ Sum.elim χL ηL ↔ ∃ ψ : Fin N → Fin 2 → ℂ, K *ᵥ chainVec ψ = chainVec (fun
      i ↦ (if i.val = 0 then (2 * w) • χL else 0) + (if i.val + 1 = N then (2 * w) • χR else 0)) ∧ ψ
      ⟨0, by omega⟩ = I • χL + ηL ∧ ψ ⟨N - 1, by omega⟩ = ηR + I • χR := by
  intro ℳ K; dsimp only [ℳ, K]; rw [spinfulModalTransfer_def, modal_rel_iff_transport_rel]
  constructor
  · intro hM; let T₁ := leftLeadTransfer E t₁ μ θ w V; let T := oneSiteTransfer E t₁ μ θ t₂ ν φ V
    let TN := rightLeadTransfer E t₂ ν φ w V; let Φ₀ := Sum.elim (I • χL + ηL) (χL + I • ηL)
    let ψnat : ℕ → C2 := fun n ↦
      if n = 0 then χL + I • ηL else fun a ↦ ((T ^ (n - 1) * T₁) *ᵥ Φ₀) (Sum.inr a)
    have hnat1 : ψnat 1 = I • χL + ηL := by
      ext a; simpa [ψnat, T₁, leftLeadTransfer_def, Φ₀] using fromBlocks_bot_mulVec _ _ Φ₀ a
    have hstep (m : ℕ) : (T ^ m * T₁) *ᵥ Φ₀ = Sum.elim (ψnat (m + 2)) (ψnat (m + 1)) := by
      ext (a | a) <;> [skip; simp [ψnat]]
      have hT : (T *ᵥ ((T ^ m * T₁) *ᵥ Φ₀)) (Sum.inr a) = ((T ^ m * T₁) *ᵥ Φ₀) (Sum.inl a) := by
        dsimp only [T]; rw [oneSiteTransfer_eq]; exact fromBlocks_bot_mulVec _ _ _ a
      rw [Sum.elim_inl, ← hT, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']; simp [ψnat]
    have hTN_eq : TN *ᵥ Sum.elim (ψnat N) (ψnat (N - 1)) =
        Sum.elim (I • ηR + χR) (ηR + I • χR) := by
      rw [show Sum.elim (ψnat N) (ψnat (N - 1)) = (T ^ (N - 2) * T₁) *ᵥ Φ₀ by
        simpa [show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega] using
          (hstep (N - 2)).symm, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      simpa [TN, T, T₁, spinfulTransportTransfer_def] using hM.symm
    have hψN : ψnat N = ηR + I • χR := by
      ext a; simpa [TN, rightLeadTransfer_def, fromBlocks_bot_mulVec] using congrFun hTN_eq (.inr a)
    let ψ : Fin N → C2 := fun i ↦ ψnat (i.val + 1)
    refine ⟨ψ, (effectiveChainMatrix_mulVec_iff hN E _ _ V w ψ _).mpr ⟨?_, ?_, ?_⟩,
      by simp [ψ, hnat1], by simp [ψ, show N - 1 + 1 = N by omega, hψN]⟩
    · simp only [ψ, ↓reduceIte, show ¬((0 : ℕ) + 1 = N) by omega, add_zero, zero_add]
      rw [hnat1]; exact (bdyL_wave E _ V w χL ηL _).mpr <|
        (leftLeadTransfer_mulVec_iff E ht₁ μ θ w V _ _ _).mpr <|
          by simpa [hnat1] using (hstep 0).symm
    · intro k hk; simp only [ψ, show ¬(k + 1 = 0) by omega, ↓reduceIte,
        show ¬((k + 1) + 1 = N) by omega, add_zero]
      exact (bulk_eq_iff E _ _ V _ _ _).mpr <| (oneSiteTransfer_mulVec_iff E ht₁ μ θ t₂ ν φ V
        _ _ _).mpr <| by rw [← hstep k, ← hstep (k + 1), pow_succ', Matrix.mul_assoc,
          Matrix.mulVec_mulVec]
    · simp only [ψ, show ¬(N - 1 = 0) by omega, ↓reduceIte, show (N - 1) + 1 = N by omega,
        zero_add, show N - 2 + 1 = N - 1 by omega]; rw [hψN]
      exact (bdyR_wave E _ V w _ ηR χR).mpr <|
        (rightLeadTransfer_mulVec_iff E t₂ ν φ hw V _ _ _).mpr (by rw [← hTN_eq, hψN])
  · rintro ⟨ψ, hK, h0, hN1⟩
    rcases (effectiveChainMatrix_mulVec_iff hN E _ _ V w ψ _).mp hK with ⟨hleft, hbulk, hright⟩
    let ψnat : ℕ → C2 := fun n ↦ if n = 0 then χL + I • ηL else
      if n = N + 1 then I • ηR + χR else if hn : n ≤ N then ψ ⟨n - 1, by omega⟩ else 0
    have hnat1 : ψnat 1 = I • χL + ηL := by simp [ψnat, show N ≠ 0 by omega, h0]
    have hnatN : ψnat N = ηR + I • χR := by simp [ψnat, show N ≠ 0 by omega, hN1]
    have hnatN1 : ψnat (N + 1) = I • ηR + χR := by simp [ψnat]
    have hsite (m : ℕ) (hm : m < N) : ψnat (m + 1) = ψ ⟨m, hm⟩ := by simp [ψnat, hm.ne, hm]
    have htr := spinfulTransportTransfer_mulVec_of_chain hN E ht₁ μ θ t₂ ν φ hw V ψnat
      (by simp only [↓reduceIte, show ¬((0 : ℕ) + 1 = N) by omega, add_zero, h0] at hleft
          rw [hsite 1 (by omega), hnat1]; exact (bdyL_wave E _ V w χL ηL _).mp hleft)
      (fun k hk ↦ by
        have hb := hbulk k hk; simp only [show ¬(k + 1 = 0) by omega, ↓reduceIte,
          show ¬((k + 1) + 1 = N) by omega, add_zero] at hb
        rw [hsite (k + 1) (by omega), hsite (k + 2) (by omega), hsite k (by omega)]
        exact (bulk_eq_iff E _ _ V _ _ _).mp hb)
      (by simp only [show ¬(N - 1 = 0) by omega, ↓reduceIte, show (N - 1) + 1 = N by omega,
            zero_add, hN1] at hright
          rw [show N - 1 = N - 2 + 1 by omega, hsite (N - 2) (by omega), hnatN, hnatN1]
          exact (bdyR_wave E _ V w _ ηR χR).mp hright); rwa [hnatN1, hnatN, hnat1] at htr
private theorem isUnit_iff_forall_mulVec_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : IsUnit A ↔ ∀ v : α → ℂ, A *ᵥ v = 0 → v = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not; exact ⟨fun h v hv ↦ by_contra fun hne ↦ h v hne hv, fun h v hne hv ↦ hne (h v hv)⟩
/-- Invertibility equivalence `IsUnit K_eff ↔ IsUnit ℳ₂₂` for the `2N × 2N` chain matrix. -/
theorem isUnit_effectiveChainMatrix_iff_isUnit_modalBlock₂₂ {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V : Matrix
    (Fin 2) (Fin 2) ℂ) : IsUnit (effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ) V w) ↔ IsUnit
    (modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V)) := by
  set ℳ := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V
  set K := effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ) V w
  rw [isUnit_iff_forall_mulVec_eq_zero, isUnit_iff_forall_mulVec_eq_zero]; constructor
  · intro hK ηL h22
    obtain ⟨ψ, hKψ, h0, _⟩ := (modalTransfer_relation_iff_effectiveChainMatrix hN E ht₁ μ θ t₂ ν φ
      hw V 0 ηL (modalBlock₁₂ ℳ *ᵥ ηL) 0).mp
      ((quasibound_eigenchannel_iff ℳ ηL (modalBlock₁₂ ℳ *ᵥ ηL)).mpr ⟨h22, rfl⟩)
    simp only [smul_zero, ite_self, zero_add, add_zero] at hKψ h0
    rw [← h0]; ext a; exact congrFun (hK (chainVec ψ) hKψ) ⟨⟨0, by omega⟩, a⟩
  · intro h22 v hv; let ψ : Fin N → C2 := fun i a ↦ v ⟨i, a⟩
    have hKψ : K *ᵥ chainVec ψ = chainVec (fun _ ↦ 0) := by ext ⟨i, a⟩; exact congrFun hv ⟨i, a⟩
    have h0 : ψ ⟨0, by omega⟩ = 0 := h22 _ ((quasibound_eigenchannel_iff ℳ _ _).mp
      ((modalTransfer_relation_iff_effectiveChainMatrix hN E ht₁ μ θ t₂ ν φ hw V
        0 (ψ ⟨0, by omega⟩) (ψ ⟨N - 1, by omega⟩) 0).mpr
        ⟨ψ, by simpa using hKψ, by simp, by simp⟩)).1
    have hL_inj := (isUnit_iff_forall_mulVec_eq_zero _).mp (isUnit_hopL ht₁ μ θ)
    rcases (effectiveChainMatrix_mulVec_iff hN E _ _ V w ψ fun _ ↦ 0).mp hKψ with ⟨hleft, hb, _⟩
    have hall (m : ℕ) : ∀ hm : m < N, ψ ⟨m, hm⟩ = 0 := by
      induction m using Nat.strong_induction_on with | ind m ih =>
        rcases m with _ | _ | m'' <;> intro hm
        · exact h0
        · rw [h0, mulVec_zero, zero_sub, neg_eq_zero] at hleft; exact hL_inj _ hleft
        · have hb' := hb m'' (by omega)
          rw [ih m'' (by omega) (by omega), ih (m'' + 1) (by omega) (by omega)] at hb'
          simp only [mulVec_zero, zero_add, zero_sub, neg_eq_zero] at hb'; exact hL_inj _ hb'
    ext ⟨i, a⟩; exact congrFun (hall i.val i.isLt) a
private theorem mulVec_eq_implies_matrix_eq {α β : Type*} [Fintype β] {A B : Matrix α β ℂ}
    (h : ∀ v : β → ℂ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j; simpa [Matrix.mulVec_single, mul_one] using congrFun (h (Pi.single j 1)) i
private theorem chainBlock_inv_mulVec_single {N : ℕ} (K : MC N) (hK : IsUnit K) (ψ : Fin N → C2)
    (i j : Fin N) (c : ℂ) (v : C2) (hsol : K *ᵥ chainVec ψ = chainVec fun k ↦ if k = j then c • v
    else 0) : ψ i = c • (chainBlock K⁻¹ i j *ᵥ v) := by
  have hsm : chainVec (fun k ↦ if k = j then c • v else 0) = c • chainVec (fun k ↦ if k = j then v
      else 0) := by ext ⟨k, a⟩; simp only [chainVec_apply, Pi.smul_apply]; split_ifs <;> simp
  have hinv : chainVec ψ = c • (K⁻¹ *ᵥ chainVec fun k ↦ if k = j then v else 0) := by
    rw [← Matrix.one_mulVec (chainVec ψ), ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det
      K).mp hK), ← Matrix.mulVec_mulVec, hsol, hsm, Matrix.mulVec_smul]
  ext a; have ha := congrFun hinv ⟨i, a⟩
  rw [chainVec_apply, Pi.smul_apply, chainVec_mulVec, chainVec_apply,
    Fintype.sum_eq_single j (fun k hk ↦ by simp [hk])] at ha; simpa using ha
/-- Green's-function block formulas for `r_L`, `t_{L→R}`, `r_R`, `t_{R→L}` when `IsUnit ℳ₂₂`. -/
theorem scattering_blocks_eq_effectiveChainMatrix_inv {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V : Matrix
    (Fin 2) (Fin 2) ℂ) (h22 : IsUnit (modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V))) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V
    let K := effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ) V w
    rL ℳ = (2 * w) • chainBlock K⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ - I • 1 ∧ tLR ℳ = (2 * w) •
      chainBlock K⁻¹ ⟨N - 1, by omega⟩ ⟨0, by omega⟩ ∧ rR ℳ = (2 * w) • chainBlock K⁻¹
      ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ - I • 1 ∧ tRL ℳ = (2 * w) • chainBlock K⁻¹ ⟨0, by omega⟩
      ⟨N - 1, by omega⟩ := by
  intro ℳ K
  have hK := (isUnit_effectiveChainMatrix_iff_isUnit_modalBlock₂₂ hN E ht₁ μ θ t₂ ν φ hw V).mpr h22
  have hcol {χL ηL ηR χR v : C2} {j : Fin N} (hrel : Sum.elim ηR χR = ℳ *ᵥ Sum.elim χL ηL)
      (hrhs : (fun i : Fin N ↦ (if i.val = 0 then (2 * w) • χL else 0) +
        (if i.val + 1 = N then (2 * w) • χR else 0)) = fun i ↦ if i = j then (2 * w) • v else 0) :
      I • χL + ηL = (2 * w) • (chainBlock K⁻¹ ⟨0, by omega⟩ j *ᵥ v) ∧
        ηR + I • χR = (2 * w) • (chainBlock K⁻¹ ⟨N - 1, by omega⟩ j *ᵥ v) := by
    obtain ⟨ψ, hKψ, h0, hN1⟩ :=
      (modalTransfer_relation_iff_effectiveChainMatrix hN E ht₁ μ θ t₂ ν φ hw V _ _ _ _).mp hrel
    rw [hrhs] at hKψ; exact ⟨h0 ▸ chainBlock_inv_mulVec_single K hK ψ ⟨0, by omega⟩ j (2 * w) v hKψ,
      hN1 ▸ chainBlock_inv_mulVec_single K hK ψ ⟨N - 1, by omega⟩ j (2 * w) v hKψ⟩
  have hL (χL : C2) := hcol (j := ⟨0, by omega⟩) (v := χL)
    ((scattering_relation_iff_modalTransfer_relation h22 χL (rL ℳ *ᵥ χL) (tLR ℳ *ᵥ χL) 0).mpr
      (by rw [scatteringMatrix_def, fromBlocks_mulVec]; simp [ℳ, Matrix.mulVec_zero]))
    (by ext i a; simp [Fin.ext_iff]); have hR (χR : C2) := hcol (j := ⟨N - 1, by omega⟩) (v := χR)
    ((scattering_relation_iff_modalTransfer_relation h22 0 (tRL ℳ *ᵥ χR) (rR ℳ *ᵥ χR) χR).mpr
      (by rw [scatteringMatrix_def, fromBlocks_mulVec]; simp [ℳ, Matrix.mulVec_zero]))
    (by ext i a; have := i.isLt; by_cases hi : i.val + 1 = N <;>
        simp [hi, Fin.ext_iff, show i.val = N - 1 ↔ i.val + 1 = N by omega])
  exact ⟨mulVec_eq_implies_matrix_eq fun v ↦ by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, ← (hL v).1]; abel,
    mulVec_eq_implies_matrix_eq fun v ↦ by rw [smul_mulVec, ← (hL v).2, smul_zero, add_zero],
    mulVec_eq_implies_matrix_eq fun v ↦ by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, ← (hR v).2]; abel,
    mulVec_eq_implies_matrix_eq fun v ↦ by rw [smul_mulVec, ← (hR v).1, smul_zero, zero_add]⟩
end EffectiveChain

/-! ### Section V.a (cont.): Mirror-transpose symmetry of Zeeman reflection -/
section MirrorTransposeSymmetry
/-- Complex cross-product unit vector `e_⊥ = e_μ × e_ν` perpendicular to both gauge axes. -/
def perpUnitVecC (μ ν : SpinAxis) : Fin 3 → ℂ := μ.unitVecC ⨯₃ ν.unitVecC
/-- Definitional unfolding lemma for `perpUnitVecC`. -/
theorem perpUnitVecC_def (μ ν : SpinAxis) : perpUnitVecC μ ν = μ.unitVecC ⨯₃ ν.unitVecC := by
  unfold perpUnitVecC; rfl
/-- Reflection of `B` across the plane spanned by `e_μ, e_ν`: `B̃ = B - 2 (B · e_⊥) e_⊥`. -/
def reflectPerp (μ ν : SpinAxis) (B : Fin 3 → ℂ) : Fin 3 → ℂ :=
  B - (2 * (B ⬝ᵥ perpUnitVecC μ ν)) • perpUnitVecC μ ν
/-- Definitional unfolding lemma for `reflectPerp`. -/
theorem reflectPerp_def (μ ν : SpinAxis) (B : Fin 3 → ℂ) : reflectPerp μ ν B = B - (2 * (B ⬝ᵥ
    perpUnitVecC μ ν)) • perpUnitVecC μ ν := by unfold reflectPerp; rfl
/-- When `μ ≠ ν`, `e_⊥` is normalized: `e_⊥ · e_⊥ = 1`. -/
theorem perpUnitVecC_dot_self {μ ν : SpinAxis} (hμν : μ ≠ ν) : perpUnitVecC μ ν ⬝ᵥ perpUnitVecC μ ν
    = 1 := by
  rw [perpUnitVecC_def, cross_dot_cross, SpinAxis.unitVecC_dot_self, SpinAxis.unitVecC_dot_self,
    SpinAxis.unitVecC_dot_unitVecC]; simp [hμν]
/-- `reflectPerp μ ν` is an involution whenever `μ ≠ ν`. -/
theorem reflectPerp_involutive {μ ν : SpinAxis} (hμν : μ ≠ ν) (B : Fin 3 → ℂ) : reflectPerp μ ν
    (reflectPerp μ ν B) = B := by
  have hd : reflectPerp μ ν B ⬝ᵥ perpUnitVecC μ ν = -(B ⬝ᵥ perpUnitVecC μ ν) := by
    rw [reflectPerp_def, sub_dotProduct, smul_dotProduct, smul_eq_mul, perpUnitVecC_dot_self hμν]
    ring
  nth_rw 1 [reflectPerp_def]; rw [hd, reflectPerp_def]; ext i; simp [smul_eq_mul]
/-- If `B ⬝ᵥ perpUnitVecC μ ν = 0`, then `reflectPerp μ ν B = B`. -/
theorem reflectPerp_eq_self_of_dot_eq_zero {μ ν : SpinAxis} {B : Fin 3 → ℂ} (h0 : B ⬝ᵥ perpUnitVecC
    μ ν = 0) : reflectPerp μ ν B = B := by simp [reflectPerp_def, h0]
/-- Explicit perpendicular axis `perpUnitVecC .y .x = -e_z`. -/
theorem perpUnitVecC_y_x : perpUnitVecC .y .x = -SpinAxis.z.unitVecC := by
  ext i; fin_cases i <;> simp [perpUnitVecC_def, cross_apply]
/-- Explicit mirror reflection `reflectPerp .y .x B = ![B 0, B 1, -B 2]`. -/
theorem reflectPerp_y_x (B : Fin 3 → ℂ) : reflectPerp .y .x B = ![B 0, B 1, -B 2] := by
  ext i; fin_cases i <;>
    simp [reflectPerp_def, perpUnitVecC_y_x, dotProduct, Fin.sum_univ_three]; ring
private theorem unitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
private theorem unitary_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
/-- Unitary transpose conjugation preserves `σ_μ, σ_ν, hopL, hopR` and flips `B ↦ B̃`. -/
theorem unitary_conj_pauliMat_perp_transpose {μ ν : SpinAxis} (hμν : μ ≠ ν) {U : Matrix (Fin 2)
    (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hμ : U * (pauliMat μ)ᵀ * Uᴴ = pauliMat μ) (hν : U
    * (pauliMat ν)ᵀ * Uᴴ = pauliMat ν) : U * (pauliVec (perpUnitVecC μ ν))ᵀ * Uᴴ = -pauliVec
    (perpUnitVecC μ ν) ∧ (∀ (V₀ : ℂ) (B : Fin 3 → ℂ), U * (onsiteMatrix V₀ B)ᵀ * Uᴴ = onsiteMatrix
    V₀ (reflectPerp μ ν B)) ∧ (∀ t₁ θ : ℂ, U * (hopL t₁ μ θ)ᵀ * Uᴴ = hopL t₁ μ θ) ∧ (∀ t₂ φ : ℂ, U *
    (hopR t₂ ν φ)ᵀ * Uᴴ = hopR t₂ ν φ) := by
  have hU_mul := unitary_mul_conjTranspose hU; have hUh_mul := unitary_conjTranspose_mul hU
  have hprod : pauliMat μ * pauliMat ν = I • pauliVec (perpUnitVecC μ ν) := by
    rw [← pauliVec_unitVecC μ, ← pauliVec_unitVecC ν, pauliVec_mul_pauliVec,
      SpinAxis.unitVecC_dot_unitVecC]; simp [hμν, perpUnitVecC_def]
  have hperp : U * (pauliVec (perpUnitVecC μ ν))ᵀ * Uᴴ = -pauliVec (perpUnitVecC μ ν) := by
    suffices h1 : I • (U * (pauliVec (perpUnitVecC μ ν))ᵀ * Uᴴ) =
        -(I • pauliVec (perpUnitVecC μ ν)) by
      simpa [smul_smul, smul_neg] using congrArg ((-I) • ·) h1
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← transpose_smul, ← hprod, transpose_mul,
      ← eq_neg_of_add_eq_zero_right (pauliMat_anticomm hμν)]
    conv_rhs => rw [← hν, ← hμ]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUh_mul, Matrix.one_mul]
  refine ⟨hperp, fun V₀ B ↦ ?_, fun t₁ θ ↦ ?_, fun t₂ φ ↦ ?_⟩
  · have hB : pauliVec B = (B ⬝ᵥ μ.unitVecC) • pauliMat μ + (B ⬝ᵥ ν.unitVecC) • pauliMat ν +
        (B ⬝ᵥ perpUnitVecC μ ν) • pauliVec (perpUnitVecC μ ν) := by
      conv_lhs => rw [vec3_decomp_of_ne_axis hμν B]
      simp [pauliVec_add, pauliVec_smul, pauliVec_unitVecC, perpUnitVecC_def]
    rw [onsiteMatrix_apply, onsiteMatrix_apply, reflectPerp_def, pauliVec_sub, pauliVec_smul, hB]
    simp only [transpose_add, transpose_smul, transpose_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul, hμ, hν, hperp, smul_neg,
      sub_eq_add_neg]; module
  · simp [hopL_eq, gaugeMatrix_eq_cos_add_sin, transpose_smul, transpose_add, Matrix.mul_add,
      Matrix.add_mul, hU_mul, hμ]
  · simp [hopR_eq, gaugeMatrix_eq_cos_add_sin, transpose_smul, transpose_add, Matrix.mul_add,
      Matrix.add_mul, hU_mul, hν]
/-- Concrete unitary mirror matrix `U` exists for every pair of distinct spin axes `μ ≠ ν`. -/
theorem exists_mirrorUnitary_of_ne_axis {μ ν : SpinAxis} (hμν : μ ≠ ν) : ∃ U : Matrix (Fin 2)
    (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ ∧ U * (pauliMat μ)ᵀ * Uᴴ = pauliMat μ ∧ U * (pauliMat ν)ᵀ
    * Uᴴ = pauliMat ν := by
  have hmem (κ : SpinAxis) : pauliMat κ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliMat_conjTranspose, pauliMat_mul_self]
  have hz (κ : SpinAxis) : pauliMat .z * (pauliMat κ)ᵀ * (pauliMat .z)ᴴ =
      if κ = .x then -pauliMat .x else pauliMat κ := by
    cases κ <;> rw [pauliMat_transpose, pauliMat_conjTranspose] <;>
      simp [pauliMat_x, pauliMat_y, pauliMat_z]
  let hx := pauliMat_x_conj_transpose; cases μ <;> cases ν <;> try exact absurd rfl hμν
  · exact ⟨pauliMat .x, hmem .x, by simpa using hx .x, by simpa using hx .y⟩
  · exact ⟨1, one_mem _, by simp [pauliMat_transpose], by simp [pauliMat_transpose]⟩
  · exact ⟨pauliMat .x, hmem .x, by simpa using hx .y, by simpa using hx .x⟩
  · exact ⟨pauliMat .z, hmem .z, by simpa using hz .y, by simpa using hz .z⟩
  · exact ⟨1, one_mem _, by simp [pauliMat_transpose], by simp [pauliMat_transpose]⟩
  · exact ⟨pauliMat .z, hmem .z, by simpa using hz .z, by simpa using hz .y⟩
/-- Combined spatial site-reversal `n ↦ N - 1 - n` and spin-space unitary `U` on `Fin N × Fin 2`. -/
def mirrorUnitary (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2)
    ℂ := Matrix.of fun p q ↦ if p.1 = Fin.rev q.1 then U p.2 q.2 else 0
/-- Definitional unfolding lemma for `mirrorUnitary`. -/
theorem mirrorUnitary_def (N : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : mirrorUnitary N U = Matrix.of fun
    p q ↦ if p.1 = Fin.rev q.1 then U p.2 q.2 else 0 := by unfold mirrorUnitary; rfl
/-- `mirrorUnitary N U` is unitary on `Fin N × Fin 2` whenever `U ∈ U(2)`. -/
theorem mirrorUnitary_mem_unitaryGroup {N : ℕ} {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup
    (Fin 2) ℂ) : mirrorUnitary N U ∈ unitaryGroup (Fin N × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]; ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mirrorUnitary_def, Matrix.of_apply, conjTranspose_apply, apply_ite star, star_zero]
  rw [Fintype.sum_eq_single (Fin.rev i)
    (fun k hk ↦ by simp [show i ≠ Fin.rev k from fun h ↦ hk (by rw [h, Fin.rev_rev])])]
  simp only [Fin.rev_rev, ↓reduceIte, mul_ite, mul_zero]; by_cases hij : j = i
  · subst hij; simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun (unitary_mul_conjTranspose hU) a) b
  · simp [hij, Ne.symm hij]
private theorem chainBlock_mirrorUnitary_conj_transpose (N : ℕ) (U : M2) (M : MC N) (i j : Fin N) :
    chainBlock (mirrorUnitary N U * Mᵀ * (mirrorUnitary N U)ᴴ) i j = U * (chainBlock M (Fin.rev j)
    (Fin.rev i))ᵀ * Uᴴ := by
  ext a b; simp only [chainBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, mirrorUnitary_def,
    Matrix.of_apply, conjTranspose_apply, transpose_apply, apply_ite star, star_zero]
  rw [Fintype.sum_eq_single (Fin.rev j) fun x hx ↦
    by simp [show j ≠ Fin.rev x from fun h ↦ hx (by rw [h, Fin.rev_rev])]]
  simp only [Fin.rev_rev, ↓reduceIte]; refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1
  rw [Fintype.sum_eq_single (Fin.rev i) fun y hy ↦
    by simp [show i ≠ Fin.rev y from fun h ↦ hy (by rw [h, Fin.rev_rev])]]; simp
private theorem mirrorUnitary_conj_transpose_effectiveChainMatrix {N : ℕ} (E t₁ : ℂ) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ w V₀ : ℂ) (B : C3) (hμν : μ ≠ ν) {U : M2} (hU : U ∈ unitaryGroup
    (Fin 2) ℂ) (hμ : U * (pauliMat μ)ᵀ * Uᴴ = pauliMat μ) (hν : U * (pauliMat ν)ᵀ * Uᴴ = pauliMat
    ν) : mirrorUnitary N U * (effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ)
    (onsiteMatrix V₀ B) w)ᵀ * (mirrorUnitary N U)ᴴ = effectiveChainMatrix N E (hopL t₁ μ θ)
    (hopR t₂ ν φ) (onsiteMatrix V₀ (reflectPerp μ ν B)) w := by
  have hUUh := unitary_mul_conjTranspose hU
  obtain ⟨_, honsite, hL, hR⟩ := unitary_conj_pauliMat_perp_transpose hμν hU hμ hν
  ext ⟨i, a⟩ ⟨j, b⟩; change chainBlock (mirrorUnitary N U * _ᵀ * (mirrorUnitary N U)ᴴ) i j a b =
    chainBlock (effectiveChainMatrix N E _ _ _ w) i j a b
  rw [chainBlock_mirrorUnitary_conj_transpose, chainBlock_effectiveChainMatrix,
    chainBlock_effectiveChainMatrix]; have := i.isLt; have := j.isLt
  have hrev (a b : Fin N) : (Fin.rev a).val + 1 = (Fin.rev b).val ↔ b.val + 1 = a.val := by
    simp [Fin.val_rev]; omega
  simp only [transpose_add, Matrix.mul_add, Matrix.add_mul, apply_ite Matrix.transpose,
    transpose_zero]; by_cases hji : j = i
  · subst hji; have hbd : (Fin.rev j).val = 0 ∨ (Fin.rev j).val + 1 = N ↔
        j.val = 0 ∨ j.val + 1 = N := by simp [Fin.val_rev]; omega
    simp only [hbd, show ¬((Fin.rev j).val + 1 = (Fin.rev j).val) by omega,
      show ¬(j.val + 1 = j.val) by omega, ↓reduceIte, transpose_sub, transpose_smul, transpose_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh,
      honsite, Matrix.mul_zero, Matrix.zero_mul, add_zero]; split_ifs <;> simp [hUUh]
  · simp only [mt (Fin.rev_injective.eq_iff.trans eq_comm).mp hji, hji, ↓reduceIte, hrev j i,
      hrev i j, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    by_cases hup : i.val + 1 = j.val <;> by_cases hdn : j.val + 1 = i.val <;>
      simp [hup, hdn, hL, hR]
/-- Invertibility of `ℳ₂₂` is preserved under perpendicular Zeeman field reflection `B ↦ B̃`. -/
theorem isUnit_modalBlock₂₂_reflectPerp_iff {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    {μ ν : SpinAxis} (hμν : μ ≠ ν) (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ) (B : Fin 3 → ℂ) :
    IsUnit (modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ B))) ↔ IsUnit
    (modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ (reflectPerp μ ν
    B)))) := by
  obtain ⟨U, hU, hμ, hν⟩ := exists_mirrorUnitary_of_ne_axis hμν
  rw [← isUnit_effectiveChainMatrix_iff_isUnit_modalBlock₂₂ hN E ht₁ μ θ t₂ ν φ hw,
    ← isUnit_effectiveChainMatrix_iff_isUnit_modalBlock₂₂ hN E ht₁ μ θ t₂ ν φ hw,
    ← mirrorUnitary_conj_transpose_effectiveChainMatrix E t₁ μ θ t₂ ν φ w V₀ B hμν hU hμ hν]
  set W := mirrorUnitary N U; have hW_mem := mirrorUnitary_mem_unitaryGroup (N := N) hU
  set K := effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ) (onsiteMatrix V₀ B) w
  let Wu : (MC N)ˣ := ⟨W, Wᴴ, unitary_mul_conjTranspose hW_mem, unitary_conjTranspose_mul hW_mem⟩
  rw [show W * Kᵀ * Wᴴ = ↑Wu * Kᵀ * ↑(Wu⁻¹) from rfl, Units.isUnit_mul_units,
    Units.isUnit_units_mul]; simp [Matrix.isUnit_iff_isUnit_det]
/-- Exact mirror-transpose reflection symmetry (`eq:sensing_mirror_transpose`):
`r_L(E; B) = U r_R(E; B̃)^T U†` for any unitary `U` preserving `σ_μ^T` and `σ_ν^T`. -/
theorem rL_eq_unitary_conj_rR_reflectPerp_transpose {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) {μ ν : SpinAxis} (hμν : μ ≠ ν) (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ)
    (B : Fin 3 → ℂ) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hμ : U *
    (pauliMat μ)ᵀ * Uᴴ = pauliMat μ) (hν : U * (pauliMat ν)ᵀ * Uᴴ = pauliMat ν) : rL
    (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ B)) = U * (rR (spinfulModalTransfer N
    E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ (reflectPerp μ ν B))))ᵀ * Uᴴ := by
  set B_ref := reflectPerp μ ν B
  set ℳ := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ B)
  set ℳ_ref := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ B_ref)
  by_cases h22 : IsUnit (modalBlock₂₂ ℳ)
  · have h22_ref := (isUnit_modalBlock₂₂_reflectPerp_iff hN E ht₁ hμν θ t₂ φ hw V₀ B).mp h22
    set K := effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ) (onsiteMatrix V₀ B) w
    set K_ref := effectiveChainMatrix N E (hopL t₁ μ θ) (hopR t₂ ν φ) (onsiteMatrix V₀ B_ref) w
    let W := mirrorUnitary N U; have hW := mirrorUnitary_mem_unitaryGroup (N := N) hU
    have hKinv : K⁻¹ = W * (K_ref⁻¹)ᵀ * Wᴴ := Matrix.inv_eq_right_inv <| by
      have hK_ref := (isUnit_effectiveChainMatrix_iff_isUnit_modalBlock₂₂
        hN E ht₁ μ θ t₂ ν φ hw _).mpr h22_ref; have hK_conj : W * K_refᵀ * Wᴴ = K := by
        have h := mirrorUnitary_conj_transpose_effectiveChainMatrix
          (N := N) E t₁ μ θ t₂ ν φ w V₀ B_ref hμν hU hμ hν; rwa [reflectPerp_involutive hμν] at h
      rw [← hK_conj]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W,
        unitary_conjTranspose_mul hW, Matrix.one_mul, ← Matrix.mul_assoc K_refᵀ (K_ref⁻¹)ᵀ,
        ← transpose_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK_ref),
        transpose_one, Matrix.one_mul, unitary_mul_conjTranspose hW]
    have hblk : chainBlock K⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ =
        U * (chainBlock K_ref⁻¹ ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩)ᵀ * Uᴴ := by
      rw [hKinv, chainBlock_mirrorUnitary_conj_transpose, show Fin.rev (⟨0, by omega⟩ : Fin N) =
        ⟨N - 1, by omega⟩ from Fin.ext (by simp [Fin.val_rev])]
    rw [(scattering_blocks_eq_effectiveChainMatrix_inv hN E ht₁ μ θ t₂ ν φ hw _ h22).1,
      (scattering_blocks_eq_effectiveChainMatrix_inv hN E ht₁ μ θ t₂ ν φ hw _ h22_ref).2.2.1,
      hblk, transpose_sub, transpose_smul, transpose_smul, transpose_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, unitary_mul_conjTranspose hU]
  · rw [rL_def, rR_def,
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr h22),
      Matrix.nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr <|
        mt (isUnit_modalBlock₂₂_reflectPerp_iff hN E ht₁ hμν θ t₂ φ hw V₀ B).mpr h22)]; simp
/-- `(μ, ν) = (.y, .x)` mirror-transpose specialization with `U = σ_x`, `B̃ = ![B 0, B 1, -B 2]`. -/
theorem rL_eq_pauliX_conj_rR_reflectZ_transpose {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ) (B : Fin 3 → ℂ) : rL (spinfulModalTransfer N E t₁ .y
    θ t₂ .x φ w (onsiteMatrix V₀ B)) = pauliMat .x * (rR (spinfulModalTransfer N E t₁ .y θ t₂ .x φ w
    (onsiteMatrix V₀ ![B 0, B 1, -B 2])))ᵀ * (pauliMat .x)ᴴ := by
  rw [← reflectPerp_y_x B]
  exact rL_eq_unitary_conj_rR_reflectPerp_transpose hN E ht₁ (by decide) θ t₂ φ hw V₀ B
    (by rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliMat_conjTranspose, pauliMat_mul_self])
    (by simpa using pauliMat_x_conj_transpose .y) (by simpa using pauliMat_x_conj_transpose .x)
end MirrorTransposeSymmetry

/-! ### Section V.a (cont.): Unpolarized directional reflection contrast `A_refl` -/
section DirectionalContrast
/-- Unpolarized reflectance `R_α = (1 / 2) Re Tr(r_α† r_α)`. -/
noncomputable def unpolarizedReflectance (r : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (rᴴ * r).trace.re
/-- Definitional unfolding lemma for `unpolarizedReflectance`. -/
theorem unpolarizedReflectance_def (r : Matrix (Fin 2) (Fin 2) ℂ) : unpolarizedReflectance r =
    (1 / 2 : ℝ) * (rᴴ * r).trace.re := by unfold unpolarizedReflectance; rfl
/-- Explicit Frobenius-norm expression `R_α = (1 / 2) ∑ i j, Complex.normSq (r i j)`. -/
theorem unpolarizedReflectance_eq_sum_normSq (r : Matrix (Fin 2) (Fin 2) ℂ) : unpolarizedReflectance
    r = (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (r i j) := by
  simp only [unpolarizedReflectance_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    conjTranspose_apply, Complex.re_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
/-- Unpolarized reflectance is nonnegative. -/
theorem unpolarizedReflectance_nonneg (r : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ unpolarizedReflectance
    r := by
  rw [unpolarizedReflectance_eq_sum_normSq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Complex.normSq_nonneg _)
/-- Invariance of unpolarized reflectance under `r ↦ U r^T U†` for `U ∈ U(2)`. -/
theorem unpolarizedReflectance_unitary_conj_transpose {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈
    unitaryGroup (Fin 2) ℂ) (r : Matrix (Fin 2) (Fin 2) ℂ) : unpolarizedReflectance (U * rᵀ * Uᴴ) =
    unpolarizedReflectance r := by
  have hUhU := unitary_conjTranspose_mul hU; simp only [unpolarizedReflectance_def]; congr 2
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul, show (rᵀ)ᴴ =
    (rᴴ)ᵀ from rfl, ← Matrix.mul_assoc (rᴴ)ᵀ rᵀ, ← transpose_mul, Matrix.trace_mul_comm U,
    Matrix.mul_assoc, hUhU, Matrix.mul_one, Matrix.trace_transpose, Matrix.trace_mul_comm]
/-- Invariance of unpolarized reflectance under right-multiplication by `U ∈ U(2)`. -/
theorem unpolarizedReflectance_mul_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup
    (Fin 2) ℂ) (r : Matrix (Fin 2) (Fin 2) ℂ) : unpolarizedReflectance (r * U) =
    unpolarizedReflectance r := by
  simp only [unpolarizedReflectance_def]; congr 2
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc, unitary_mul_conjTranspose hU, Matrix.mul_one]
/-- Scaling law `unpolarizedReflectance (c • r) = ‖c‖² * unpolarizedReflectance r`. -/
theorem unpolarizedReflectance_smul (c : ℂ) (r : Matrix (Fin 2) (Fin 2) ℂ) : unpolarizedReflectance
    (c • r) = Complex.normSq c * unpolarizedReflectance r := by
  simp only [unpolarizedReflectance_eq_sum_normSq, Matrix.smul_apply, smul_eq_mul, map_mul,
    ← Finset.mul_sum]; ring
/-- Signed directional reflection contrast `A_refl = (R_L - R_R) / (R_L + R_R)`. -/
noncomputable def directionalContrast (RL RR : ℝ) : ℝ := (RL - RR) / (RL + RR)
/-- Definitional unfolding lemma for `directionalContrast`. -/
theorem directionalContrast_def (RL RR : ℝ) : directionalContrast RL RR = (RL - RR) /
    (RL + RR) := by unfold directionalContrast; rfl
/-- Left reflectance at `B` equals right reflectance at reflected field `B̃`. -/
theorem unpolarizedReflectance_rL_eq_rR_reflectPerp {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) {μ ν : SpinAxis} (hμν : μ ≠ ν) (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ)
    (B : Fin 3 → ℂ) : unpolarizedReflectance (rL (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w
    (onsiteMatrix V₀ B))) = unpolarizedReflectance (rR (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w
    (onsiteMatrix V₀ (reflectPerp μ ν B)))) := by
  obtain ⟨U, hU, hμ, hν⟩ := exists_mirrorUnitary_of_ne_axis hμν
  rw [rL_eq_unitary_conj_rR_reflectPerp_transpose hN E ht₁ hμν θ t₂ φ hw V₀ B hU hμ hν,
    unpolarizedReflectance_unitary_conj_transpose hU]
/-- Right reflectance at `B` equals left reflectance at reflected field `B̃`. -/
theorem unpolarizedReflectance_rR_eq_rL_reflectPerp {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) {μ ν : SpinAxis} (hμν : μ ≠ ν) (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ)
    (B : Fin 3 → ℂ) : unpolarizedReflectance (rR (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w
    (onsiteMatrix V₀ B))) = unpolarizedReflectance (rL (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w
    (onsiteMatrix V₀ (reflectPerp μ ν B)))) := by
  have h :=
    unpolarizedReflectance_rL_eq_rR_reflectPerp hN E ht₁ hμν θ t₂ φ hw V₀ (reflectPerp μ ν B)
  rw [reflectPerp_involutive hμν] at h; exact h.symm
/-- Oddness of `A_refl(E; B)` under perpendicular Zeeman field reflection `B ↦ B̃`. -/
theorem directionalContrast_reflectPerp {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    {μ ν : SpinAxis} (hμν : μ ≠ ν) (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ) (B : Fin 3 → ℂ) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ B)
    let ℳ_ref := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ (reflectPerp μ ν B))
    directionalContrast (unpolarizedReflectance (rL ℳ_ref)) (unpolarizedReflectance (rR ℳ_ref)) =
      -directionalContrast (unpolarizedReflectance (rL ℳ)) (unpolarizedReflectance (rR ℳ)) := by
  intro ℳ ℳ_ref; simp only [directionalContrast_def]
  rw [← unpolarizedReflectance_rR_eq_rL_reflectPerp hN E ht₁ hμν θ t₂ φ hw V₀ B,
    ← unpolarizedReflectance_rL_eq_rR_reflectPerp hN E ht₁ hμν θ t₂ φ hw V₀ B]; ring
/-- Symmetry-protected null: `A_refl(E; B) = 0` whenever `B ⬝ᵥ e_⊥ = 0`. -/
theorem directionalContrast_eq_zero_of_dot_perp_eq_zero {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ}
    (ht₁ : t₁ ≠ 0) {μ ν : SpinAxis} (hμν : μ ≠ ν) (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ)
    {B : Fin 3 → ℂ} (hB : B ⬝ᵥ perpUnitVecC μ ν = 0) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (onsiteMatrix V₀ B)
    directionalContrast (unpolarizedReflectance (rL ℳ)) (unpolarizedReflectance (rR ℳ)) = 0 := by
  intro ℳ; have hRL := unpolarizedReflectance_rL_eq_rR_reflectPerp hN E ht₁ hμν θ t₂ φ hw V₀ B
  rw [reflectPerp_eq_self_of_dot_eq_zero hB] at hRL
  dsimp only [ℳ]; unfold directionalContrast; rw [hRL, sub_self, zero_div]
/-- Abelian null: when `μ = ν` and `[B · σ, σ_μ] = 0`, `r_L = r_R` and `A_refl = 0`. -/
theorem abelian_directionalContrast_eq_zero {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    (μ : SpinAxis) (θ : ℂ) {t₂ : ℂ} (ht₂ : t₂ ≠ 0) (φ : ℂ) {w : ℂ} (hw : w ≠ 0) (V₀ : ℂ)
    {B : Fin 3 → ℂ} (hcomm : Commute (pauliVec B) (pauliMat μ)) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w (onsiteMatrix V₀ B)
    rR ℳ = rL ℳ ∧ directionalContrast (unpolarizedReflectance (rL ℳ)) (unpolarizedReflectance (rR
      ℳ)) = 0 := by
  intro ℳ
  have hr : rR ℳ = rL ℳ := spinfulModalTransfer_abelian_rR_eq_rL hN E ht₁ μ θ ht₂ φ hw <| by
    rw [onsiteMatrix_apply]; exact ((Commute.one_left _).smul_left V₀).add_left hcomm
  exact ⟨hr, by simp only [directionalContrast_def, hr, sub_self, zero_div]⟩
end DirectionalContrast

/-! ### Section V.b: Polarimetric readout near invisibility and chain differentiability -/
section PolarimetricReadout
/-- Entrywise differentiability `A'(x)` of a real-parameterized complex matrix family `A(δ)`. -/
def HasMatrixDerivAt {m n : Type*} (A : ℝ → Matrix m n ℂ) (A' : Matrix m n ℂ) (x : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun δ ↦ A δ i j) (A' i j) x
/-- Definitional unfolding lemma for `HasMatrixDerivAt`. -/
theorem HasMatrixDerivAt_def {m n : Type*} (A : ℝ → Matrix m n ℂ) (A' : Matrix m n ℂ) (x : ℝ) :
    HasMatrixDerivAt A A' x ↔ ∀ i j, HasDerivAt (fun δ ↦ A δ i j) (A' i j) x := by
  unfold HasMatrixDerivAt; rfl
private theorem hasMatrixDerivAt_const {m n : Type*} (C : Matrix m n ℂ) (x : ℝ) : HasMatrixDerivAt
    (fun _ ↦ C) 0 x := fun _ _ ↦ hasDerivAt_const x _
private theorem hasMatrixDerivAt_mul {m n p : Type*} [Fintype n] {A : ℝ → Matrix m n ℂ}
    {B : ℝ → Matrix n p ℂ} {A' : Matrix m n ℂ} {B' : Matrix n p ℂ} {x : ℝ} (hA : HasMatrixDerivAt A
    A' x) (hB : HasMatrixDerivAt B B' x) : HasMatrixDerivAt (fun δ ↦ A δ * B δ)
    (A' * B x + A x * B') x := fun i j ↦ by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).fun_mul (hB k j)
private theorem hasMatrixDerivAt_topLeft {A : ℝ → M2} {B C D A' : M2} {x : ℝ} (hA : HasMatrixDerivAt
    A A' x) : HasMatrixDerivAt (fun δ ↦ fromBlocks (A δ) B C D) (fromBlocks A' 0 0 0) x := by
  rintro (i | i) (j | j) <;> [exact hA i j; exact hasDerivAt_const x _;
    exact hasDerivAt_const x _; exact hasDerivAt_const x _]
private theorem hasMatrixDerivAt_mulVec {m n : Type*} [Fintype n] {A : ℝ → Matrix m n ℂ}
    {A' : Matrix m n ℂ} {x : ℝ} (hA : HasMatrixDerivAt A A' x) (v : n → ℂ) (i : m) : HasDerivAt
    (fun δ ↦ (A δ *ᵥ v) i) ((A' *ᵥ v) i) x := by
  simp only [Matrix.mulVec, dotProduct]; exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul_const (v k)
/-- Normalized spinor `η̂ = η / √(η† η)` (`0` if `η = 0`). -/
noncomputable def unitSpinor (η : Fin 2 → ℂ) : Fin 2 → ℂ := ((Real.sqrt (star η ⬝ᵥ η).re)⁻¹ : ℂ) • η
/-- Definitional unfolding lemma for `unitSpinor`. -/
theorem unitSpinor_def (η : Fin 2 → ℂ) : unitSpinor η = ((Real.sqrt (star η ⬝ᵥ η).re)⁻¹ : ℂ) •
    η := by unfold unitSpinor; rfl
/-- Normalization leaves the Bloch vector invariant: `S[η̂] = S[η]` for every `η ≠ 0`. -/
theorem blochVec_unitSpinor {η : Fin 2 → ℂ} (hη : η ≠ 0) : blochVec (unitSpinor η) = blochVec
    η := by
  rw [unitSpinor_def, ← Complex.ofReal_inv]
  exact blochVec_smul (Complex.ofReal_ne_zero.mpr (inv_ne_zero
    (Real.sqrt_pos.mpr ((star_dotProduct_self_re_pos_iff η).mpr hη)).ne')) η
/-- Normalized spinor has unit squared norm `(η̂† η̂).re = 1` whenever `η ≠ 0`. -/
theorem star_dotProduct_unitSpinor_re {η : Fin 2 → ℂ} (hη : η ≠ 0) : (star (unitSpinor η) ⬝ᵥ
    unitSpinor η).re = 1 := by
  have hpos : 0 < (star η ⬝ᵥ η).re := (star_dotProduct_self_re_pos_iff η).mpr hη
  have h1 : ‖((Real.sqrt (star η ⬝ᵥ η).re)⁻¹ : ℂ)‖ ^ 2 = (star η ⬝ᵥ η).re⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le]
  rw [unitSpinor_def, star_dotProduct_self_re]; simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
    mul_pow, h1, ← mul_add, ← star_dotProduct_self_re]; exact inv_mul_cancel₀ hpos.ne'
/-- First-order derivative of the normalized output spinor `η̂_R(δ)` at `δ = 0`. -/
noncomputable def unitSpinorDeriv (χ₀ : Fin 2 → ℂ) (τ₀ : ℂ) (η' : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ((-((star (τ₀ • χ₀) ⬝ᵥ η').re / ‖τ₀‖ ^ 3) : ℝ) : ℂ) • (τ₀ • χ₀) + ((‖τ₀‖⁻¹ : ℝ) : ℂ) • η'
/-- Definitional unfolding lemma for `unitSpinorDeriv`. -/
theorem unitSpinorDeriv_def (χ₀ : Fin 2 → ℂ) (τ₀ : ℂ) (η' : Fin 2 → ℂ) : unitSpinorDeriv χ₀ τ₀ η' =
    ((-((star (τ₀ • χ₀) ⬝ᵥ η').re / ‖τ₀‖ ^ 3) : ℝ) : ℂ) • (τ₀ • χ₀) + ((‖τ₀‖⁻¹ : ℝ) : ℂ) • η' := by
  unfold unitSpinorDeriv; rfl
/-- First-order derivative of the output Bloch vector `S_out(δ)` at `δ = 0`. -/
noncomputable def blochVecDeriv (χ₀ : Fin 2 → ℂ) (τ₀ : ℂ) (η' : Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun μ ↦ let w := τ₀⁻¹ • η' - (star χ₀ ⬝ᵥ (τ₀⁻¹ • η')) • χ₀
    2 * (star χ₀ ⬝ᵥ (pauliMat (match μ with | 0 => .x | 1 => .y | 2 => .z) *ᵥ w)).re
/-- Definitional unfolding lemma for `blochVecDeriv`. -/
theorem blochVecDeriv_def (χ₀ : Fin 2 → ℂ) (τ₀ : ℂ) (η' : Fin 2 → ℂ) (μ : Fin 3) : blochVecDeriv χ₀
    τ₀ η' μ = let w := τ₀⁻¹ • η' - (star χ₀ ⬝ᵥ (τ₀⁻¹ • η')) • χ₀
      2 * (star χ₀ ⬝ᵥ (pauliMat (match μ with | 0 => .x | 1 => .y | 2 => .z) *ᵥ w)).re := by
  unfold blochVecDeriv; rfl
private theorem hasDerivAt_herm_re (M : M2) (hM : M.IsHermitian) {u : ℝ → C2} {u' : C2} {x : ℝ}
    (hu : ∀ i, HasDerivAt (fun δ ↦ u δ i) (u' i) x) : HasDerivAt (fun δ ↦ (star (u δ) ⬝ᵥ (M *ᵥ u
    δ)).re) (2 * (star (u x) ⬝ᵥ (M *ᵥ u')).re) x := by
  have hMu (i : Fin 2) : HasDerivAt (fun δ ↦ (M *ᵥ u δ) i) ((M *ᵥ u') i) x := by
    simp only [Matrix.mulVec, dotProduct]; exact HasDerivAt.fun_sum fun k _ ↦ (hu k).const_mul _
  have hsum : HasDerivAt (fun δ ↦ star (u δ) ⬝ᵥ (M *ᵥ u δ))
      (star u' ⬝ᵥ (M *ᵥ u x) + star (u x) ⬝ᵥ (M *ᵥ u')) x := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
    simpa [add_assoc, add_left_comm, add_comm] using
      ((hu 0).star.fun_mul (hMu 0)).fun_add ((hu 1).star.fun_mul (hMu 1))
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsum).congr_deriv ?_
  have hsym := congrArg Complex.re (hM.star_dotProduct_mulVec_comm (u x) u')
  simp only [Complex.star_def, Complex.conj_re] at hsym
  simp only [Complex.reCLM_apply, Complex.add_re, hsym]; ring
private theorem hasDerivAt_dot_re {u : ℝ → C2} {u' : C2} {x : ℝ} (hu : ∀ i, HasDerivAt
    (fun δ ↦ u δ i) (u' i) x) : HasDerivAt (fun δ ↦ (star (u δ) ⬝ᵥ u δ).re) (2 * (star (u x) ⬝ᵥ
    u').re) x := by simpa using hasDerivAt_herm_re 1 Matrix.isHermitian_one hu
/-- Near `r_L(0) χ₀ = 0`, `r_L(δ) χ₀` varies linearly while `‖r_L(δ) χ₀‖²` has zero slope. -/
theorem hasDerivAt_reflected_intensity_eq_zero {rL : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {rL' : Matrix
    (Fin 2) (Fin 2) ℂ} (hrL : HasMatrixDerivAt rL rL' 0) {χ₀ : Fin 2 → ℂ} (hr0 : rL 0 *ᵥ χ₀ = 0) :
    (∀ i, HasDerivAt (fun δ ↦ (rL δ *ᵥ χ₀) i) ((rL' *ᵥ χ₀) i) 0) ∧ HasDerivAt (fun δ ↦ ∑ i : Fin 2,
    ‖(rL δ *ᵥ χ₀) i‖ ^ 2) 0 0 := by
  have hv := fun i ↦ hasMatrixDerivAt_mulVec hrL χ₀ i; refine ⟨hv, ?_⟩
  rw [show (fun δ ↦ ∑ i : Fin 2, ‖(rL δ *ᵥ χ₀) i‖ ^ 2) = fun δ ↦ (star (rL δ *ᵥ χ₀) ⬝ᵥ
    (rL δ *ᵥ χ₀)).re from by ext δ; rw [star_dotProduct_self_re, Fin.sum_univ_two]]
  simpa [hr0] using hasDerivAt_dot_re hv
private theorem smul_unit_dot_re (χ₀ : C2) (hχ₀ : (star χ₀ ⬝ᵥ χ₀).re = 1) (τ₀ : ℂ) : (star (τ₀ • χ₀)
    ⬝ᵥ (τ₀ • χ₀)).re = ‖τ₀‖ ^ 2 := by
  rw [star_dotProduct_self_re]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add, ← star_dotProduct_self_re,
    hχ₀, mul_one]
/-- First-order derivative of the normalized transmitted spinor `η̂_R(δ)` at `δ = 0`. -/
theorem hasDerivAt_unitSpinor_of_leftInvisible {tLR : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {tLR' : Matrix
    (Fin 2) (Fin 2) ℂ} (htLR : HasMatrixDerivAt tLR tLR' 0) {χ₀ : Fin 2 → ℂ} (hχ₀ :
    (star χ₀ ⬝ᵥ χ₀).re = 1) {τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) (ht0 : tLR 0 *ᵥ χ₀ = τ₀ • χ₀) : ∀ i : Fin 2,
    HasDerivAt (fun δ ↦ unitSpinor (tLR δ *ᵥ χ₀) i) (unitSpinorDeriv χ₀ τ₀ (tLR' *ᵥ χ₀) i) 0 := by
  have hη := fun j ↦ hasMatrixDerivAt_mulVec htLR χ₀ j
  have hD0 : (star (tLR 0 *ᵥ χ₀) ⬝ᵥ (tLR 0 *ᵥ χ₀)).re = ‖τ₀‖ ^ 2 := ht0 ▸ smul_unit_dot_re χ₀ hχ₀ τ₀
  have hτpos := norm_pos_iff.mpr hτ₀
  have hinv := (((hasDerivAt_dot_re hη).sqrt (by rw [hD0]; positivity)).fun_inv
    (by rw [hD0, Real.sqrt_sq hτpos.le]; exact hτpos.ne')).ofReal_comp
  intro i; simp only [unitSpinor_def, ← Complex.ofReal_inv, Pi.smul_apply, smul_eq_mul]
  refine (hinv.fun_mul (hη i)).congr_deriv ?_; rw [hD0, Real.sqrt_sq hτpos.le, ht0]
  simp only [unitSpinorDeriv_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]; field_simp [Complex.ofReal_ne_zero.mpr hτpos.ne']
/-- First-order derivative of the output Bloch vector `S_out(δ)` at `δ = 0`. -/
theorem hasDerivAt_blochVec_of_leftInvisible {tLR : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {tLR' : Matrix
    (Fin 2) (Fin 2) ℂ} (htLR : HasMatrixDerivAt tLR tLR' 0) {χ₀ : Fin 2 → ℂ} (hχ₀ :
    (star χ₀ ⬝ᵥ χ₀).re = 1) {τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) (ht0 : tLR 0 *ᵥ χ₀ = τ₀ • χ₀) (μ : Fin 3) :
    HasDerivAt (fun δ ↦ blochVec (tLR δ *ᵥ χ₀) μ) (blochVecDeriv χ₀ τ₀ (tLR' *ᵥ χ₀) μ) 0 := by
  have hη := fun j ↦ hasMatrixDerivAt_mulVec htLR χ₀ j
  have hD0 : (star (tLR 0 *ᵥ χ₀) ⬝ᵥ (tLR 0 *ᵥ χ₀)).re = ‖τ₀‖ ^ 2 := ht0 ▸ smul_unit_dot_re χ₀ hχ₀ τ₀
  have hτpos := norm_pos_iff.mpr hτ₀
  have hre_smul (z : C2) : (star (τ₀ • χ₀) ⬝ᵥ z).re = ‖τ₀‖ ^ 2 * (star χ₀ ⬝ᵥ (τ₀⁻¹ • z)).re := by
    rw [dotProduct_smul, smul_eq_mul, ← Complex.re_ofReal_mul, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, mul_comm τ₀ _, ← Complex.star_def, star_smul, smul_dotProduct,
      smul_eq_mul, mul_assoc (star τ₀), mul_inv_cancel_left₀ hτ₀]
  suffices hgen : ∀ κ : SpinAxis, HasDerivAt
      (fun δ ↦ (star (tLR δ *ᵥ χ₀) ⬝ᵥ (pauliMat κ *ᵥ (tLR δ *ᵥ χ₀))).re /
        (star (tLR δ *ᵥ χ₀) ⬝ᵥ (tLR δ *ᵥ χ₀)).re)
        (2 * (star χ₀ ⬝ᵥ (pauliMat κ *ᵥ (τ₀⁻¹ • (tLR' *ᵥ χ₀) -
          (star χ₀ ⬝ᵥ (τ₀⁻¹ • (tLR' *ᵥ χ₀))) • χ₀))).re) 0 by
    simp_rw [blochVec_apply]; rw [blochVecDeriv_def]
    fin_cases μ <;> [exact hgen .x; exact hgen .y; exact hgen .z]
  intro κ; have hH : (pauliMat κ).IsHermitian := pauliMat_conjTranspose κ
  have him : (star χ₀ ⬝ᵥ (pauliMat κ *ᵥ χ₀)).im = 0 := Complex.conj_eq_iff_im.mp
    (by rw [← Complex.star_def]; exact hH.star_dotProduct_mulVec_comm χ₀ χ₀)
  refine ((hasDerivAt_herm_re (pauliMat κ) hH hη).fun_div (hasDerivAt_dot_re hη)
    (by rw [hD0]; positivity)).congr_deriv ?_
  rw [hD0, ht0, Matrix.mulVec_smul, hre_smul, hre_smul, hre_smul, inv_smul_smul₀ hτ₀,
    ← Matrix.mulVec_smul]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, him, mul_zero, sub_zero]; field_simp [hτpos.ne']
private theorem star_dotProduct_eq_one_of_re {χ₀ : C2} (hχ₀ : (star χ₀ ⬝ᵥ χ₀).re = 1) : star χ₀ ⬝ᵥ
    χ₀ = 1 :=
  Complex.ext (by simpa using hχ₀) (by simp [dotProduct, Fin.sum_univ_two, Complex.mul_im]; ring)
/-- Exact Pythagorean identity `‖∂_δ S_out‖² = 4 ‖w‖²` where `w = τ₀⁻¹ η' - ⟨χ₀ | τ₀⁻¹ η'⟩ χ₀`. -/
theorem blochVecDeriv_dot_self {χ₀ : Fin 2 → ℂ} (hχ₀ : (star χ₀ ⬝ᵥ χ₀).re = 1) (τ₀ : ℂ)
    (η' : Fin 2 → ℂ) :
    let w := τ₀⁻¹ • η' - (star χ₀ ⬝ᵥ (τ₀⁻¹ • η')) • χ₀
    blochVecDeriv χ₀ τ₀ η' ⬝ᵥ blochVecDeriv χ₀ τ₀ η' = 4 * (star w ⬝ᵥ w).re := by
  intro w; have hw_orth : star χ₀ ⬝ᵥ w = 0 := by
    dsimp [w]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      star_dotProduct_eq_one_of_re hχ₀, mul_one, sub_self]
  have hpauli (u v : C2) : (star u ⬝ᵥ (pauliMat .x *ᵥ v)).re ^ 2 +
      (star u ⬝ᵥ (pauliMat .y *ᵥ v)).re ^ 2 + (star u ⬝ᵥ (pauliMat .z *ᵥ v)).re ^ 2 =
      (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re - (star u ⬝ᵥ v).im ^ 2 := by
    rw [pauliMat_x, pauliMat_y, pauliMat_z]; simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [dotProduct, Fin.sum_univ_three]; simp only [blochVecDeriv_def]
  have hp := hpauli χ₀ w; rw [hχ₀, one_mul, hw_orth, Complex.zero_im] at hp
  dsimp [w] at hp ⊢; linear_combination 4 * hp
/-- First-order sensitivity `blochVecDeriv χ₀ τ₀ η' ≠ 0` iff `η'` is not collinear with `χ₀`. -/
theorem blochVecDeriv_ne_zero_iff {χ₀ : Fin 2 → ℂ} (hχ₀ : (star χ₀ ⬝ᵥ χ₀).re = 1) {τ₀ : ℂ}
    (hτ₀ : τ₀ ≠ 0) (η' : Fin 2 → ℂ) : blochVecDeriv χ₀ τ₀ η' ≠ 0 ↔ ¬∃ c : ℂ, η' = c • χ₀ := by
  let w := τ₀⁻¹ • η' - (star χ₀ ⬝ᵥ (τ₀⁻¹ • η')) • χ₀
  have hdot : blochVecDeriv χ₀ τ₀ η' ⬝ᵥ blochVecDeriv χ₀ τ₀ η' = 4 * (star w ⬝ᵥ w).re :=
    blochVecDeriv_dot_self hχ₀ τ₀ η'; have hw0 : w = 0 ↔ ∃ c : ℂ, η' = c • χ₀ :=
    ⟨fun hw ↦ ⟨τ₀ * (star χ₀ ⬝ᵥ (τ₀⁻¹ • η')), by
      rw [← smul_smul, ← sub_eq_zero.mp hw, smul_smul, mul_inv_cancel₀ hτ₀, one_smul]⟩,
    fun ⟨c, hc⟩ ↦ by dsimp [w]; rw [hc, smul_smul, dotProduct_smul, smul_eq_mul,
      star_dotProduct_eq_one_of_re hχ₀, mul_one, sub_self]⟩
  refine ⟨fun hne ⟨c, hc⟩ ↦ ?_, fun hnot h0 ↦ ?_⟩
  · rw [hw0.mpr ⟨c, hc⟩, star_zero, zero_dotProduct, Complex.zero_re, mul_zero,
      dotProduct, Fin.sum_univ_three] at hdot
    have hm := fun μ : Fin 3 ↦ mul_self_nonneg (blochVecDeriv χ₀ τ₀ η' μ)
    exact hne (funext fun μ ↦ by fin_cases μ <;> dsimp <;> nlinarith [hm 0, hm 1, hm 2])
  · rw [h0, zero_dotProduct] at hdot; exact hnot (hw0.mp <| by_contra fun hne ↦ by
      linarith [(star_dotProduct_self_re_pos_iff w).mpr hne])
/-- Abelian contrast: for `μ = ν`, `[V, σ_μ] = 0`, `S[t_{L→R} χ₀] = S[χ₀]` on eigenstates. -/
theorem abelian_tLR_blochVec_eq {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0) (μ : SpinAxis)
    (θ : ℂ) {t₂ : ℂ} (ht₂ : t₂ ≠ 0) (φ : ℂ) {w : ℂ} (hw : w ≠ 0) {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : Commute V (pauliMat μ)) (s : Bool) {χ₀ : Fin 2 → ℂ} (heig : pauliMat μ *ᵥ χ₀ =
    ((spinSign s : ℝ) : ℂ) • χ₀) (h22 : IsUnit (modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ μ φ
    w V))) :
    let ℳ := spinfulModalTransfer N E t₁ μ θ t₂ μ φ w V
    ∃ c : ℂ, c ≠ 0 ∧ tLR ℳ *ᵥ χ₀ = c • χ₀ ∧ blochVec (tLR ℳ *ᵥ χ₀) = blochVec χ₀ := by
  intro ℳ; obtain ⟨δp, qp, hδp, _, hδp_sq, hqp, _⟩ := exists_consistent_sqrt_data
    (abelianCoeffA_ne_zero ht₁ θ true) (abelianCoeffB_ne_zero ht₂ φ true)
  obtain ⟨δm, qm, hδm, _, hδm_sq, hqm, _⟩ := exists_consistent_sqrt_data
    (abelianCoeffA_ne_zero ht₁ θ false) (abelianCoeffB_ne_zero ht₂ φ false)
  have hFne := (spinfulModalTransfer_abelian_block₂₂_iff hN E ht₁ μ θ t₂ φ hw hcomm hδp
    hδp_sq hqp hδm hδm_sq hqm).2.2.mp h22
  obtain ⟨_, htLR⟩ := spinfulModalTransfer_abelian_rL_tLR_eq hN E ht₁ μ θ t₂ φ hw hcomm hδp
    hδp_sq hqp hδm hδm_sq hqm hFne.1 hFne.2
  have hU_mul := spinDiagUnitary_mul_conjTranspose μ; set y := (spinDiagUnitary μ)ᴴ *ᵥ χ₀
  have hD_eig : diagonal ![(1 : ℂ), -1] *ᵥ y = ((spinSign s : ℝ) : ℂ) • y := by
    dsimp only [y]; rw [← spinDiagUnitary_conj_pauliMat μ, Matrix.mulVec_mulVec,
      Matrix.mul_assoc ((spinDiagUnitary μ)ᴴ * pauliMat μ) (spinDiagUnitary μ) _, hU_mul,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  have hy_other : (if s then y 1 else y 0) = 0 := by
    cases s <;> [have h := congrFun hD_eig 0; have h := congrFun hD_eig 1] <;>
      simp [Matrix.mulVec_diagonal] at h ⊢ <;> [linear_combination h / 2; linear_combination -h / 2]
  set cp := 2 * δp ^ (N - 1) / abelianFMinus N E (spinSectorVal μ V true) qp w
  set cm := 2 * δm ^ (N - 1) / abelianFMinus N E (spinSectorVal μ V false) qm w
  have hres : tLR ℳ *ᵥ χ₀ = (if s then cp else cm) • χ₀ := by
    dsimp only [ℳ]; rw [htLR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show diagonal ![cp, cm] *ᵥ y = (if s then cp else cm) • y from by
        ext i; fin_cases i <;> cases s <;> simp_all [Matrix.mulVec_diagonal],
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
  have hc0 : (if s then cp else cm) ≠ 0 := by
    cases s <;> exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (by assumption)))
      (by first | exact hFne.2 | exact hFne.1)
  exact ⟨_, hc0, hres, by rw [hres, blochVec_smul hc0]⟩
/-- When `blochVec (tLR(δ) χ₀) = blochVec χ₀` identically, `blochVecDeriv` vanishes. -/
theorem abelian_blochVecDeriv_eq_zero {tLR : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {tLR' : Matrix (Fin 2)
    (Fin 2) ℂ} (htLR : HasMatrixDerivAt tLR tLR' 0) {χ₀ : Fin 2 → ℂ} (hχ₀ : (star χ₀ ⬝ᵥ χ₀).re = 1)
    {τ₀ : ℂ} (hτ₀ : τ₀ ≠ 0) (ht0 : tLR 0 *ᵥ χ₀ = τ₀ • χ₀) (hconst : ∀ δ : ℝ, blochVec (tLR δ *ᵥ χ₀)
    = blochVec χ₀) : blochVecDeriv χ₀ τ₀ (tLR' *ᵥ χ₀) = 0 := by
  ext μ; exact (hasDerivAt_blochVec_of_leftInvisible htLR hχ₀ hτ₀ ht0 μ).unique
    (by simp_rw [hconst]; exact hasDerivAt_const 0 (blochVec χ₀ μ))
/-- Explicit derivative of the `k`-th power `A(δ)^k` at `x`. -/
noncomputable def matPowDeriv {n : Type*} [Fintype n] [DecidableEq n] (A A' : Matrix n n ℂ)
    (k : ℕ) : Matrix n n ℂ := Nat.rec 0 (fun j rec ↦ rec * A + A ^ j * A') k
/-- Definitional unfolding lemma for `matPowDeriv`. -/
theorem matPowDeriv_def {n : Type*} [Fintype n] [DecidableEq n] (A A' : Matrix n n ℂ) (k : ℕ) :
    matPowDeriv A A' k = Nat.rec 0 (fun j rec ↦ rec * A + A ^ j * A') k := by
  unfold matPowDeriv; rfl
private theorem matPowDeriv_zero {n : Type*} [Fintype n] [DecidableEq n] (A A' : Matrix n n ℂ) :
    matPowDeriv A A' 0 = 0 := rfl
private theorem hasMatrixDerivAt_pow {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℂ}
    {A' : Matrix n n ℂ} {x : ℝ} (hA : HasMatrixDerivAt A A' x) (k : ℕ) : HasMatrixDerivAt
    (fun δ ↦ A δ ^ k) (matPowDeriv (A x) A' k) x := by
  induction k with
  | zero => simp [matPowDeriv_zero, hasMatrixDerivAt_const]
  | succ j ih => simp_rw [pow_succ, matPowDeriv]; exact hasMatrixDerivAt_mul ih hA
private theorem hasMatrixDerivAt_fin2_inv {M : ℝ → M2} {M' : M2} {x : ℝ} (hM : HasMatrixDerivAt M M'
    x) (hunit : IsUnit (M x)) : HasMatrixDerivAt (fun δ ↦ (M δ)⁻¹) (-((M x)⁻¹ * M' * (M x)⁻¹))
    x := by
  have hdet0 : (M x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hdet : HasDerivAt (fun δ ↦ (M δ).det)
      (M' 0 0 * M x 1 1 + M x 0 0 * M' 1 1 - (M' 0 1 * M x 1 0 + M x 0 1 * M' 1 0)) x := by
    simp only [Matrix.det_fin_two]
    exact ((hM 0 0).fun_mul (hM 1 1)).fun_sub ((hM 0 1).fun_mul (hM 1 0))
  have hadj : HasMatrixDerivAt (fun δ ↦ (M δ).adjugate) M'.adjugate x := fun i j ↦ by
    simp_rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [hM _ _, (hM _ _).fun_neg]
  simp_rw [HasMatrixDerivAt_def, Matrix.inv_def, Ring.inverse_eq_inv']
  intro i j; refine ((hdet.fun_inv hdet0).fun_mul (hadj i j)).congr_deriv ?_
  simp only [Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] at hdet0 ⊢
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hdet0] <;> ring
private theorem hasMatrixDerivAt_modalBlocks {F : ℝ → M4} {F' : M4} {x : ℝ} (hF : HasMatrixDerivAt F
    F' x) : HasMatrixDerivAt (fun δ ↦ modalBlock₁₁ (F δ)) (modalBlock₁₁ F') x ∧ HasMatrixDerivAt
    (fun δ ↦ modalBlock₁₂ (F δ)) (modalBlock₁₂ F') x ∧ HasMatrixDerivAt (fun δ ↦ modalBlock₂₁ (F δ))
    (modalBlock₂₁ F') x ∧ HasMatrixDerivAt (fun δ ↦ modalBlock₂₂ (F δ)) (modalBlock₂₂ F') x := by
  simp_rw [HasMatrixDerivAt_def, modalBlock₁₁_def, modalBlock₁₂_def, modalBlock₂₁_def,
    modalBlock₂₂_def]
  exact ⟨fun i j ↦ hF _ _, fun i j ↦ hF _ _, fun i j ↦ hF _ _, fun i j ↦ hF _ _⟩
/-- Differentiability of `ℳ(δ)`, `r_L(δ)`, `t_{L→R}(δ)` at `δ = 0` for `V(δ) = V₀ + δ W`. -/
theorem hasMatrixDerivAt_spinfulModalTransfer_linear (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ w : ℂ) (V₀ W : Matrix (Fin 2) (Fin 2) ℂ) :
    let T₁₀ := leftLeadTransfer E t₁ μ θ w V₀
    let T₀ := oneSiteTransfer E t₁ μ θ t₂ ν φ V₀
    let TN₀ := rightLeadTransfer E t₂ ν φ w V₀
    let T₁' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks (-((hopL t₁ μ θ)⁻¹ * W)) 0 0 0
    let T' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks (-((hopL t₁ μ θ)⁻¹ * W)) 0 0 0
    let TN' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks (-(w⁻¹ • W)) 0 0 0
    let M' := (TN' * T₀ ^ (N - 2) + TN₀ * matPowDeriv T₀ T' (N - 2)) * T₁₀ + TN₀ * T₀ ^ (N - 2) *
      T₁'
    let ℳ' := modalBasisQInv (Fin 2) * M' * modalBasisQ (Fin 2)
    HasMatrixDerivAt (fun δ ↦ spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V₀ + (δ : ℂ) • W)) ℳ' 0 ∧
      (IsUnit (modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V₀)) →
        let ℳ0 := spinfulModalTransfer N E t₁ μ θ t₂ ν φ w V₀
        HasMatrixDerivAt (fun δ ↦ rL (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V₀ + (δ : ℂ) • W)))
          (-(-((modalBlock₂₂ ℳ0)⁻¹ * modalBlock₂₂ ℳ' * (modalBlock₂₂ ℳ0)⁻¹) * modalBlock₂₁ ℳ0 +
          (modalBlock₂₂ ℳ0)⁻¹ * modalBlock₂₁ ℳ')) 0 ∧ HasMatrixDerivAt (fun δ ↦ tLR
          (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V₀ + (δ : ℂ) • W))) (modalBlock₁₁ ℳ' -
          (modalBlock₁₂ ℳ' * (modalBlock₂₂ ℳ0)⁻¹ + modalBlock₁₂ ℳ0 * (-((modalBlock₂₂ ℳ0)⁻¹ *
          modalBlock₂₂ ℳ' * (modalBlock₂₂ ℳ0)⁻¹))) * modalBlock₂₁ ℳ0 - modalBlock₁₂ ℳ0 *
          (modalBlock₂₂ ℳ0)⁻¹ * modalBlock₂₁ ℳ') 0) := by
  intro T₁₀ T₀ TN₀ T₁' T' TN' M' ℳ'; let V : ℝ → M2 := fun δ ↦ V₀ + (δ : ℂ) • W
  have hsub : HasMatrixDerivAt (fun δ ↦ E • (1 : M2) - V δ) (-W) 0 := fun i j ↦ by
    simpa [V] using (hasDerivAt_const 0 _).fun_sub
      ((hasDerivAt_const 0 (V₀ i j)).fun_add ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _))
  have hLh : HasMatrixDerivAt (fun δ ↦ (hopL t₁ μ θ)⁻¹ * (E • (1 : M2) - V δ))
      (-((hopL t₁ μ θ)⁻¹ * W)) 0 := by
    simpa [Matrix.mul_neg] using
      hasMatrixDerivAt_mul (hasMatrixDerivAt_const (hopL t₁ μ θ)⁻¹ 0) hsub
  have hT₁ : HasMatrixDerivAt (fun δ ↦ leftLeadTransfer E t₁ μ θ w (V δ)) T₁' 0 := by
    simp_rw [leftLeadTransfer_def]; exact hasMatrixDerivAt_topLeft hLh
  have hT : HasMatrixDerivAt (fun δ ↦ oneSiteTransfer E t₁ μ θ t₂ ν φ (V δ)) T' 0 := by
    simp_rw [oneSiteTransfer_eq]; exact hasMatrixDerivAt_topLeft hLh
  have hTN : HasMatrixDerivAt (fun δ ↦ rightLeadTransfer E t₂ ν φ w (V δ)) TN' 0 := by
    simp_rw [rightLeadTransfer_def]; exact hasMatrixDerivAt_topLeft fun i j ↦ by
      simpa [smul_neg, smul_eq_mul] using (hsub i j).const_mul w⁻¹
  have hTpow : HasMatrixDerivAt (fun δ ↦ oneSiteTransfer E t₁ μ θ t₂ ν φ (V δ) ^ (N - 2))
      (matPowDeriv T₀ T' (N - 2)) 0 := by simpa [T₀, V] using hasMatrixDerivAt_pow hT (N - 2)
  have hM : HasMatrixDerivAt (fun δ ↦ spinfulTransportTransfer N E t₁ μ θ t₂ ν φ w (V δ)) M' 0 := by
    simp_rw [spinfulTransportTransfer_def]
    simpa [T₁₀, T₀, TN₀, M', V] using hasMatrixDerivAt_mul (hasMatrixDerivAt_mul hTN hTpow) hT₁
  have hℳ : HasMatrixDerivAt (fun δ ↦ spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V δ)) ℳ' 0 := by
    simp_rw [spinfulModalTransfer_def, modalTransfer_def]; simpa [ℳ'] using hasMatrixDerivAt_mul
      (hasMatrixDerivAt_mul (hasMatrixDerivAt_const _ 0) hM) (hasMatrixDerivAt_const _ 0)
  refine ⟨hℳ, fun h22 ↦ ?_⟩; intro ℳ0
  obtain ⟨hb11, hb12, hb21, hb22⟩ := hasMatrixDerivAt_modalBlocks hℳ
  have hF0 : spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V 0) = ℳ0 := by simp [V, ℳ0]
  have hinv22 := hasMatrixDerivAt_fin2_inv hb22 (hF0 ▸ h22)
  exact ⟨fun i j ↦ by simpa [rL_def, hF0, V] using ((hasMatrixDerivAt_mul hinv22 hb21) i j).fun_neg,
    fun i j ↦ by simpa [tLR_def, hF0, V, Matrix.add_apply, sub_add_eq_sub_sub] using
      (hb11 i j).fun_sub ((hasMatrixDerivAt_mul (hasMatrixDerivAt_mul hb12 hinv22) hb21) i j)⟩
end PolarimetricReadout

/-! ### Section V.c & Non-vacuity: Threshold readout and joint concrete witnesses -/
section ThresholdAndWitnesses
/-- Abelian `.z`-`.z` Zeeman shifts displace lasing frequencies by `± B_z` at fixed threshold. -/
theorem abelian_zeeman_frequency_and_threshold_contrast {N : ℕ} (hN : 2 ≤ N) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) {V₀ : Matrix (Fin 2) (Fin 2) ℂ} (hcomm : Commute V₀ (pauliMat
    .z)) (Γ : ℂ) (s : Bool) {δs qs E0 : ℂ} (hδs : δs ≠ 0) (hδs_sq : δs ^ 2 = abelianCoeffB t₂ φ s /
    abelianCoeffA t₁ θ s) (hqs : qs = abelianCoeffA t₁ θ s * δs) (hpole : abelianFMinus N E0
    (spinSectorVal .z (V₀ + pumpedOnsite Γ 0) s) qs w = 0) (Bz g : ℝ) :
    let E_pole := E0 + ((spinSign s : ℝ) : ℂ) * (Bz : ℂ) + I * (g : ℂ)
    (modalBlock₂₂ (spinfulModalTransfer N E_pole t₁ .z θ t₂ .z φ w (V₀ + zeemanPumpedOnsite Γ
      (g : ℂ) (Bz : ℂ)))).det = 0 ∧ E_pole.re = E0.re + spinSign s * Bz ∧ E_pole.im = E0.im + g ∧
      (E_pole.im = 0 ↔ g = -E0.im) := by
  intro E_pole
  have ht₂ : t₂ ≠ 0 := fun h ↦ hδs (by subst h; simpa [abelianCoeffB_def] using hδs_sq)
  obtain ⟨δo, qo, hδo, _, hδo_sq, hqo, _⟩ := exists_consistent_sqrt_data
    (abelianCoeffA_ne_zero ht₁ θ (!s)) (abelianCoeffB_ne_zero ht₂ φ (!s))
  have hshift : E_pole - ((spinSign s : ℝ) : ℂ) * (Bz : ℂ) - I * (g : ℂ) = E0 := by ring
  have hdet0 : (modalBlock₂₂ (spinfulModalTransfer N E_pole t₁ .z θ t₂ .z φ w
      (V₀ + zeemanPumpedOnsite Γ (g : ℂ) (Bz : ℂ)))).det = 0 := by
    cases s
    · exact (abelian_zeemanPumped_pole_iff hN E_pole ht₁ θ t₂ φ hw hcomm Γ (g : ℂ) (Bz : ℂ)
        hδo hδo_sq hqo hδs hδs_sq hqs).mpr (Or.inr (by rwa [hshift]))
    · exact (abelian_zeemanPumped_pole_iff hN E_pole ht₁ θ t₂ φ hw hcomm Γ (g : ℂ) (Bz : ℂ)
        hδs hδs_sq hqs hδo hδo_sq hqo).mpr (Or.inl (by rwa [hshift]))
  have him := abelian_zeeman_im_and_threshold_invariant E0 s Bz g
  exact ⟨hdet0, by dsimp [E_pole]; simp [← Complex.ofReal_mul], him.1, him.2⟩
/-- Linear threshold-gain sensitivity `δ g_th = (∂ g_★ / ∂ B_z)|_{B₀} δ B_z`
(`eq:sensing_threshold_response`) for any differentiable pole branch `E_pole(B)`. -/
theorem hasDerivAt_thresholdGain_of_pole {E_pole : ℝ → ℂ} {E' : ℂ} {B₀ : ℝ} (hE : HasDerivAt E_pole
    E' B₀) :
    let g_th : ℝ → ℝ := fun B ↦ -(E_pole B).im
    (∀ B, (E_pole B + I * (g_th B : ℂ)).im = 0) ∧ HasDerivAt g_th (-E'.im) B₀ :=
  ⟨fun B ↦ by simp, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt B₀ hE).neg⟩
private theorem spinfulTransportTransfer_N2_E0_wn1 (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) (V : M2) :
    let M := spinfulTransportTransfer 2 0 t₁ μ θ t₂ ν φ (-1) V
    M.toBlocks₁₁ = hopR t₂ ν φ - V * (hopL t₁ μ θ)⁻¹ * V ∧ M.toBlocks₁₂ = V * (hopL t₁ μ θ)⁻¹ ∧
      M.toBlocks₂₁ = -((hopL t₁ μ θ)⁻¹ * V) ∧ M.toBlocks₂₂ = (hopL t₁ μ θ)⁻¹ := by
  intro M; rw [show M = fromBlocks V (hopR t₂ ν φ) 1 0 * fromBlocks (-((hopL t₁ μ θ)⁻¹ * V))
    (hopL t₁ μ θ)⁻¹ 1 0 by simp [M, spinfulTransportTransfer_def, rightLeadTransfer_def,
      leftLeadTransfer_def, show (-1 : ℂ)⁻¹ = -1 by norm_num, sub_eq_add_neg],
    fromBlocks_multiply]; simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm]
private theorem two_smul_modalBlocks (M : M4) : (2 : ℂ) • modalBlock₁₂ (modalTransfer M) = -I •
    M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ + I • M.toBlocks₂₂ ∧ (2 : ℂ) • modalBlock₂₁
    (modalTransfer M) = I • M.toBlocks₁₁ + M.toBlocks₁₂ + M.toBlocks₂₁ - I • M.toBlocks₂₂ ∧ (2 : ℂ)
    • modalBlock₂₂ (modalTransfer M) = M.toBlocks₁₁ + M.toBlocks₂₂ + I • M.toBlocks₁₂ - I •
    M.toBlocks₂₁ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [modalBlock₁₂_modalTransfer, modalBlock₂₁_modalTransfer,
    modalBlock₂₂_modalTransfer, smul_smul] <;> norm_num
/-- Non-Abelian joint witness (`N = 2`, `μ = .y`, `ν = .x`, `θ = π/4`, `φ = π/3`):
invertible `ℳ₂₂`, `r_L(B) = σ_x r_R(B̃)^T σ_x†`, `R_L ≠ R_R` (`A_refl ≠ 0`), `‖S[u]‖² = 1`. -/
theorem sensing_joint_nonvacuity_witness :
    let B : Fin 3 → ℂ := ![1 / 2, 1 / 3, 1 / 4]; let B_ref := reflectPerp .y .x B
    let ℳ := spinfulModalTransfer 2 0 1 .y ((Real.pi / 4 : ℝ) : ℂ) (1 / 2) .x ((Real.pi / 3 : ℝ) :
      ℂ) (-1) (onsiteMatrix 0 B)
    let ℳ_ref := spinfulModalTransfer 2 0 1 .y ((Real.pi / 4 : ℝ) : ℂ) (1 / 2) .x ((Real.pi / 3 :
      ℝ) : ℂ) (-1) (onsiteMatrix 0 B_ref)
    let u : Fin 2 → ℂ := ![1, 0]
    (SpinAxis.y ≠ SpinAxis.x ∧ ¬Commute (gaugeMatrix .y ((Real.pi / 4 : ℝ) : ℂ)) (gaugeMatrix .x
      ((Real.pi / 3 : ℝ) : ℂ))) ∧ IsUnit (modalBlock₂₂ ℳ) ∧ IsUnit (modalBlock₂₂ ℳ_ref) ∧ rL ℳ =
      pauliMat .x * (rR ℳ_ref)ᵀ * (pauliMat .x)ᴴ ∧ (unpolarizedReflectance (rL ℳ) ≠
      unpolarizedReflectance (rR ℳ) ∧ directionalContrast (unpolarizedReflectance (rL ℳ))
      (unpolarizedReflectance (rR ℳ)) ≠ 0) ∧ blochVec u ⬝ᵥ blochVec u = 1 := by
  intro B B_ref ℳ ℳ_ref u
  let θ : ℂ := ((Real.pi / 4 : ℝ) : ℂ); let φ : ℂ := ((Real.pi / 3 : ℝ) : ℂ)
  have hnc := And.intro (by decide : SpinAxis.y ≠ .x)
    (not_commute_of_ne_axis (θ := θ) (φ := φ) (by decide : SpinAxis.y ≠ .x)
      (by rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
        Complex.ofReal_ne_zero, Real.sin_pi_div_four, Real.sin_pi_div_three]; positivity))
  have hm : rL ℳ = pauliMat .x * (rR ℳ_ref)ᵀ * (pauliMat .x)ᴴ := by
    simpa only [ℳ, ℳ_ref, B_ref, reflectPerp_y_x] using rL_eq_pauliX_conj_rR_reflectZ_transpose
      (N := 2) (by omega) 0 one_ne_zero _ (1 / 2) _ (w := -1) (by norm_num) 0 B
  have hu_bloch : blochVec u ⬝ᵥ blochVec u = 1 :=
    blochVec_dot_self fun h0 ↦ one_ne_zero (congrFun h0 0)
  set s2 : ℝ := Real.sqrt 2; set s3 : ℝ := Real.sqrt 3
  have hs23 : s2 ^ 2 = 2 ∧ s3 ^ 2 = 3 := ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have hs2_sq : (↑s2 : ℂ) ^ 2 = 2 := by exact_mod_cast hs23.1
  let L := hopL 1 .y θ; let V := onsiteMatrix 0 B; have hL_mem : L ∈ unitaryGroup (Fin 2) ℂ := by
    simpa [L, θ, hopL_eq] using gaugeMatrix_mem_unitaryGroup .y (Real.pi / 4)
  have hL_eq : L = (↑s2 / 2 : ℂ) • !![1, 1; -1, 1] := by
    simp only [L, θ, hopL_eq, one_smul, gaugeMatrix_eq_cos_add_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, pauliMat_y]
    ext i j; fin_cases i <;> fin_cases j <;> simp [s2] <;> ring_nf <;> simp [I_sq] <;> ring
  have hLinv_eq : (hopL 1 .y θ)⁻¹ = (↑s2 / 2 : ℂ) • !![1, -1; 1, 1] := by
    change L⁻¹ = _; rw [Matrix.inv_eq_right_inv (unitary_mul_conjTranspose hL_mem), hL_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hR_eq : hopR (1 / 2) .x φ = !![(1 / 4 : ℂ), I * ↑s3 / 4; I * ↑s3 / 4, 1 / 4] := by
    simp only [φ, hopR_eq, gaugeMatrix_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three, pauliMat_x]
    ext i j; fin_cases i <;> fin_cases j <;> simp [s3] <;> ring
  have hV_eq : V = !![(1 / 4 : ℂ), 1 / 2 - I / 3; 1 / 2 + I / 3, -1 / 4] := by
    dsimp [V]; rw [onsiteMatrix_apply, pauliVec_eq_matrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B] <;> ring
  obtain ⟨hm11, hm12, hm21, hm22⟩ := spinfulTransportTransfer_N2_E0_wn1 1 .y θ (1 / 2) .x φ V
  obtain ⟨h2m12, h2m21, h2m22⟩ := (spinfulModalTransfer_def ..).symm ▸
    two_smul_modalBlocks (spinfulTransportTransfer 2 0 1 .y θ (1 / 2) .x φ (-1) V)
  let A := ((2 : ℂ) • L) * modalBlock₂₂ ℳ; let BL := ((2 : ℂ) • L) * modalBlock₂₁ ℳ
  let B2 := (2 : ℂ) • modalBlock₁₂ ℳ
  have hA_eq : A = !![(↑s2 : ℂ) / 8 + 8 / 9 + I * ↑s2 * ↑s3 / 8 + I,
      ↑s2 / 8 + 17 / 48 + I * ↑s2 * ↑s3 / 8 + I / 3; -(17 / 48) - ↑s2 / 8 + I * ↑s2 * ↑s3 / 8 +
      I / 3, ↑s2 / 8 + 8 / 9 - I - I * ↑s2 * ↑s3 / 8] := by
    dsimp [A]; rw [Matrix.smul_mul, ← Matrix.mul_smul, h2m22, hm11, hm12, hm21, hm22, hLinv_eq,
      hL_eq, hR_eq, hV_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq, hs2_sq] <;> ring
  have hBL_eq : BL = !![-((↑s2 : ℂ) * ↑s3 / 8) - 10 * I / 9 + I * ↑s2 / 8, -(5 / 6) -
      ↑s2 * ↑s3 / 8 - 5 * I / 16 + I * ↑s2 / 8; -(5 / 6) - ↑s2 * ↑s3 / 8 - I * ↑s2 / 8 +
      5 * I / 16, ↑s2 * ↑s3 / 8 - 10 * I / 9 + I * ↑s2 / 8] := by
    dsimp [BL]; rw [Matrix.smul_mul, ← Matrix.mul_smul, h2m21, hm11, hm12, hm21, hm22, hLinv_eq,
      hL_eq, hR_eq, hV_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq, hs2_sq] <;> ring
  have hB2_eq : B2 = !![7 * (↑s2 : ℂ) / 12 - I / 4 + 205 * ↑s2 * I / 288, -(↑s2 / 12) +
      ↑s3 / 4 - 115 * ↑s2 * I / 288; -(↑s2 / 12) + ↑s3 / 4 + 115 * ↑s2 * I / 288,
      -(7 * ↑s2 / 12) - I / 4 + 205 * ↑s2 * I / 288] := by
    dsimp [B2]; rw [h2m12, hm11, hm12, hm21, hm22, hLinv_eq, hR_eq, hV_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq] <;> ring
  let detA : ℝ := 179 * s2 / 576 + s2 * s3 / 3 + 47209 / 20736
  have hdetA_pos : 0 < detA := by dsimp [detA, s2, s3]; positivity
  have hdetA : A.det = ↑detA := by
    rw [hA_eq, det_fin_two]; simp only [detA, of_apply, cons_val_zero, cons_val_one]; push_cast
    ring_nf; simp [I_sq, hs2_sq, show (↑s3 : ℂ) ^ 2 = 3 by exact_mod_cast hs23.2]; ring
  have h2L_inv : ((1 / 2 : ℂ) • Lᴴ) * ((2 : ℂ) • L) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, unitary_conjTranspose_mul hL_mem]; norm_num
  have hM22_eq : modalBlock₂₂ ℳ = ((1 / 2 : ℂ) • Lᴴ) * A := by
    rw [← Matrix.mul_assoc, h2L_inv, Matrix.one_mul]
  have h22 : IsUnit (modalBlock₂₂ ℳ) :=
    hM22_eq ▸ (_root_.isUnit_iff_exists_inv.mpr ⟨_, h2L_inv⟩).mul ((isUnit_iff_isUnit_det _).mpr <|
      by rw [hdetA, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]; exact hdetA_pos.ne')
  have hM22_inv : (modalBlock₂₂ ℳ)⁻¹ = A⁻¹ * ((2 : ℂ) • L) := by
    rw [hM22_eq, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h2L_inv]
  have hAinv : A⁻¹ = (↑detA : ℂ)⁻¹ • A.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hdetA]
  have hRL_sc : unpolarizedReflectance (rL ℳ) =
      Complex.normSq ((↑detA : ℂ)⁻¹) * unpolarizedReflectance (A.adjugate * BL) := by
    rw [show rL ℳ = -(A⁻¹ * BL) from by rw [rL_def, hM22_inv, Matrix.mul_assoc], hAinv,
      Matrix.smul_mul, ← neg_smul, unpolarizedReflectance_smul, Complex.normSq_neg]
  have hRR_sc : unpolarizedReflectance (rR ℳ) =
      Complex.normSq ((↑detA : ℂ)⁻¹) * unpolarizedReflectance (B2 * A.adjugate) := by
    rw [show rR ℳ = B2 * A⁻¹ * L from by rw [rR_def, hM22_inv]; simp only [B2, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc], unpolarizedReflectance_mul_unitary hL_mem, hAinv,
      Matrix.mul_smul, unpolarizedReflectance_smul]
  have hRL_gt : unpolarizedReflectance (rR ℳ) < unpolarizedReflectance (rL ℳ) := by
    have hP_diff : unpolarizedReflectance (A.adjugate * BL) - unpolarizedReflectance
        (B2 * A.adjugate) = (1 / 2 : ℝ) * (179 * s3 / 576 + 1 + 47209 * (s2 * s3) / 41472) := by
      have hpow : s2 ^ 3 = 2 * s2 ∧ s2 ^ 4 = 4 ∧ s3 ^ 3 = 3 * s3 ∧ s3 ^ 4 = 9 :=
        ⟨by linear_combination s2 * hs23.1, by linear_combination (s2 ^ 2 + 2) * hs23.1,
          by linear_combination s3 * hs23.2, by linear_combination (s3 ^ 2 + 3) * hs23.2⟩
      rw [unpolarizedReflectance_eq_sum_normSq, unpolarizedReflectance_eq_sum_normSq, ← mul_sub]
      congr 1; rw [hA_eq, hBL_eq, hB2_eq, adjugate_fin_two]
      simp [Fin.sum_univ_two, Matrix.mul_apply, Complex.normSq_apply, Complex.div_ofNat_re,
        Complex.div_ofNat_im]; ring_nf
      simp [hs23.1, hs23.2, hpow.1, hpow.2.1, hpow.2.2.1, hpow.2.2.2]; ring
    rw [hRL_sc, hRR_sc]; refine mul_lt_mul_of_pos_left (sub_pos.mp <| by
      rw [hP_diff]; dsimp [s2, s3]; positivity) (Complex.normSq_pos.mpr <| inv_ne_zero <|
      Complex.ofReal_ne_zero.mpr hdetA_pos.ne')
  exact ⟨hnc, h22, (isUnit_modalBlock₂₂_reflectPerp_iff (by omega) 0 one_ne_zero (by decide)
    _ _ _ (by norm_num) 0 B).mp h22, hm, ⟨hRL_gt.ne', directionalContrast_def _ _ ▸ div_ne_zero
    (sub_pos.mpr hRL_gt).ne' (by linarith [unpolarizedReflectance_nonneg (rR ℳ)])⟩, hu_bloch⟩

/-- Non-Abelian polarimetric witness (`N = 2`, `μ = .y`, `ν = .x`, `θ = φ = π/2`, `V₀ = -σ_z`,
`W = σ_z`): `r_L(0) u = 0`, `t_{L→R}(0) u = i √2 u`, zero intensity slope, `blochVecDeriv ≠ 0`. -/
theorem polarimetric_nonvacuity_witness :
    let V : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun δ ↦ -pauliMat .z + (δ : ℂ) • pauliMat .z
    let ℳ : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fun δ ↦ spinfulModalTransfer 2 0 1 .y
      ((Real.pi / 2 : ℝ) : ℂ) 2 .x ((Real.pi / 2 : ℝ) : ℂ) (-1) (V δ)
    let u : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, (1 - I) / 2]
    let τ₀ : ℂ := I * (Real.sqrt 2 : ℝ)
    IsUnit (modalBlock₂₂ (ℳ 0)) ∧ (star u ⬝ᵥ u).re = 1 ∧ rL (ℳ 0) *ᵥ u = 0 ∧ tLR (ℳ 0) *ᵥ u = τ₀ • u
      ∧ τ₀ ≠ 0 ∧ HasDerivAt (fun δ ↦ ∑ i : Fin 2, ‖(rL (ℳ δ) *ᵥ u) i‖ ^ 2) 0 0 ∧ ∃ tLR' : Matrix
      (Fin 2) (Fin 2) ℂ, (∀ μ : Fin 3, HasDerivAt (fun δ ↦ blochVec (tLR (ℳ δ) *ᵥ u) μ)
      (blochVecDeriv u τ₀ (tLR' *ᵥ u) μ) 0) ∧ blochVecDeriv u τ₀ (tLR' *ᵥ u) ≠ 0 := by
  intro V ℳ u τ₀; let θ2 : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hτ₀ : τ₀ ≠ 0 := mul_ne_zero I_ne_zero hs2_ne; have hu_norm : (star u ⬝ᵥ u).re = 1 := by
    rw [star_dotProduct_self_re]; simp only [u, cons_val_zero, cons_val_one,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_inv, Complex.normSq_div, Complex.normSq_sub,
      Complex.normSq_one, Complex.normSq_I, Complex.normSq_ofReal, Real.mul_self_sqrt two_pos.le]
    norm_num
  have hLinv_eq : (hopL 1 .y θ2)⁻¹ = !![(0 : ℂ), -1; 1, 0] := by
    simp only [θ2, hopL_inv, inv_one, one_smul, ← Complex.ofReal_neg, gaugeMatrix_eq_cos_add_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two, pauliMat_y]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hR_eq : hopR 2 .x θ2 = !![(0 : ℂ), 2 * I; 2 * I, 0] := by
    simp only [θ2, hopR_eq, gaugeMatrix_eq_cos_add_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two, pauliMat_x]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨hM11, hM12, hM21, hM22⟩ :=
    spinfulTransportTransfer_N2_E0_wn1 1 .y θ2 2 .x θ2 (-pauliMat .z)
  have hV0 : V 0 = -pauliMat .z := by simp [V]
  obtain ⟨hm11, hm12, hm21, hm22⟩ : modalBlock₁₁ (ℳ 0) = !![(0 : ℂ), -1 + I; 1 + I, 0] ∧
      modalBlock₁₂ (ℳ 0) = !![(0 : ℂ), 2; 2, 0] ∧ modalBlock₂₁ (ℳ 0) = 0 ∧
      modalBlock₂₂ (ℳ 0) = !![(0 : ℂ), -1 + I; 1 + I, 0] := by
    dsimp only [ℳ]; rw [spinfulModalTransfer_def, hV0, modalBlock₁₁_modalTransfer,
      modalBlock₁₂_modalTransfer, modalBlock₂₁_modalTransfer, modalBlock₂₂_modalTransfer,
      hM11, hM12, hM21, hM22, hLinv_eq, hR_eq, pauliMat_z]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;>
      ring_nf <;> simp [I_sq] <;> ring
  have h22 : IsUnit (modalBlock₂₂ (ℳ 0)) := by
    rw [isUnit_iff_isUnit_det, hm22, show (!![(0 : ℂ), -1 + I; 1 + I, 0]).det = 2 by
      rw [det_fin_two]; simp; ring_nf; simp [I_sq]; norm_num]; norm_num
  have hrL0 : rL (ℳ 0) *ᵥ u = 0 := by rw [rL_def, hm21, Matrix.mul_zero, neg_zero, zero_mulVec]
  have htLR0 : tLR (ℳ 0) *ᵥ u = τ₀ • u := by
    rw [tLR_def, hm21, Matrix.mul_zero, sub_zero, hm11]; ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, u, τ₀] <;>
      field_simp [hs2_ne] <;> ring_nf <;> simp [I_sq, hs2_sq]; ring
  obtain ⟨hrL_d, htLR_d⟩ := by
    simpa only [Nat.sub_self, pow_zero, mul_one, matPowDeriv_zero, mul_zero, add_zero] using
      (hasMatrixDerivAt_spinfulModalTransfer_linear 2 0 1 .y θ2 2 .x θ2 (-1)
        (-pauliMat .z) (pauliMat .z)).2 (by simpa [ℳ, V, θ2] using h22)
  let tLR' : M2 := !![0, -1; 1, 0]; have htLR_m : HasMatrixDerivAt (fun δ ↦ tLR (ℳ δ)) tLR' 0 := by
    have h22inv : (modalBlock₂₂ (ℳ 0))⁻¹ = (1 / 2 : ℂ) • !![(0 : ℂ), 1 - I; -1 - I, 0] :=
      Matrix.inv_eq_right_inv <| by rw [hm22, Matrix.mul_smul]; ext i j; fin_cases i <;>
        fin_cases j <;> simp <;> ring_nf <;> simp [I_sq] <;> norm_num
    suffices h : _ = tLR' by exact h ▸ htLR_d
    rw [← hV0, hm21, Matrix.mul_zero, sub_zero, hm12, h22inv, hV0, ← modalTransfer_def (_ + _),
      modalBlock₁₁_modalTransfer, modalBlock₂₁_modalTransfer, leftLeadTransfer_def,
      rightLeadTransfer_def, hLinv_eq, hR_eq, pauliMat_z, show (-1 : ℂ)⁻¹ = -1 by norm_num,
      fromBlocks_multiply, fromBlocks_multiply, Matrix.fromBlocks_add, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp [tLR'] <;> ring_nf <;> simp [I_sq]
  have hrot : blochVecDeriv u τ₀ (tLR' *ᵥ u) ≠ 0 := by
    rw [blochVecDeriv_ne_zero_iff hu_norm hτ₀]; rintro ⟨c, hc⟩
    have hc0 := congrFun hc 0; have hc1 := congrFun hc 1
    simp only [tLR', mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      Pi.smul_apply, smul_eq_mul, u] at hc0 hc1
    have h : -((1 - I) / 2) ^ 2 = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by
      linear_combination (1 - I) / 2 * hc0 - ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hc1
    rw [inv_pow, hs2_sq] at h; exact absurd (congrArg Complex.im h) (by norm_num [sq])
  exact ⟨h22, hu_norm, hrL0, htLR0, hτ₀, (hasDerivAt_reflected_intensity_eq_zero hrL_d hrL0).2,
    tLR', fun μ ↦ hasDerivAt_blochVec_of_leftInvisible htLR_m hu_norm hτ₀ htLR0 μ, hrot⟩
end ThresholdAndWitnesses
end Papers.arxiv_2610_40317
