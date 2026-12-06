module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Michèle Wigger, "Necessity of
   Cooperative Transmissions for Wireless MapReduce", arXiv:2601.11844 (v1),
   https://arxiv.org/abs/2601.11844. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2601_11844.IAReceiverPoly

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import Papers.arxiv_2601_11844.PrecodingScheme

/-!
# Interference Alignment Receiver Matrix Evaluation, Decomposition, and Bounds

Evaluates the multi-slot Cadambe–Jafar IA & ZF precoding scheme (`IAReceiverPoly`) on concrete
channel realizations $\mathbf{H}$ and deterministic bounded scalars $\mathbf{s}_0$, proving:

1. **Nonzero joint receiver determinant polynomial (`exists_bounded_allRxDetPoly_ne_zero`)**:
   specializing `prod_det_rxSquareMatrixPoly_ne_zero` produces scalars $s_0 \in (0, 1]$ such that
   the joint determinant polynomial `allRxDetPoly hK s₀` in $\mathbf{H}$ is nonzero and evaluates
   to $\prod_k \det(\text{rxMatrixEval})$.
2. **Exact wireless channel decomposition (`channelSum_eq_rxMatrixEval_mulVec`)**: separates locally
   known side-information streams `knownAtRxTerm` from the linear receiver system
   `rxMatrixEval *ᵥ rxColumnInputVec`.
3. **Uniform entrywise bounds & measurability**: explicit polynomial-degree bounds on
   `zfWeightEval`, `iaPrecoderEntry`, `rxMatrixEval`, and `iaSlotTx`, plus measurability in
   $\mathbf{H}$.

## Main declarations

- `schemeVarEval`, `allSlotVar`, `rxMatrixEval`, `allRxDetPoly`, `eval_allRxDetPoly`,
  `exists_bounded_allRxDetPoly_ne_zero`
- `zfWeightEval`, `iaPrecoderEntry`, `iaSlotTx`, `knownAtRxTerm`, `intfCombinedCoeff`,
  `rxColumnInputVec`, `channelSum_eq_rxMatrixEval_mulVec`
- `zfWeightNormBound`, `effCoeffNormBound`, `iaPrecoderNormBound`, `rxMatrixNormBound`,
  `iaSlotTxGainBound` and `norm_*_le`, `measurable_*`

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-B (`isit2026_ver7.tex:465–487`): `exists_bounded_allRxDetPoly_ne_zero`,
  `channelSum_eq_rxMatrixEval_mulVec`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11844

open MvPolynomial
open scoped Matrix

/-! ### 1. Receiver Matrix Specialization and Determinant Polynomial -/

/-- Equivalence splitting time-slot and global scheme variables `(t, s ⊕ e)` into
`(t, s) ⊕ (t, e)`. -/
@[expose]
def splitSlotVarEquiv (K η : ℕ) :
    Fin (iaBlockLen K η) × AllSchemeVar K ≃
      (Fin (iaBlockLen K η) × StreamIdx K) ⊕ (Fin (iaBlockLen K η) × OffDiagPair K) where
  toFun
    | (t, Sum.inl s) => Sum.inl (t, s)
    | (t, Sum.inr e) => Sum.inr (t, e)
  invFun
    | Sum.inl (t, s) => (t, Sum.inl s)
    | Sum.inr (t, e) => (t, Sum.inr e)
  left_inv := by rintro ⟨t, s | e⟩ <;> rfl
  right_inv := by rintro (⟨t, s⟩ | ⟨t, e⟩) <;> rfl

/-- Variable evaluation map for a single matrix `U_L` at time slot `t`. -/
def schemeVarEval {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (L : LSet K) : SchemeVar K L.1 → ℂ
  | Sum.inl b => (s₀ t ⟨L, b⟩ : ℂ)
  | Sum.inr e => H t e

@[simp]
lemma schemeVarEval_inl {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (L : LSet K) (b : PrecodingPairIdx K L.1) :
    schemeVarEval s₀ H t L (Sum.inl b) = (s₀ t ⟨L, b⟩ : ℂ) := by
  rfl

@[simp]
lemma schemeVarEval_inr {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (L : LSet K) (e : OffDiagPair K) :
    schemeVarEval s₀ H t L (Sum.inr e) = H t e := by
  rfl

/-- Global variable evaluation map `(s₀(t, ·), H(t, ·))` at time slot `t`. -/
def allSlotVar {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) : AllSchemeVar K → ℂ
  | Sum.inl s => (s₀ t s : ℂ)
  | Sum.inr e => H t e

@[simp]
lemma allSlotVar_inl {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (s : StreamIdx K) :
    allSlotVar s₀ H t (Sum.inl s) = (s₀ t s : ℂ) := by
  rfl

@[simp]
lemma allSlotVar_inr {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (e : OffDiagPair K) :
    allSlotVar s₀ H t (Sum.inr e) = H t e := by
  rfl

private lemma allSlotVar_comp_liftSchemeVar {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (L : LSet K) :
    allSlotVar s₀ H t ∘ liftSchemeVar L = schemeVarEval s₀ H t L := by
  ext (b | e) <;> rfl

/-- Receiver `k`'s `iaBlockLen K η × iaBlockLen K η` effective channel matrix evaluated at
`(s₀, H)`. -/
def rxMatrixEval {K η : ℕ} (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (H : ChannelRealization K (iaBlockLen K η)) (k : Fin K) :
    Matrix (Fin (iaBlockLen K η)) (Fin (iaBlockLen K η)) ℂ :=
  Matrix.of fun t j ↦
    MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k ((rxColEquiv hK k).symm j))

lemma rxMatrixEval_apply {K η : ℕ} (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (H : ChannelRealization K (iaBlockLen K η)) (k : Fin K) (t j : Fin (iaBlockLen K η)) :
    rxMatrixEval hK s₀ H k t j =
      MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k ((rxColEquiv hK k).symm j)) := by
  rfl

/-- Joint determinant polynomial in the off-diagonal channel links `(t, e)` obtained by
specializing `s₀` in `∏ k, (rxSquareMatrixPoly ℂ hK k).det`. -/
@[expose]
def allRxDetPoly {K η : ℕ} (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) :
    MvPolynomial (Fin (iaBlockLen K η) × OffDiagPair K) ℂ :=
  MvPolynomial.aeval
    (Sum.elim (fun p : Fin (iaBlockLen K η) × StreamIdx K ↦ C (s₀ p.1 p.2 : ℂ)) X)
    (MvPolynomial.rename (splitSlotVarEquiv K η)
      (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det))

lemma allRxDetPoly_def {K η : ℕ} (hK : 5 ≤ K) (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) :
    allRxDetPoly hK s₀ =
      MvPolynomial.aeval
        (Sum.elim (fun p : Fin (iaBlockLen K η) × StreamIdx K ↦ C (s₀ p.1 p.2 : ℂ)) X)
        (MvPolynomial.rename (splitSlotVarEquiv K η)
          (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det)) := by
  rfl

/-- Evaluating `allRxDetPoly hK s₀` at any channel realization `H` yields the product of the `K`
receiver matrix determinants `∏ k, (rxMatrixEval hK s₀ H k).det`. -/
theorem eval_allRxDetPoly {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (H : ChannelRealization K (iaBlockLen K η)) :
    MvPolynomial.eval (Function.uncurry H) (allRxDetPoly hK s₀) =
      ∏ k : Fin K, (rxMatrixEval hK s₀ H k).det := by
  rw [allRxDetPoly_def]
  have hcomp :
      ((MvPolynomial.eval (Function.uncurry H)).comp
          (MvPolynomial.aeval
            (Sum.elim
              (fun p : Fin (iaBlockLen K η) × StreamIdx K ↦ C (s₀ p.1 p.2 : ℂ))
              X)).toRingHom).comp
          (MvPolynomial.rename (splitSlotVarEquiv K η)).toRingHom =
        MvPolynomial.eval (fun p : Fin (iaBlockLen K η) × AllSchemeVar K ↦
          allSlotVar s₀ H p.1 p.2) := by
    refine MvPolynomial.ringHom_ext (fun z ↦ by simp) ?_
    rintro ⟨t, s | e⟩ <;> simp [splitSlotVarEquiv, allSlotVar]
  have h1 := congrArg (fun φ ↦ φ (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det)) hcomp
  change ((MvPolynomial.eval (Function.uncurry H))
      ((MvPolynomial.aeval (Sum.elim (fun p : Fin (iaBlockLen K η) × StreamIdx K ↦
          C (s₀ p.1 p.2 : ℂ)) X))
        (MvPolynomial.rename (splitSlotVarEquiv K η)
          (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det)))) = _
  have h1' :
      (MvPolynomial.eval (Function.uncurry H))
          ((MvPolynomial.aeval (Sum.elim (fun p : Fin (iaBlockLen K η) × StreamIdx K ↦
              C (s₀ p.1 p.2 : ℂ)) X))
            (MvPolynomial.rename (splitSlotVarEquiv K η)
              (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det))) =
        MvPolynomial.eval (fun p : Fin (iaBlockLen K η) × AllSchemeVar K ↦
          allSlotVar s₀ H p.1 p.2) (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det) :=
    h1
  rw [h1', map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext t j
  simp only [Matrix.map_apply, rxSquareMatrixPoly_apply, MvPolynomial.eval_rename,
    rxMatrixEval_apply]
  rfl

/-- Deterministic bounded specialization: there exist scalars `s₀` with `0 < s₀ t s ≤ 1` such that
the joint determinant polynomial `allRxDetPoly hK s₀` is nonzero. -/
theorem exists_bounded_allRxDetPoly_ne_zero {K η : ℕ} (hK : 5 ≤ K)
    (h_indep : ∀ L : LSet K, AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L.1)) :
    ∃ s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ,
      (∀ t s, 0 < s₀ t s ∧ s₀ t s ≤ 1) ∧
      allRxDetPoly hK s₀ ≠ 0 := by
  let P := MvPolynomial.rename (splitSlotVarEquiv K η)
    (∏ k : Fin K, (rxSquareMatrixPoly ℂ hK (η := η) k).det)
  have hP : P ≠ 0 := fun h0 ↦
    prod_det_rxSquareMatrixPoly_ne_zero hK h_indep
      (MvPolynomial.rename_injective _ (splitSlotVarEquiv K η).injective
        (h0.trans (map_zero _).symm))
  obtain ⟨s₀', Q, hs₀', hQ, hQeval⟩ := exists_unitInv_eval_ne_zero P hP
  let s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ := fun t s ↦ s₀' (t, s)
  refine ⟨s₀, fun t s ↦ hs₀' (t, s), fun h0 ↦ hQ ?_⟩
  refine MvPolynomial.funext fun h ↦ ?_
  have h_eq : allRxDetPoly hK s₀ =
      MvPolynomial.aeval (Sum.elim (fun p ↦ C (s₀' p : ℂ)) X) P := rfl
  have h_eval : MvPolynomial.eval h (allRxDetPoly hK s₀) =
      MvPolynomial.eval (Sum.elim (fun p ↦ (s₀' p : ℂ)) h) P := by
    rw [h_eq]
    have hcomp :
        (MvPolynomial.eval h).comp
            (MvPolynomial.aeval (Sum.elim (fun p : Fin (iaBlockLen K η) × StreamIdx K ↦
              C (s₀' p : ℂ)) X)).toRingHom =
          MvPolynomial.eval (Sum.elim (fun p ↦ (s₀' p : ℂ)) h) := by
      refine MvPolynomial.ringHom_ext (fun z ↦ by simp) ?_
      rintro (p | e) <;> simp
    exact congrArg (fun φ ↦ φ P) hcomp
  simp [hQeval h, ← h_eval, h0]

/-! ### 2. Wireless Channel Decomposition, Uniform Norm Bounds, and Measurability -/

private lemma zfVecPoly_def (R : Type*) [CommRing R] {K : ℕ} {L : Finset (Fin K)}
    (b : PrecodingPairIdx K L) (u : {x : Fin K // x ∈ b.1.2}) :
    zfVecPoly R b u =
      let sNodes := sortedNodes (zfNodeSet K L b.1.1 b.1.2)
      let tNodes := sortedNodes b.1.2
      let n := sNodes.length
      if hcard : n + 1 = tNodes.length then
        let j : Fin (n + 1) := Fin.cast hcard.symm ((sortedNodesOrderIso b.1.2).symm u)
        let N : Matrix (Fin n) (Fin (n + 1)) (MvPolynomial (SchemeVar K L) R) :=
          Matrix.of fun a c ↦
            have hc_lt : c.1 < tNodes.length := hcard ▸ c.2
            have ha : sNodes[a.1] ∈ zfNodeSet K L b.1.1 b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem a.2)
            have hc : tNodes[c.1] ∈ b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
            have hne : sNodes[a.1] ≠ tNodes[c.1] := fun h ↦
              (mem_zfNodeSet_iff.mp ha).1 (h ▸ hc)
            X (Sum.inr ⟨(sNodes[a.1], tNodes[c.1]), hne⟩)
        X (Sum.inl b) * ((-1) ^ (n + j.1) * Matrix.det (N.submatrix id j.succAbove))
      else 0 := by
  rfl

private lemma effectiveChannelRawPoly_def (R : Type*) [CommRing R] {K : ℕ}
    {L : Finset (Fin K)} (b : PrecodingPairIdx K L) (p' : Fin K) (hp' : p' ∉ b.1.2) :
    effectiveChannelRawPoly R b p' hp' =
      ∑ u : {x : Fin K // x ∈ b.1.2},
        have hne : p' ≠ u.1 := fun h ↦ hp' (h ▸ u.2)
        X (Sum.inr ⟨(p', u.1), hne⟩) * zfVecPoly R b u := by
  rfl

private lemma effectiveChannelMinorMatrix_def (R : Type*) [CommRing R] {K : ℕ}
    {L : Finset (Fin K)} (b : PrecodingPairIdx K L) (p' : Fin K) :
    effectiveChannelMinorMatrix R b p' =
      if h : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1 =
          (sortedNodes b.1.2).length ∧ p' ∉ b.1.2 then
        (Matrix.of (Fin.lastCases
          (fun c : Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1) ↦
            have hc_lt : c.1 < (sortedNodes b.1.2).length := h.1 ▸ c.2
            have hc : (sortedNodes b.1.2)[c.1] ∈ b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
            have hne : p' ≠ (sortedNodes b.1.2)[c.1] := fun heq ↦ h.2 (heq ▸ hc)
            X (Sum.inr ⟨(p', (sortedNodes b.1.2)[c.1]), hne⟩))
          (fun (a : Fin (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length)
              (c : Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1)) ↦
            have hc_lt : c.1 < (sortedNodes b.1.2).length := h.1 ▸ c.2
            have ha :
                (sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1] ∈ zfNodeSet K L b.1.1 b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem a.2)
            have hc : (sortedNodes b.1.2)[c.1] ∈ b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
            have hne : (sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1] ≠
                (sortedNodes b.1.2)[c.1] :=
              fun heq ↦ (mem_zfNodeSet_iff.mp ha).1 (heq ▸ hc)
            X (Sum.inr ⟨((sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1],
              (sortedNodes b.1.2)[c.1]), hne⟩))) :
          Matrix (Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1))
            (Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1))
            (MvPolynomial (SchemeVar K L) R))
      else 0 := by
  rfl

/-- Evaluated zero-forcing weight $v^u_{k, \mathcal{T}}(t)$ at transmitter $u \in \mathcal{T}$
and time slot `t`. -/
def zfWeightEval {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (s : StreamIdx K)
    (u : {x : Fin K // x ∈ s.2.1.2}) : ℂ :=
  MvPolynomial.eval (schemeVarEval s₀ H t s.1) (zfVecPoly ℂ s.2 u)

lemma zfWeightEval_def {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (s : StreamIdx K)
    (u : {x : Fin K // x ∈ s.2.1.2}) :
    zfWeightEval s₀ H t s u =
      MvPolynomial.eval (schemeVarEval s₀ H t s.1) (zfVecPoly ℂ s.2 u) := by
  rfl

/-- Evaluated Cadambe–Jafar IA precoding entry at slot `t`, interference set `L`, and monomial
index $\alpha$. -/
def iaPrecoderEntry {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (L : LSet K)
    (α : IntfEffIdx K L.1 → Fin η) : ℂ :=
  MvPolynomial.eval (allSlotVar s₀ H t) (cadambeJafarMonomial ℂ K L (fun ι ↦ (α ι).1))

lemma iaPrecoderEntry_def {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n) (t : Fin n) (L : LSet K)
    (α : IntfEffIdx K L.1 → Fin η) :
    iaPrecoderEntry s₀ H t L α =
      MvPolynomial.eval (allSlotVar s₀ H t) (cadambeJafarMonomial ℂ K L (fun ι ↦ (α ι).1)) := by
  rfl

/-- Node `u`'s `t`-th slot transmit signal $X_u(t)$ under the IA & ZF precoding scheme for
stream symbol vector `xSym`. -/
def iaSlotTx {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (u : Fin K) (t : Fin n) : ℂ :=
  ∑ s : {s : StreamIdx K // u ∈ s.2.1.2},
    zfWeightEval s₀ H t s.1 ⟨u, s.2⟩ *
      ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α

lemma iaSlotTx_def {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (u : Fin K) (t : Fin n) :
    iaSlotTx s₀ H xSym u t =
      ∑ s : {s : StreamIdx K // u ∈ s.2.1.2},
        zfWeightEval s₀ H t s.1 ⟨u, s.2⟩ *
          ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
            iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α := by
  rfl

/-- Receiver `k`'s known local side-information contribution at slot `t` from streams `s` with
$k \in \mathcal{T}$. -/
def knownAtRxTerm {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (k : Fin K) (t : Fin n) : ℂ :=
  ∑ s : {s : StreamIdx K // k ∈ s.2.1.2},
    (∑ u : {u : Fin K // u ∈ s.1.2.1.2 ∧ u ≠ k},
      H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s.1 ⟨u.1, u.2.1⟩) *
    ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
      iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α

lemma knownAtRxTerm_def {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (H : ChannelRealization K n)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (k : Fin K) (t : Fin n) :
    knownAtRxTerm s₀ H xSym k t =
      ∑ s : {s : StreamIdx K // k ∈ s.2.1.2},
        (∑ u : {u : Fin K // u ∈ s.1.2.1.2 ∧ u ≠ k},
          H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s.1 ⟨u.1, u.2.1⟩) *
        ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
          iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α := by
  rfl

/-- Increments the Cadambe–Jafar exponent at `ι₀` by `1` to track multiplication by
`effectiveChannelPolyAll`. -/
@[expose]
def shiftExp {K η : ℕ} {L : LSet K} (ι₀ : IntfEffIdx K L.1)
    (α : IntfEffIdx K L.1 → Fin η) : IntfEffIdx K L.1 → Fin (η + 1) :=
  fun ι ↦ if ι = ι₀ then ⟨(α ι).1 + 1, Nat.succ_lt_succ (α ι).2⟩
          else ⟨(α ι).1, Nat.lt_succ_of_lt (α ι).2⟩

private lemma shiftExp_ne_zero {K η : ℕ} {L : LSet K} (ι₀ : IntfEffIdx K L.1)
    (α : IntfEffIdx K L.1 → Fin η) : shiftExp ι₀ α ≠ 0 := by
  intro h
  have h0 := congrArg (fun f ↦ (f ι₀).1) h
  simp [shiftExp] at h0

private lemma effectiveChannelPolyAll_mul_cadambeJafarMonomial {R : Type*} [CommRing R]
    {K η : ℕ} {L : LSet K} (ι₀ : IntfEffIdx K L.1) (α : IntfEffIdx K L.1 → Fin η) :
    effectiveChannelPolyAll R K L ι₀.1 * cadambeJafarMonomial R K L (fun ι ↦ (α ι).1) =
      cadambeJafarMonomial R K L (fun ι ↦ (shiftExp ι₀ α ι).1) := by
  classical
  simp only [cadambeJafarMonomial_def]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι₀), ← mul_assoc, ← pow_succ']
  have hι₀ : (shiftExp ι₀ α ι₀).1 = (α ι₀).1 + 1 := by simp [shiftExp]
  rw [hι₀]
  congr 1
  refine Finset.prod_congr rfl fun ι hι ↦ ?_
  have hne : ι ≠ ι₀ := (Finset.mem_erase.mp hι).1
  simp [shiftExp, hne]

/-- Combined scalar coefficient aligned into interference column `(L, β)` at receiver `k`. -/
@[expose]
def intfCombinedCoeff {K η : ℕ} (k : Fin K)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (L : {L : LSet K // k ∈ L.1})
    (β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0}) : ℂ :=
  ∑ b : PrecodingPairIdx K L.1.1,
    ∑ α : IntfEffIdx K L.1.1 → Fin η,
      if shiftExp ⟨⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩, L.2⟩ α = β.1
      then xSym ⟨L.1, b⟩ α else 0

lemma intfCombinedCoeff_def {K η : ℕ} (k : Fin K)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (L : {L : LSet K // k ∈ L.1})
    (β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0}) :
    intfCombinedCoeff k xSym L β =
      ∑ b : PrecodingPairIdx K L.1.1,
        ∑ α : IntfEffIdx K L.1.1 → Fin η,
          if shiftExp ⟨⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩, L.2⟩ α = β.1
          then xSym ⟨L.1, b⟩ α else 0 := by
  rfl

/-- Receiver `k`'s column input vector concatenating desired symbol coordinates and aligned
interference combinations. -/
def rxColumnInputVec {K η : ℕ} (hK : 5 ≤ K) (k : Fin K)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ) :
    Fin (iaBlockLen K η) → ℂ :=
  fun j ↦ match (rxColEquiv hK k).symm j with
    | Sum.inl ⟨⟨s, _⟩, α⟩ => xSym s α
    | Sum.inr ⟨L, β⟩ => intfCombinedCoeff k xSym L β

lemma rxColumnInputVec_apply {K η : ℕ} (hK : 5 ≤ K) (k : Fin K)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ) (j : Fin (iaBlockLen K η)) :
    rxColumnInputVec hK k xSym j =
      match (rxColEquiv hK k).symm j with
      | Sum.inl ⟨⟨s, _⟩, α⟩ => xSym s α
      | Sum.inr ⟨L, β⟩ => intfCombinedCoeff k xSym L β := by
  rfl

private lemma sum_filter_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : α → M) :
    (∑ x ∈ Finset.univ.filter p, f x) = ∑ x : {x : α // p x}, f x.1 :=
  Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨x, hx⟩ _ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma channelSum_notT_eq_eval_sum {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (H : ChannelRealization K (iaBlockLen K η))
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (k : Fin K) (t : Fin (iaBlockLen K η)) :
    (∑ s ∈ Finset.univ.filter (fun s : StreamIdx K ↦ k ∉ s.2.1.2),
      (∑ u : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k},
        H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s ⟨u.1, u.2.1⟩) *
      ∑ α : IntfEffIdx K s.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1 α * xSym s α) =
    (∑ s : {s : StreamIdx K // s.2.1.1 = k},
      MvPolynomial.eval (allSlotVar s₀ H t)
        (effectiveChannelPolyAll ℂ K s.1.1
          ⟨s.1.2, ⟨k, Finset.mem_insert.mpr (Or.inl s.2.symm)⟩⟩) *
      ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α) +
    (∑ s : {s : StreamIdx K // k ∈ s.1.1},
      MvPolynomial.eval (allSlotVar s₀ H t)
        (effectiveChannelPolyAll ℂ K s.1.1
          ⟨s.1.2, ⟨k, Finset.mem_insert_of_mem s.2⟩⟩) *
      ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α) := by
  classical
  have hraw : ∀ (s : StreamIdx K) (hkT : k ∉ s.2.1.2),
      (∑ u : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k},
        H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s ⟨u.1, u.2.1⟩) =
      MvPolynomial.eval (schemeVarEval s₀ H t s.1)
        (effectiveChannelRawPoly ℂ s.2 k hkT) := by
    intro s hkT
    let eu : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k} ≃ {u : Fin K // u ∈ s.2.1.2} :=
      { toFun := fun u ↦ ⟨u.1, u.2.1⟩
        invFun := fun u ↦ ⟨u.1, u.2, fun h ↦ hkT (h ▸ u.2)⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp eu.symm, effectiveChannelRawPoly_def, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [eu, Equiv.coe_fn_symm_mk, map_mul, MvPolynomial.eval_X, schemeVarEval_inr,
      zfWeightEval_def]
  have hsplit1 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun s : StreamIdx K ↦ k ∉ s.2.1.2)
    (fun s : StreamIdx K ↦ s.2.1.1 = k)
    (fun s ↦
      (∑ u : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k},
        H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s ⟨u.1, u.2.1⟩) *
      ∑ α : IntfEffIdx K s.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1 α * xSym s α)
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ.filter fun s : StreamIdx K ↦ k ∉ s.2.1.2).filter
      fun s : StreamIdx K ↦ s.2.1.1 ≠ k)
    (fun s : StreamIdx K ↦ k ∈ s.1.1)
    (fun s ↦
      (∑ u : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k},
        H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s ⟨u.1, u.2.1⟩) *
      ∑ α : IntfEffIdx K s.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1 α * xSym s α)
  have hzf0 :
      (∑ s ∈ ((Finset.univ.filter fun s : StreamIdx K ↦ k ∉ s.2.1.2).filter
          fun s : StreamIdx K ↦ s.2.1.1 ≠ k).filter (fun s : StreamIdx K ↦ k ∉ s.1.1),
        (∑ u : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k},
          H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s ⟨u.1, u.2.1⟩) *
        ∑ α : IntfEffIdx K s.1.1 → Fin η,
          iaPrecoderEntry s₀ H t s.1 α * xSym s α) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hkS : k ∈ zfNodeSet K s.1.1 s.2.1.1 s.2.1.2 :=
      mem_zfNodeSet_iff.mpr ⟨hs.1.1, hs.2, hs.1.2.symm⟩
    rw [hraw s hs.1.1, effectiveChannelRawPoly_eq_zero_of_mem_zfNodeSet ℂ hK s.1.2 s.2 hkS,
      map_zero, zero_mul]
  rw [← hsplit1, ← hsplit2, hzf0, add_zero]
  congr 1
  · refine Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ ?_
    · rintro ⟨s, hs⟩ _
      have hkT : k ∉ s.2.1.2 := hs ▸ (mem_precodingPairs_valid hK s.1.2 s.2.2).2.2.2
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT⟩, hs⟩, rfl⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [hraw s hs.1, effectiveChannelPolyAll_def, ← allSlotVar_comp_liftSchemeVar,
        ← MvPolynomial.eval_rename, effectiveChannelRawPoly_eq_effectiveChannelPoly ℂ hK s.1.2
          ⟨s.2, ⟨k, Finset.mem_insert.mpr (Or.inl hs.2.symm)⟩⟩]
  · refine Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ ?_
    · rintro ⟨s, hs⟩ _
      have hval := mem_precodingPairs_valid hK s.1.2 s.2.2
      have hkT : k ∉ s.2.1.2 := Finset.disjoint_right.mp hval.2.1 hs
      have hkneq : s.2.1.1 ≠ k := fun heq ↦ hval.1 (heq ▸ hs)
      exact ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkT⟩, hkneq⟩, hs⟩,
        rfl⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [hraw s hs.1.1, effectiveChannelPolyAll_def, ← allSlotVar_comp_liftSchemeVar,
        ← MvPolynomial.eval_rename, effectiveChannelRawPoly_eq_effectiveChannelPoly ℂ hK s.1.2
          ⟨s.2, ⟨k, Finset.mem_insert_of_mem hs.2⟩⟩]

private lemma channelSum_intf_branch_eq {K η : ℕ}
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (H : ChannelRealization K (iaBlockLen K η))
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (k : Fin K) (t : Fin (iaBlockLen K η)) :
    (∑ s : {s : StreamIdx K // k ∈ s.1.1},
      MvPolynomial.eval (allSlotVar s₀ H t)
        (effectiveChannelPolyAll ℂ K s.1.1 ⟨s.1.2, ⟨k, Finset.mem_insert_of_mem s.2⟩⟩) *
      ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α) =
    ∑ L : {L : LSet K // k ∈ L.1},
      ∑ β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0},
        MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inr ⟨L, β⟩)) *
          intfCombinedCoeff k xSym L β := by
  classical
  have hSigma :
      (∑ s : {s : StreamIdx K // k ∈ s.1.1},
        MvPolynomial.eval (allSlotVar s₀ H t)
          (effectiveChannelPolyAll ℂ K s.1.1 ⟨s.1.2, ⟨k, Finset.mem_insert_of_mem s.2⟩⟩) *
        ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
          iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α) =
      ∑ L : {L : LSet K // k ∈ L.1},
        ∑ b : PrecodingPairIdx K L.1.1,
          ∑ α : IntfEffIdx K L.1.1 → Fin η,
            (MvPolynomial.eval (allSlotVar s₀ H t)
              (effectiveChannelPolyAll ℂ K L.1 ⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩) *
              iaPrecoderEntry s₀ H t L.1 α) * xSym ⟨L.1, b⟩ α := by
    let eL : {s : StreamIdx K // k ∈ s.1.1} ≃
        Σ L : {L : LSet K // k ∈ L.1}, PrecodingPairIdx K L.1.1 :=
      { toFun := fun ⟨⟨L, b⟩, hL⟩ ↦ ⟨⟨L, hL⟩, b⟩
        invFun := fun ⟨L, b⟩ ↦ ⟨⟨L.1, b⟩, L.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp eL.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp [eL]
    ring
  rw [hSigma]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  have hshift :
      (∑ b : PrecodingPairIdx K L.1.1,
        ∑ α : IntfEffIdx K L.1.1 → Fin η,
          (MvPolynomial.eval (allSlotVar s₀ H t)
            (effectiveChannelPolyAll ℂ K L.1 ⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩) *
            iaPrecoderEntry s₀ H t L.1 α) * xSym ⟨L.1, b⟩ α) =
      ∑ b : PrecodingPairIdx K L.1.1,
        ∑ α : IntfEffIdx K L.1.1 → Fin η,
          ∑ β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0},
            MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inr ⟨L, β⟩)) *
              (if shiftExp ⟨⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩, L.2⟩ α = β.1
               then xSym ⟨L.1, b⟩ α else 0) := by
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    let ι₀ : IntfEffIdx K L.1.1 := ⟨⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩, L.2⟩
    let β₀ : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0} :=
      ⟨shiftExp ι₀ α, shiftExp_ne_zero ι₀ α⟩
    have hite :
        (∑ β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0},
          MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inr ⟨L, β⟩)) *
            (if shiftExp ι₀ α = β.1 then xSym ⟨L.1, b⟩ α else 0)) =
        MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inr ⟨L, β₀⟩)) *
          xSym ⟨L.1, b⟩ α := by
      refine (Finset.sum_eq_single β₀ ?_ (by simp)).trans ?_
      · intro β _ hne
        have hneq : shiftExp ι₀ α ≠ β.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hneq]
      · simp [β₀]
    have hmul_poly := effectiveChannelPolyAll_mul_cadambeJafarMonomial (R := ℂ) ι₀ α
    have heval := congrArg (fun p ↦ MvPolynomial.eval (allSlotVar s₀ H t) p * xSym ⟨L.1, b⟩ α)
      hmul_poly
    rw [hite, rxColPoly_inr, iaPrecoderEntry_def, ← map_mul]
    exact heval
  rw [hshift]
  have hswap1 : ∀ b : PrecodingPairIdx K L.1.1,
      (∑ α : IntfEffIdx K L.1.1 → Fin η,
        ∑ β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0},
          MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inr ⟨L, β⟩)) *
            (if shiftExp ⟨⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩, L.2⟩ α = β.1
             then xSym ⟨L.1, b⟩ α else 0)) =
      ∑ β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0},
        ∑ α : IntfEffIdx K L.1.1 → Fin η,
          MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inr ⟨L, β⟩)) *
            (if shiftExp ⟨⟨b, ⟨k, Finset.mem_insert_of_mem L.2⟩⟩, L.2⟩ α = β.1
             then xSym ⟨L.1, b⟩ α else 0) := fun _ ↦ Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [intfCombinedCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]

/-- Exact wireless channel decomposition: after subtracting `knownAtRxTerm` (streams known locally
at receiver `k`), the received linear channel sum equals
`rxMatrixEval hK s₀ H k *ᵥ rxColumnInputVec hK k xSym`. -/
theorem channelSum_eq_rxMatrixEval_mulVec {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ)
    (H : ChannelRealization K (iaBlockLen K η))
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ)
    (k : Fin K) (t : Fin (iaBlockLen K η)) :
    (∑ u : {u : Fin K // u ≠ k},
      H t ⟨(k, u.1), u.2.symm⟩ * iaSlotTx s₀ H xSym u.1 t) =
      knownAtRxTerm s₀ H xSym k t +
        (rxMatrixEval hK s₀ H k *ᵥ rxColumnInputVec hK (η := η) k xSym) t := by
  classical
  let eUS : (Σ u : {u : Fin K // u ≠ k}, {s : StreamIdx K // u.1 ∈ s.2.1.2}) ≃
      (Σ s : StreamIdx K, {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k}) :=
    { toFun := fun ⟨u, s⟩ ↦ ⟨s.1, ⟨u.1, s.2, u.2⟩⟩
      invFun := fun ⟨s, u⟩ ↦ ⟨⟨u.1, u.2.2⟩, ⟨s, u.2.1⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
  have hLHS :
      (∑ u : {u : Fin K // u ≠ k},
        H t ⟨(k, u.1), u.2.symm⟩ * iaSlotTx s₀ H xSym u.1 t) =
      ∑ s : StreamIdx K,
        (∑ u : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k},
          H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s ⟨u.1, u.2.1⟩) *
        ∑ α : IntfEffIdx K s.1.1 → Fin η,
          iaPrecoderEntry s₀ H t s.1 α * xSym s α := by
    conv_lhs =>
      arg 2; ext u
      rw [iaSlotTx_def, Finset.mul_sum]
    rw [← Fintype.sum_sigma', ← Equiv.sum_comp eUS.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [eUS]
    ring
  rw [hLHS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : StreamIdx K ↦ k ∈ s.2.1.2)]
  have hknown :
      (∑ s ∈ Finset.univ.filter (fun s : StreamIdx K ↦ k ∈ s.2.1.2),
        (∑ u : {u : Fin K // u ∈ s.2.1.2 ∧ u ≠ k},
          H t ⟨(k, u.1), u.2.2.symm⟩ * zfWeightEval s₀ H t s ⟨u.1, u.2.1⟩) *
        ∑ α : IntfEffIdx K s.1.1 → Fin η,
          iaPrecoderEntry s₀ H t s.1 α * xSym s α) =
      knownAtRxTerm s₀ H xSym k t := by
    rw [knownAtRxTerm_def, sum_filter_eq_sum_subtype]
  have hRHS :
      (rxMatrixEval hK s₀ H k *ᵥ rxColumnInputVec hK (η := η) k xSym) t =
        (∑ s : {s : StreamIdx K // s.2.1.1 = k},
          ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
            MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inl ⟨s, α⟩)) *
              xSym s.1 α) +
        (∑ L : {L : LSet K // k ∈ L.1},
          ∑ β : {β : IntfEffIdx K L.1.1 → Fin (η + 1) // β ≠ 0},
            MvPolynomial.eval (allSlotVar s₀ H t) (rxColPoly ℂ K η k (Sum.inr ⟨L, β⟩)) *
              intfCombinedCoeff k xSym L β) := by
    change (∑ j : Fin (iaBlockLen K η),
        rxMatrixEval hK s₀ H k t j * rxColumnInputVec hK (η := η) k xSym j) = _
    rw [← Equiv.sum_comp (rxColEquiv hK k)]
    simp_rw [rxMatrixEval_apply, rxColumnInputVec_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_sigma]
    · rw [Fintype.sum_sigma]
  rw [hknown, hRHS, channelSum_notT_eq_eval_sum hK s₀ H xSym k t,
    channelSum_intf_branch_eq s₀ H xSym k t]
  congr 2
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [rxColPoly_inl, map_mul, iaPrecoderEntry_def, mul_assoc]

/-- Explicit uniform entrywise norm bound on `zfWeightEval` when `|s₀| ≤ 1` and `‖H‖ ≤ B_H`. -/
@[expose]
def zfWeightNormBound (K : ℕ) (B_H : ℝ) : ℝ :=
  ((halfLoad K - 1).factorial : ℝ) * B_H ^ (halfLoad K - 1)

lemma zfWeightNormBound_def (K : ℕ) (B_H : ℝ) :
    zfWeightNormBound K B_H = ((halfLoad K - 1).factorial : ℝ) * B_H ^ (halfLoad K - 1) := by
  rfl

/-- Explicit uniform norm bound on each effective channel polynomial `effectiveChannelPolyAll`
when `|s₀| ≤ 1` and `‖H‖ ≤ B_H`. -/
@[expose]
def effCoeffNormBound (K : ℕ) (B_H : ℝ) : ℝ :=
  ((halfLoad K).factorial : ℝ) * B_H ^ halfLoad K

lemma effCoeffNormBound_def (K : ℕ) (B_H : ℝ) :
    effCoeffNormBound K B_H = ((halfLoad K).factorial : ℝ) * B_H ^ halfLoad K := by
  rfl

/-- Explicit uniform entrywise norm bound on `iaPrecoderEntry` when `|s₀| ≤ 1` and `‖H‖ ≤ B_H`. -/
@[expose]
def iaPrecoderNormBound (K η : ℕ) (B_H : ℝ) : ℝ :=
  (max 1 (effCoeffNormBound K B_H)) ^ (intfCoeffCount K * η)

lemma iaPrecoderNormBound_def (K η : ℕ) (B_H : ℝ) :
    iaPrecoderNormBound K η B_H = (max 1 (effCoeffNormBound K B_H)) ^ (intfCoeffCount K * η) := by
  rfl

/-- Explicit uniform entrywise norm bound on `rxMatrixEval` when `|s₀| ≤ 1` and `‖H‖ ≤ B_H`. -/
@[expose]
def rxMatrixNormBound (K η : ℕ) (B_H : ℝ) : ℝ :=
  (max 1 (effCoeffNormBound K B_H)) ^ (intfCoeffCount K * η + 1)

lemma rxMatrixNormBound_def (K η : ℕ) (B_H : ℝ) :
    rxMatrixNormBound K η B_H = (max 1 (effCoeffNormBound K B_H)) ^ (intfCoeffCount K * η + 1) := by
  rfl

/-- Explicit channel-dependent gain factor bounding `iaSlotTx` per unit symbol norm bound. -/
@[expose]
def iaSlotTxGainBound (K η : ℕ) (B_H : ℝ) : ℝ :=
  ((K * (Nat.choose (K - 1) (interfCard K) * colCount K) : ℕ) : ℝ) *
    zfWeightNormBound K B_H * ((η ^ intfCoeffCount K : ℕ) : ℝ) * iaPrecoderNormBound K η B_H

lemma iaSlotTxGainBound_def (K η : ℕ) (B_H : ℝ) :
    iaSlotTxGainBound K η B_H =
      ((K * (Nat.choose (K - 1) (interfCard K) * colCount K) : ℕ) : ℝ) *
        zfWeightNormBound K B_H * ((η ^ intfCoeffCount K : ℕ) : ℝ) *
          iaPrecoderNormBound K η B_H := by
  rfl

private lemma norm_det_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (m.factorial : ℝ) * B ^ m := by
  rw [Matrix.det_apply']
  refine (norm_sum_le (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A (σ i) i)).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A (σ i) i‖ ≤ B ^ m := by
    intro σ
    rw [norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
      | inl h => simp [h]
      | inr h => simp [h]
    rw [hsign, one_mul, norm_prod]
    calc
      ∏ i : Fin m, ‖A (σ i) i‖ ≤ ∏ _i : Fin m, B :=
        Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hA _ _)
      _ = B ^ m := by simp
  calc
    ∑ σ : Equiv.Perm (Fin m), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A (σ i) i‖
        ≤ ∑ _σ : Equiv.Perm (Fin m), B ^ m := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (m.factorial : ℝ) * B ^ m := by simp [Fintype.card_perm]

/-- Uniform entrywise norm bound on `zfWeightEval` under bounded `H` and `|s₀| ≤ 1`. -/
theorem norm_zfWeightEval_le {K n : ℕ} (hK : 5 ≤ K) {B_H : ℝ} (hBH : 0 ≤ B_H)
    {s₀ : Fin n → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K n} (hH : ∀ t e, ‖H t e‖ ≤ B_H)
    (t : Fin n) (s : StreamIdx K) (u : {x : Fin K // x ∈ s.2.1.2}) :
    ‖zfWeightEval s₀ H t s u‖ ≤ zfWeightNormBound K B_H := by
  rw [zfWeightEval_def, zfVecPoly_def, zfWeightNormBound_def]
  have hval := mem_precodingPairs_valid hK s.1.2 s.2.2
  have hn : (sortedNodes (zfNodeSet K s.1.1 s.2.1.1 s.2.1.2)).length = halfLoad K - 1 := by
    rw [length_sortedNodes, card_zfNodeSet hK s.1.2 s.2.2]
  have hlenT : (sortedNodes s.2.1.2).length = halfLoad K := by
    rw [length_sortedNodes, mem_rSubsets_iff.mp hval.2.2.1]
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hcard : (sortedNodes (zfNodeSet K s.1.1 s.2.1.1 s.2.1.2)).length + 1 =
      (sortedNodes s.2.1.2).length := by omega
  dsimp only
  rw [dite_eq_left hcard]
  simp only [map_mul, MvPolynomial.eval_X, schemeVarEval_inl, map_pow, map_neg, map_one,
    RingHom.map_det, RingHom.mapMatrix_apply, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  rw [← one_mul (((halfLoad K - 1).factorial : ℝ) * B_H ^ (halfLoad K - 1))]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one
  · simpa [Complex.norm_real] using hs₀ t s
  · rw [← hn]
    refine norm_det_le hBH fun a c ↦ ?_
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      MvPolynomial.eval_X, schemeVarEval_inr]
    exact hH t _

private lemma norm_eval_effectiveChannelPolyAll_le {K n : ℕ} (hK : 5 ≤ K) {B_H : ℝ} (hBH : 0 ≤ B_H)
    {s₀ : Fin n → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K n} (hH : ∀ t e, ‖H t e‖ ≤ B_H)
    (t : Fin n) (L : LSet K) (ι : EffCoeffIdx K L.1) :
    ‖MvPolynomial.eval (allSlotVar s₀ H t) (effectiveChannelPolyAll ℂ K L ι)‖ ≤
      effCoeffNormBound K B_H := by
  rw [effectiveChannelPolyAll_def, MvPolynomial.eval_rename, allSlotVar_comp_liftSchemeVar,
    effectiveChannelPoly_apply, map_mul, MvPolynomial.eval_X, schemeVarEval_inl,
    RingHom.map_det, RingHom.mapMatrix_apply, effectiveChannelMinorMatrix_def, norm_mul,
    effCoeffNormBound_def]
  have hval := mem_precodingPairs_valid hK L.2 ι.1.2
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hn1 : (sortedNodes (zfNodeSet K L.1 ι.1.1.1 ι.1.1.2)).length + 1 = halfLoad K := by
    rw [length_sortedNodes, card_zfNodeSet hK L.2 ι.1.2]
    omega
  have hlenT : (sortedNodes ι.1.1.2).length = halfLoad K := by
    rw [length_sortedNodes, mem_rSubsets_iff.mp hval.2.2.1]
  have hp' : ι.2.1 ∉ ι.1.1.2 := by
    rcases Finset.mem_insert.mp ι.2.2 with heq | hmem
    · rw [heq]; exact hval.2.2.2
    · exact Finset.disjoint_right.mp hval.2.1 hmem
  have hcond : (sortedNodes (zfNodeSet K L.1 ι.1.1.1 ι.1.1.2)).length + 1 =
      (sortedNodes ι.1.1.2).length ∧ ι.2.1 ∉ ι.1.1.2 := ⟨hn1.trans hlenT.symm, hp'⟩
  rw [dite_eq_left hcond]
  rw [← one_mul (((halfLoad K).factorial : ℝ) * B_H ^ halfLoad K)]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one
  · simpa [Complex.norm_real] using hs₀ t ⟨L, ι.1⟩
  · rw [← hn1]
    refine norm_det_le hBH fun a c ↦ ?_
    cases a using Fin.lastCases <;>
      simp only [Matrix.map_apply, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        MvPolynomial.eval_X, schemeVarEval_inr] <;>
      exact hH t _

private lemma norm_eval_cadambeJafarMonomial_le {K n : ℕ} (hK : 5 ≤ K) {B_H : ℝ} (hBH : 0 ≤ B_H)
    {s₀ : Fin n → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K n} (hH : ∀ t e, ‖H t e‖ ≤ B_H)
    (t : Fin n) (L : LSet K) {M : ℕ} (β : IntfEffIdx K L.1 → ℕ) (hβ : ∀ ι, β ι ≤ M) :
    ‖MvPolynomial.eval (allSlotVar s₀ H t) (cadambeJafarMonomial ℂ K L β)‖ ≤
      (max 1 (effCoeffNormBound K B_H)) ^ (intfCoeffCount K * M) := by
  rw [cadambeJafarMonomial_def, map_prod, ← card_intfEffIdx hK L, norm_prod]
  let B := max 1 (effCoeffNormBound K B_H)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hterm : ∀ ι : IntfEffIdx K L.1,
      ‖MvPolynomial.eval (allSlotVar s₀ H t) (effectiveChannelPolyAll ℂ K L ι.1 ^ β ι)‖ ≤
        B ^ M := by
    intro ι
    rw [map_pow, norm_pow]
    have h1 : ‖MvPolynomial.eval (allSlotVar s₀ H t) (effectiveChannelPolyAll ℂ K L ι.1)‖ ≤ B :=
      (norm_eval_effectiveChannelPolyAll_le hK hBH hs₀ hH t L ι.1).trans (le_max_right _ _)
    calc
      ‖MvPolynomial.eval (allSlotVar s₀ H t) (effectiveChannelPolyAll ℂ K L ι.1)‖ ^ β ι
          ≤ B ^ β ι := pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ ≤ B ^ M := pow_le_pow_right₀ hB1 (hβ ι)
  calc
    ∏ ι : IntfEffIdx K L.1,
        ‖MvPolynomial.eval (allSlotVar s₀ H t) (effectiveChannelPolyAll ℂ K L ι.1 ^ β ι)‖
        ≤ ∏ _ι : IntfEffIdx K L.1, B ^ M :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun ι _ ↦ hterm ι)
    _ = (B ^ M) ^ Fintype.card (IntfEffIdx K L.1) := by simp
    _ = B ^ (Fintype.card (IntfEffIdx K L.1) * M) := by rw [← pow_mul, mul_comm]

/-- Uniform entrywise norm bound on `iaPrecoderEntry` under bounded `H` and `|s₀| ≤ 1`. -/
theorem norm_iaPrecoderEntry_le {K n η : ℕ} (hK : 5 ≤ K) {B_H : ℝ} (hBH : 0 ≤ B_H)
    {s₀ : Fin n → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K n} (hH : ∀ t e, ‖H t e‖ ≤ B_H)
    (t : Fin n) (L : LSet K) (α : IntfEffIdx K L.1 → Fin η) :
    ‖iaPrecoderEntry s₀ H t L α‖ ≤ iaPrecoderNormBound K η B_H := by
  rw [iaPrecoderEntry_def, iaPrecoderNormBound_def]
  exact norm_eval_cadambeJafarMonomial_le hK hBH hs₀ hH t L _ fun ι ↦ (α ι).2.le

/-- Uniform entrywise norm bound on `rxMatrixEval` under bounded `H` and `|s₀| ≤ 1`. -/
theorem norm_rxMatrixEval_le {K η : ℕ} (hK : 5 ≤ K) {B_H : ℝ} (hBH : 0 ≤ B_H)
    {s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K (iaBlockLen K η)} (hH : ∀ t e, ‖H t e‖ ≤ B_H)
    (k : Fin K) (t j : Fin (iaBlockLen K η)) :
    ‖rxMatrixEval hK s₀ H k t j‖ ≤ rxMatrixNormBound K η B_H := by
  rw [rxMatrixEval_apply, rxMatrixNormBound_def]
  let B := max 1 (effCoeffNormBound K B_H)
  have hB1 : 1 ≤ B := le_max_left _ _
  rcases hcol : (rxColEquiv hK k).symm j with ⟨⟨s, hs⟩, α⟩ | ⟨⟨L, hkL⟩, ⟨β, hβ⟩⟩
  · rw [rxColPoly_inl, map_mul, norm_mul, pow_succ']
    have h1 := (norm_eval_effectiveChannelPolyAll_le hK hBH hs₀ hH t s.1
      ⟨s.2, ⟨k, hs ▸ Finset.mem_insert_self _ _⟩⟩).trans (le_max_right 1 _)
    have h2 := norm_eval_cadambeJafarMonomial_le hK hBH hs₀ hH t s.1
      (fun ι ↦ (α ι).1) (fun ι ↦ (α ι).2.le)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  · rw [rxColPoly_inr]
    have h2 := norm_eval_cadambeJafarMonomial_le hK hBH hs₀ hH t L
      (fun ι ↦ (β ι).1) (fun ι ↦ Nat.le_of_lt_succ (β ι).2)
    exact h2.trans (pow_le_pow_right₀ hB1 (Nat.le_succ _))

/-- Uniform norm bound on `iaSlotTx` under bounded `H`, bounded symbols `xSym`, and `|s₀| ≤ 1`. -/
theorem norm_iaSlotTx_le {K n η : ℕ} (hK : 5 ≤ K) {B_H B_X : ℝ} (hBH : 0 ≤ B_H) (hBX : 0 ≤ B_X)
    {s₀ : Fin n → StreamIdx K → ℝ} (hs₀ : ∀ t s, |s₀ t s| ≤ 1)
    {H : ChannelRealization K n} (hH : ∀ t e, ‖H t e‖ ≤ B_H)
    {xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ}
    (hx : ∀ s α, ‖xSym s α‖ ≤ B_X) (u : Fin K) (t : Fin n) :
    ‖iaSlotTx s₀ H xSym u t‖ ≤ iaSlotTxGainBound K η B_H * B_X := by
  rw [iaSlotTx_def, iaSlotTxGainBound_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ s : {s : StreamIdx K // u ∈ s.2.1.2},
      ‖zfWeightEval s₀ H t s.1 ⟨u, s.2⟩ *
          ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
            iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α‖ ≤
        zfWeightNormBound K B_H * (((η ^ intfCoeffCount K : ℕ) : ℝ) *
          (iaPrecoderNormBound K η B_H * B_X)) := by
    intro s
    rw [norm_mul]
    have hzf := norm_zfWeightEval_le hK hBH hs₀ hH t s.1 ⟨u, s.2⟩
    have hprec : ‖∑ α : IntfEffIdx K s.1.1.1 → Fin η,
        iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α‖ ≤
        ((η ^ intfCoeffCount K : ℕ) : ℝ) * (iaPrecoderNormBound K η B_H * B_X) := by
      refine (norm_sum_le _ _).trans ?_
      have hcard : Fintype.card (IntfEffIdx K s.1.1.1 → Fin η) = η ^ intfCoeffCount K := by
        rw [Fintype.card_fun, Fintype.card_fin, card_intfEffIdx hK s.1.1]
      calc
        ∑ α : IntfEffIdx K s.1.1.1 → Fin η, ‖iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α‖
            ≤ ∑ _α : IntfEffIdx K s.1.1.1 → Fin η, (iaPrecoderNormBound K η B_H * B_X) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (norm_iaPrecoderEntry_le hK hBH hs₀ hH t s.1.1 α) (hx s.1 α)
            (norm_nonneg _) (by unfold iaPrecoderNormBound; positivity)
        _ = ((η ^ intfCoeffCount K : ℕ) : ℝ) * (iaPrecoderNormBound K η B_H * B_X) := by
          simp [hcard]
    exact mul_le_mul hzf hprec (norm_nonneg _) (by unfold zfWeightNormBound; positivity)
  have hstream_le :
      Fintype.card {s : StreamIdx K // u ∈ s.2.1.2} ≤
        K * (Nat.choose (K - 1) (interfCard K) * colCount K) := by
    rw [← card_streamIdx hK]
    exact Fintype.card_subtype_le _
  calc
    ∑ s : {s : StreamIdx K // u ∈ s.2.1.2},
        ‖zfWeightEval s₀ H t s.1 ⟨u, s.2⟩ *
            ∑ α : IntfEffIdx K s.1.1.1 → Fin η,
              iaPrecoderEntry s₀ H t s.1.1 α * xSym s.1 α‖
        ≤ ∑ _s : {s : StreamIdx K // u ∈ s.2.1.2},
            (zfWeightNormBound K B_H * (((η ^ intfCoeffCount K : ℕ) : ℝ) *
              (iaPrecoderNormBound K η B_H * B_X))) :=
      Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (Fintype.card {s : StreamIdx K // u ∈ s.2.1.2} : ℝ) *
          (zfWeightNormBound K B_H * (((η ^ intfCoeffCount K : ℕ) : ℝ) *
            (iaPrecoderNormBound K η B_H * B_X))) := by
      simp
    _ ≤ ((K * (Nat.choose (K - 1) (interfCard K) * colCount K) : ℕ) : ℝ) *
          (zfWeightNormBound K B_H * (((η ^ intfCoeffCount K : ℕ) : ℝ) *
            (iaPrecoderNormBound K η B_H * B_X))) := by
      refine mul_le_mul_of_nonneg_right (by exact_mod_cast hstream_le) ?_
      unfold zfWeightNormBound iaPrecoderNormBound
      positivity
    _ = ((K * (Nat.choose (K - 1) (interfCard K) * colCount K) : ℕ) : ℝ) *
          zfWeightNormBound K B_H * ((η ^ intfCoeffCount K : ℕ) : ℝ) *
            iaPrecoderNormBound K η B_H * B_X := by
      ring

private lemma measurable_eval_schemeVar {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (t : Fin n) (L : LSet K) (P : MvPolynomial (SchemeVar K L.1) ℂ) :
    Measurable fun H : ChannelRealization K n ↦
      MvPolynomial.eval (schemeVarEval s₀ H t L) P := by
  have hcomp :
      (fun H : ChannelRealization K n ↦ MvPolynomial.eval (schemeVarEval s₀ H t L) P) =
        (fun x : SchemeVar K L.1 → ℂ ↦ MvPolynomial.eval x P) ∘
          (fun H : ChannelRealization K n ↦ schemeVarEval s₀ H t L) := rfl
  rw [hcomp]
  refine (MvPolynomial.measurable_eval P).comp (measurable_pi_iff.mpr ?_)
  rintro (b | e)
  · simp [schemeVarEval]
  · simp only [schemeVarEval_inr]
    exact (measurable_pi_apply e).comp (measurable_pi_apply t)

private lemma measurable_eval_allSlotVar {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (t : Fin n) (P : MvPolynomial (AllSchemeVar K) ℂ) :
    Measurable fun H : ChannelRealization K n ↦
      MvPolynomial.eval (allSlotVar s₀ H t) P := by
  have hcomp :
      (fun H : ChannelRealization K n ↦ MvPolynomial.eval (allSlotVar s₀ H t) P) =
        (fun x : AllSchemeVar K → ℂ ↦ MvPolynomial.eval x P) ∘
          (fun H : ChannelRealization K n ↦ allSlotVar s₀ H t) := rfl
  rw [hcomp]
  refine (MvPolynomial.measurable_eval P).comp (measurable_pi_iff.mpr ?_)
  rintro (s | e)
  · simp [allSlotVar]
  · simp only [allSlotVar_inr]
    exact (measurable_pi_apply e).comp (measurable_pi_apply t)

/-- Measurability of `zfWeightEval` in the channel realization `H`. -/
theorem measurable_zfWeightEval {K n : ℕ} (s₀ : Fin n → StreamIdx K → ℝ) (t : Fin n)
    (s : StreamIdx K) (u : {x : Fin K // x ∈ s.2.1.2}) :
    Measurable fun H : ChannelRealization K n ↦ zfWeightEval s₀ H t s u := by
  simp_rw [zfWeightEval_def]
  exact measurable_eval_schemeVar s₀ t s.1 _

/-- Measurability of `iaPrecoderEntry` in the channel realization `H`. -/
theorem measurable_iaPrecoderEntry {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ) (t : Fin n)
    (L : LSet K) (α : IntfEffIdx K L.1 → Fin η) :
    Measurable fun H : ChannelRealization K n ↦ iaPrecoderEntry s₀ H t L α := by
  simp_rw [iaPrecoderEntry_def]
  exact measurable_eval_allSlotVar s₀ t _

/-- Slot-wise measurability of `iaSlotTx` in the channel realization `H`. -/
theorem measurable_iaSlotTx {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ) (u : Fin K) (t : Fin n) :
    Measurable fun H : ChannelRealization K n ↦ iaSlotTx s₀ H xSym u t := by
  simp_rw [iaSlotTx_def]
  refine Finset.measurable_sum _ fun s _ ↦ ?_
  refine (measurable_zfWeightEval s₀ t s.1 ⟨u, s.2⟩).mul ?_
  refine Finset.measurable_sum _ fun α _ ↦ ?_
  exact (measurable_iaPrecoderEntry s₀ t s.1.1 α).mul measurable_const

/-- Vector-valued measurability of `iaSlotTx` in the channel realization `H`. -/
theorem measurable_iaSlotTx_vec {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ) (u : Fin K) :
    Measurable fun H : ChannelRealization K n ↦ fun t : Fin n ↦ iaSlotTx s₀ H xSym u t :=
  measurable_pi_iff.mpr fun t ↦ measurable_iaSlotTx s₀ xSym u t

/-- Slot-wise measurability of `knownAtRxTerm` in the channel realization `H`. -/
theorem measurable_knownAtRxTerm {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ) (k : Fin K) (t : Fin n) :
    Measurable fun H : ChannelRealization K n ↦ knownAtRxTerm s₀ H xSym k t := by
  simp_rw [knownAtRxTerm_def]
  refine Finset.measurable_sum _ fun s _ ↦ Measurable.mul ?_ ?_
  · refine Finset.measurable_sum _ fun u _ ↦ ?_
    have hH_meas : Measurable fun H : ChannelRealization K n ↦
        H t (⟨(k, u.1), u.2.2.symm⟩ : OffDiagPair K) :=
      (measurable_pi_apply (⟨(k, u.1), u.2.2.symm⟩ : OffDiagPair K)).comp
        (measurable_pi_apply t)
    exact hH_meas.mul (measurable_zfWeightEval s₀ t s.1 ⟨u.1, u.2.1⟩)
  · refine Finset.measurable_sum _ fun α _ ↦ ?_
    exact (measurable_iaPrecoderEntry s₀ t s.1.1 α).mul measurable_const

/-- Vector-valued measurability of `knownAtRxTerm` in the channel realization `H`. -/
theorem measurable_knownAtRxTerm_vec {K n η : ℕ} (s₀ : Fin n → StreamIdx K → ℝ)
    (xSym : ∀ s : StreamIdx K, (IntfEffIdx K s.1.1 → Fin η) → ℂ) (k : Fin K) :
    Measurable fun H : ChannelRealization K n ↦ fun t : Fin n ↦ knownAtRxTerm s₀ H xSym k t :=
  measurable_pi_iff.mpr fun t ↦ measurable_knownAtRxTerm s₀ xSym k t

/-- Entrywise measurability of `rxMatrixEval` in the channel realization `H`. -/
theorem measurable_rxMatrixEval_entry {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (k : Fin K) (t j : Fin (iaBlockLen K η)) :
    Measurable fun H : ChannelRealization K (iaBlockLen K η) ↦ rxMatrixEval hK s₀ H k t j := by
  simp_rw [rxMatrixEval_apply]
  exact measurable_eval_allSlotVar s₀ t _

/-- Matrix-valued measurability of `rxMatrixEval` in the channel realization `H`. -/
theorem measurable_rxMatrixEval {K η : ℕ} (hK : 5 ≤ K)
    (s₀ : Fin (iaBlockLen K η) → StreamIdx K → ℝ) (k : Fin K) :
    Measurable fun H : ChannelRealization K (iaBlockLen K η) ↦ rxMatrixEval hK s₀ H k :=
  Matrix.measurable_iff.mpr fun t j ↦ measurable_rxMatrixEval_entry hK s₀ k t j

end Papers.arxiv_2601_11844
