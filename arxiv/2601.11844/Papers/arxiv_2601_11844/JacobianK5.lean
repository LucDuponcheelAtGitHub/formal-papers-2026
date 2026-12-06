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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2601_11844.PrecodingScheme
public import TauCeti.RingTheory.MvPolynomial.Dominant

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Analytical Jacobian Proof and Section IV-C Block Analysis for K = 5

Formalizes Section IV-C of `arXiv:2601.11844v1` for $\mathsf{K} = 5$, $\mathsf{r} = 2$, and
$\mathcal{L}_0 = \{4\}$ (1-indexed $\{5\}$): the $2\times 2$ minor expansion of post-ZF effective
channel polynomials, the diagonal structure of $\partial \mathbf{g} / \partial \mathbf{s}$ and
its Schur-complement elimination to $\mathbf{J}_h$, the explicit groupings
$\mathbf{G}_1,\dots,\mathbf{G}_4$ and $\mathbf{h}_1,\dots,\mathbf{h}_4$, structural zero blocks
$\mathbf{J}_{32} = \mathbf{J}_{34} = \mathbf{J}_{42} = \mathbf{J}_{43} = 0$, the exact
symbolic block $\mathbf{J}_{22}$, the sign/denominator discrepancy in
Eqs. (27)–(30), and algebraic independence over every characteristic-zero
integral domain `R` (`ℂ`, `ℚ`, `ℤ`).

## Main declarations

- `jacobiMatrixAt_effectiveChannelPoly_inl`, `jacobiMatrixAt_map_effectiveChannelPoly`,
  `algebraicIndependent_of_map_injective`, `mulVec_surjective_of_submatrix_det_ne_zero`: general
  Jacobian partial-derivative, base-change, and submatrix surjectivity bridges.
- `K5GroupIdx`, `k5PairEquiv`, `k5CoeffEquiv`, `k5ChannelLink`, `k5SelectedCol`: explicit
  block-partitioned enumeration of $\mathcal{B}_5$ ($\mathbf{G}_1,\dots,\mathbf{G}_4$) and
  $\mathbf{h}_1,\dots,\mathbf{h}_4$.
- `k5ReducedChannelBlock`, `k5ReducedChannelBlock_zero_blocks`, `k5J22_eq_exact`: reduced channel
  Jacobian $\mathbf{J}_h$, exact zero blocks, and exact $\mathbf{J}_{22}$ formulas.
- `eq_sd_sign_discrepancy_K5`: exact analysis of Eqs. (27)–(30) under equation
  (17)'s minor sign convention together with admissible realizations in $[-1, 1]$.
- `algebraicIndependent_effectiveChannelPoly_K5`: full algebraic independence for $\mathsf{K} = 5$
  over any `[CommRing R] [IsDomain R] [CharZero R]`.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-C.1, equations (7)–(17) (lines 492–559): `det_effectiveChannelMinorMatrix_K5`.
- Section IV-C.2 (lines 560–763): `jacobiMatrixAt_effectiveChannelPoly_inl`,
  `k5ReducedChannelBlock`, `k5ReducedChannelBlock_zero_blocks`, `k5J22_eq_exact`,
  `eq_sd_sign_discrepancy_K5`, `algebraicIndependent_effectiveChannelPoly_K5`.

## Formalization Notes

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-C.2, Eq. (24) (lines 692–700) and Eqs. (27)–(30)
  (lines 749–754): under equation (17)'s minor sign convention (`μ_{(i,p'),(p1,p2)} =
  h_{i,p1} h_{p',p2} - h_{i,p2} h_{p',p1}` for `p1 < p2`), Eqs. (27)–(30)
  cyclically permute the four denominators `(h_{23}-h_{24}, h_{31}-h_{34}, h_{41}-h_{42},
  h_{12}-h_{13})` across rows 1–4, and making the superdiagonal of $\mathbf{J}_{22}$ vanish at
  $s = 1, h_{5,\cdot} = 1$ while keeping all interference $s$-pivots nonzero forces
  $\mathbf{h}_1 = 0$ rather than free nonzero values. Theorem `eq_sd_sign_discrepancy_K5` proves
  both facts and exhibits an admissible realization `vSdK5` in $[0, 1] \subseteq [-1, 1]$
  satisfying Eqs. (27)–(30) with nonzero pivots where every superdiagonal
  entry of $\mathbf{J}_{22}$ is nonzero, alongside the repaired realization `vK5Rat` with
  $\mathbf{h}_1 = 0$ where $\mathbf{J}_{22}$ is diagonal and $\det \mathbf{J} \neq 0$.
-/

public section

namespace Papers.arxiv_2601_11844

open MvPolynomial

/-! ### 1. General Jacobian Partial Derivatives, Base Change, and Submatrix Surjectivity -/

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

private lemma pderiv_inl_det_effectiveChannelMinorMatrix {R : Type*} [CommRing R] {K : ℕ}
    {L : Finset (Fin K)} (b b' : PrecodingPairIdx K L) (p' : Fin K) :
    MvPolynomial.pderiv (Sum.inl b' : SchemeVar K L)
      (Matrix.det (effectiveChannelMinorMatrix R b p')) = 0 := by
  rw [Matrix.det_apply', map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, ← map_intCast (MvPolynomial.C : R →+* _), MvPolynomial.pderiv_C,
    zero_mul, zero_add]
  suffices hprod : ∀ s : Finset (Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1)),
      MvPolynomial.pderiv (Sum.inl b' : SchemeVar K L)
        (∏ i ∈ s, effectiveChannelMinorMatrix R b p' (σ i) i) = 0 by
    rw [hprod Finset.univ, mul_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, ih, mul_zero, add_zero]
    suffices hentry : MvPolynomial.pderiv (Sum.inl b' : SchemeVar K L)
        (effectiveChannelMinorMatrix R b p' (σ i) i) = 0 by
      rw [hentry, zero_mul]
    rw [effectiveChannelMinorMatrix_def]
    split_ifs with h
    · cases σ i using Fin.lastCases <;> simp
    · simp

/-- Each scalar variable $s_{k, \mathcal{T}}$ (`Sum.inl b'`) enters only the polynomials
$g^{(p')}_{k, \mathcal{T}}$ with $b = b'$, with derivative equal to the corresponding minor
determinant $\det M_{(k, \mathcal{T}), p'}$. -/
theorem jacobiMatrixAt_effectiveChannelPoly_inl {R : Type*} [CommRing R] {K : ℕ}
    {L : Finset (Fin K)} (v : SchemeVar K L → R) (idx : EffCoeffIdx K L)
    (b' : PrecodingPairIdx K L) :
    TauCeti.jacobiMatrixAt (effectiveChannelPoly R K L) v idx (Sum.inl b') =
      if b' = idx.1 then
        MvPolynomial.eval v (Matrix.det (effectiveChannelMinorMatrix R idx.1 idx.2.1))
      else 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, effectiveChannelPoly_apply, MvPolynomial.pderiv_mul,
    pderiv_inl_det_effectiveChannelMinorMatrix, mul_zero, add_zero, MvPolynomial.pderiv_X,
    map_mul]
  by_cases hb : b' = idx.1
  · simp [hb]
  · simp [hb, Ne.symm hb]

/-- The Jacobian matrix of `effectiveChannelPoly` commutes with ring homomorphisms applied to the
evaluation point. -/
theorem jacobiMatrixAt_map_effectiveChannelPoly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (K : ℕ) (L : Finset (Fin K)) (v : SchemeVar K L → R) :
    TauCeti.jacobiMatrixAt (effectiveChannelPoly S K L) (f ∘ v) =
      (TauCeti.jacobiMatrixAt (effectiveChannelPoly R K L) v).map f := by
  ext idx w
  simp only [TauCeti.jacobiMatrixAt_apply, Matrix.map_apply, ← map_effectiveChannelPoly f,
    MvPolynomial.pderiv_map, MvPolynomial.eval_map, Function.comp_def]
  exact (MvPolynomial.eval₂_comp f v _).symm

/-- Algebraic independence descends along any injective ring homomorphism. -/
theorem algebraicIndependent_of_map_injective {R S ι σ : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) {p : ι → MvPolynomial σ R}
    (hp : AlgebraicIndependent S (MvPolynomial.map f ∘ p)) :
    AlgebraicIndependent R p := by
  refine algebraicIndependent_iff.2 fun q hq ↦ ?_
  have hmap_aeval : ∀ r : MvPolynomial ι R,
      MvPolynomial.map f (MvPolynomial.aeval p r) =
        MvPolynomial.aeval (MvPolynomial.map f ∘ p) (MvPolynomial.map f r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.aeval_X, ha, MvPolynomial.map_X, Function.comp_apply]
  have hzero : MvPolynomial.aeval (MvPolynomial.map f ∘ p) (MvPolynomial.map f q) = 0 := by
    rw [← hmap_aeval, hq, map_zero]
  have hq0 : MvPolynomial.map f q = 0 := hp.eq_zero_of_aeval_eq_zero _ hzero
  exact MvPolynomial.map_injective f hf (hq0.trans (map_zero _).symm)

/-- Over a field, a matrix has surjective `mulVec` whenever some square submatrix indexed by an
equivalence on the rows has nonzero determinant. -/
theorem mulVec_surjective_of_submatrix_det_ne_zero {F α ι σ : Type*} [Field F] [Fintype α]
    [Fintype σ] [DecidableEq α] {J : Matrix ι σ F} (rows : α ≃ ι)
    (cols : α → σ) (hdet : (J.submatrix rows cols).det ≠ 0) :
    J.mulVec.Surjective := by
  classical
  have hunit : IsUnit (J.submatrix rows cols) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
  have hsurj : (J.submatrix rows cols).mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  intro y
  obtain ⟨w, hw⟩ := hsurj (y ∘ rows)
  refine ⟨fun v ↦ ∑ c : α, if cols c = v then w c else 0, funext fun idx ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ c : α, ∑ v : σ, J idx v * (if cols c = v then w c else 0) =
      J idx (cols c) * w c := by
    intro c
    simp [mul_ite, Finset.sum_ite_eq]
  simp_rw [hsum]
  have hrow := congrFun hw (rows.symm idx)
  simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hrow

/-! ### 2. Explicit Section IV-C Groupings for `K = 5`, `L₀ = {4}` -/

lemma canonicalInterfSet_5_eq : canonicalInterfSet 5 = {4} := by
  decide

/-- Index type partitioning the $12$ pairs of $\mathcal{B}_5$ into the four groups
$\mathbf{G}_1$ (`Fin 4`), $\mathbf{G}_2$ (`Fin 4`), $\mathbf{G}_3$ (`Fin 2`), and
$\mathbf{G}_4$ (`Fin 2`) from Section IV-C. -/
abbrev K5GroupIdx : Type :=
  Fin 4 ⊕ Fin 4 ⊕ Fin 2 ⊕ Fin 2

/-- Explicit $12$ pairs $(k, \mathcal{T})$ in $\mathcal{B}_5$ ordered by
$\mathbf{G}_1, \mathbf{G}_2, \mathbf{G}_3, \mathbf{G}_4$. -/
@[expose]
def k5GroupPair : K5GroupIdx → Fin 5 × Finset (Fin 5)
  | Sum.inl 0 => (0, {1, 2})
  | Sum.inl 1 => (1, {2, 3})
  | Sum.inl 2 => (2, {0, 3})
  | Sum.inl 3 => (3, {0, 1})
  | Sum.inr (Sum.inl 0) => (0, {2, 3})
  | Sum.inr (Sum.inl 1) => (1, {0, 3})
  | Sum.inr (Sum.inl 2) => (2, {0, 1})
  | Sum.inr (Sum.inl 3) => (3, {1, 2})
  | Sum.inr (Sum.inr (Sum.inl 0)) => (1, {0, 2})
  | Sum.inr (Sum.inr (Sum.inl 1)) => (3, {0, 2})
  | Sum.inr (Sum.inr (Sum.inr 0)) => (0, {1, 3})
  | Sum.inr (Sum.inr (Sum.inr 1)) => (2, {1, 3})

private lemma k5GroupPair_mem (g : K5GroupIdx) :
    k5GroupPair g ∈ precodingPairs 5 (canonicalInterfSet 5) := by
  rw [tableII_K5_eq]
  revert g
  decide

private lemma k5GroupPair_inj : Function.Injective k5GroupPair := by
  have hinj : ∀ a b : K5GroupIdx, k5GroupPair a = k5GroupPair b → a = b := by
    decide
  exact fun _ _ h ↦ hinj _ _ h

private lemma k5Pair_bijective :
    Function.Bijective (fun g : K5GroupIdx ↦
      (⟨k5GroupPair g, k5GroupPair_mem g⟩ : PrecodingPairIdx 5 (canonicalInterfSet 5))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦
    k5GroupPair_inj (congrArg Subtype.val h), ?_⟩
  rw [Fintype.card_coe, card_precodingPairs (by decide) (canonicalInterfSet_mem_rSubsets 5)]
  decide

/-- Equivalence between `K5GroupIdx` and `PrecodingPairIdx 5 (canonicalInterfSet 5)`. -/
noncomputable def k5PairEquiv : K5GroupIdx ≃ PrecodingPairIdx 5 (canonicalInterfSet 5) :=
  Equiv.ofBijective _ k5Pair_bijective

private lemma k5PairEquiv_coe (g : K5GroupIdx) : (k5PairEquiv g).1 = k5GroupPair g := by
  rfl

/-- Unique zero-forcing node $i \in [\mathsf{K}] \setminus (\mathcal{T} \cup \{k, 5\})$ for
each pair in $\mathcal{B}_5$. -/
@[expose]
def k5ZFNode : K5GroupIdx → Fin 5
  | Sum.inl 0 => 3
  | Sum.inl 1 => 0
  | Sum.inl 2 => 1
  | Sum.inl 3 => 2
  | Sum.inr (Sum.inl 0) => 1
  | Sum.inr (Sum.inl 1) => 2
  | Sum.inr (Sum.inl 2) => 3
  | Sum.inr (Sum.inl 3) => 0
  | Sum.inr (Sum.inr (Sum.inl 0)) => 3
  | Sum.inr (Sum.inr (Sum.inl 1)) => 1
  | Sum.inr (Sum.inr (Sum.inr 0)) => 2
  | Sum.inr (Sum.inr (Sum.inr 1)) => 0

/-- Smaller transmitter node $p_1$ in $\mathcal{T} = \{p_1, p_2\}$ for each pair in
$\mathcal{B}_5$. -/
@[expose]
def k5TxFirst : K5GroupIdx → Fin 5
  | Sum.inl 0 => 1
  | Sum.inl 1 => 2
  | Sum.inl 2 => 0
  | Sum.inl 3 => 0
  | Sum.inr (Sum.inl 0) => 2
  | Sum.inr (Sum.inl 1) => 0
  | Sum.inr (Sum.inl 2) => 0
  | Sum.inr (Sum.inl 3) => 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr _)) => 1

/-- Larger transmitter node $p_2$ in $\mathcal{T} = \{p_1, p_2\}$ for each pair in
$\mathcal{B}_5$. -/
@[expose]
def k5TxSecond : K5GroupIdx → Fin 5
  | Sum.inl 0 => 2
  | Sum.inl 1 => 3
  | Sum.inl 2 => 3
  | Sum.inl 3 => 1
  | Sum.inr (Sum.inl 0) => 3
  | Sum.inr (Sum.inl 1) => 3
  | Sum.inr (Sum.inl 2) => 1
  | Sum.inr (Sum.inl 3) => 2
  | Sum.inr (Sum.inr (Sum.inl _)) => 2
  | Sum.inr (Sum.inr (Sum.inr _)) => 3

/-- The $12$ selected channel variables partitioned into
$\mathbf{h}_1 = (h_{12}, h_{23}, h_{34}, h_{41})$,
$\mathbf{h}_2 = (h_{13}, h_{24}, h_{31}, h_{42})$,
$\mathbf{h}_3 = (h_{21}, h_{43})$, and
$\mathbf{h}_4 = (h_{32}, h_{14})$ (0-indexed). -/
@[expose]
def k5ChannelLink : K5GroupIdx → OffDiagPair 5
  | Sum.inl 0 => ⟨(0, 1), by decide⟩
  | Sum.inl 1 => ⟨(1, 2), by decide⟩
  | Sum.inl 2 => ⟨(2, 3), by decide⟩
  | Sum.inl 3 => ⟨(3, 0), by decide⟩
  | Sum.inr (Sum.inl 0) => ⟨(0, 2), by decide⟩
  | Sum.inr (Sum.inl 1) => ⟨(1, 3), by decide⟩
  | Sum.inr (Sum.inl 2) => ⟨(2, 0), by decide⟩
  | Sum.inr (Sum.inl 3) => ⟨(3, 1), by decide⟩
  | Sum.inr (Sum.inr (Sum.inl 0)) => ⟨(1, 0), by decide⟩
  | Sum.inr (Sum.inr (Sum.inl 1)) => ⟨(3, 2), by decide⟩
  | Sum.inr (Sum.inr (Sum.inr 0)) => ⟨(2, 1), by decide⟩
  | Sum.inr (Sum.inr (Sum.inr 1)) => ⟨(0, 3), by decide⟩

private lemma k5Four_mem_insert (b : PrecodingPairIdx 5 (canonicalInterfSet 5)) :
    (4 : Fin 5) ∈ insert b.1.1 (canonicalInterfSet 5) :=
  Finset.mem_insert_of_mem (by rw [canonicalInterfSet_5_eq]; exact Finset.mem_singleton_self 4)

private lemma k5Pair_fst_ne_four (b : PrecodingPairIdx 5 (canonicalInterfSet 5)) :
    b.1.1 ≠ 4 := by
  have hkL := (mem_precodingPairs_valid (by decide) (canonicalInterfSet_mem_rSubsets 5) b.2).1
  intro h4
  apply hkL
  rw [h4, canonicalInterfSet_5_eq]
  exact Finset.mem_singleton_self 4

private lemma mem_canonicalInterfSet_5_iff (x : Fin 5) :
    x ∈ canonicalInterfSet 5 ↔ x = 4 := by
  revert x
  decide

private lemma k5Mem_insert_pair_iff (b : PrecodingPairIdx 5 (canonicalInterfSet 5)) (p' : Fin 5) :
    p' ∈ insert b.1.1 (canonicalInterfSet 5) ↔ p' = b.1.1 ∨ p' = 4 := by
  rw [Finset.mem_insert, mem_canonicalInterfSet_5_iff]

/-- Partition of the $24$ effective channel coefficients into the $12$ interference coefficients
$g^{(5)}_{k, \mathcal{T}}$ (`Sum.inl`) and the $12$ useful coefficients $g^{(k)}_{k, \mathcal{T}}$
(`Sum.inr`). -/
noncomputable def k5CoeffEquiv :
    K5GroupIdx ⊕ K5GroupIdx ≃ EffCoeffIdx 5 (canonicalInterfSet 5) where
  toFun
    | Sum.inl g => ⟨k5PairEquiv g, ⟨4, k5Four_mem_insert (k5PairEquiv g)⟩⟩
    | Sum.inr g => ⟨k5PairEquiv g, ⟨(k5PairEquiv g).1.1, Finset.mem_insert_self _ _⟩⟩
  invFun idx :=
    if idx.2.1 = 4 then Sum.inl (k5PairEquiv.symm idx.1) else Sum.inr (k5PairEquiv.symm idx.1)
  left_inv x := by
    rcases x with g | g
    · simp [k5PairEquiv.symm_apply_apply]
    · have hk4 : (k5PairEquiv g).1.1 ≠ 4 := k5Pair_fst_ne_four (k5PairEquiv g)
      simp [hk4, k5PairEquiv.symm_apply_apply]
  right_inv idx := by
    rcases idx with ⟨b, ⟨p', hp'⟩⟩
    rcases (k5Mem_insert_pair_iff b p').mp hp' with rfl | rfl
    · have hk4 : b.1.1 ≠ 4 := k5Pair_fst_ne_four b
      simp only [hk4, ↓reduceIte]
      have hb : k5PairEquiv (k5PairEquiv.symm b) = b := k5PairEquiv.apply_symm_apply b
      refine Sigma.ext hb ?_
      exact (Subtype.heq_iff_coe_eq (fun y ↦ by dsimp only; rw [hb])).mpr (by rw [hb])
    · simp only [↓reduceIte]
      have hb : k5PairEquiv (k5PairEquiv.symm b) = b := k5PairEquiv.apply_symm_apply b
      refine Sigma.ext hb ?_
      exact (Subtype.heq_iff_coe_eq (fun y ↦ by dsimp only; rw [hb])).mpr rfl

/-- The $24$ selected columns $(\mathbf{s}, \mathbf{h}_1, \mathbf{h}_2, \mathbf{h}_3,
\mathbf{h}_4)$ of the $\mathsf{K} = 5$ Jacobian matrix. -/
noncomputable def k5SelectedCol : K5GroupIdx ⊕ K5GroupIdx → SchemeVar 5 (canonicalInterfSet 5)
  | Sum.inl g => Sum.inl (k5PairEquiv g)
  | Sum.inr c => Sum.inr (k5ChannelLink c)

/-! ### 3. Exact $2 \times 2$ Minor Expansion and Section IV-C Block Structure -/

private lemma k5SortedZF_eq (g : K5GroupIdx) :
    sortedNodes (zfNodeSet 5 (canonicalInterfSet 5) (k5GroupPair g).1 (k5GroupPair g).2) =
      [k5ZFNode g] := by
  have h : ∀ x : K5GroupIdx,
      sortedNodes (zfNodeSet 5 (canonicalInterfSet 5) (k5GroupPair x).1 (k5GroupPair x).2) =
        [k5ZFNode x] := by
    decide
  exact h g

private lemma k5SortedTx_eq (g : K5GroupIdx) :
    sortedNodes (k5GroupPair g).2 = [k5TxFirst g, k5TxSecond g] := by
  have h : ∀ x : K5GroupIdx, sortedNodes (k5GroupPair x).2 = [k5TxFirst x, k5TxSecond x] := by
    decide
  exact h g

lemma k5ZF_ne_txFirst (g : K5GroupIdx) : k5ZFNode g ≠ k5TxFirst g := by
  have h : ∀ x : K5GroupIdx, k5ZFNode x ≠ k5TxFirst x := by decide
  exact h g

lemma k5ZF_ne_txSecond (g : K5GroupIdx) : k5ZFNode g ≠ k5TxSecond g := by
  have h : ∀ x : K5GroupIdx, k5ZFNode x ≠ k5TxSecond x := by decide
  exact h g

lemma k5Four_ne_txFirst (g : K5GroupIdx) : (4 : Fin 5) ≠ k5TxFirst g := by
  have h : ∀ x : K5GroupIdx, (4 : Fin 5) ≠ k5TxFirst x := by decide
  exact h g

lemma k5Four_ne_txSecond (g : K5GroupIdx) : (4 : Fin 5) ≠ k5TxSecond g := by
  have h : ∀ x : K5GroupIdx, (4 : Fin 5) ≠ k5TxSecond x := by decide
  exact h g

lemma k5Four_notMem_tx (g : K5GroupIdx) : (4 : Fin 5) ∉ (k5GroupPair g).2 := by
  have h : ∀ x : K5GroupIdx, (4 : Fin 5) ∉ (k5GroupPair x).2 := by decide
  exact h g

lemma k5Head_ne_txFirst (g : K5GroupIdx) : (k5GroupPair g).1 ≠ k5TxFirst g := by
  have h : ∀ x : K5GroupIdx, (k5GroupPair x).1 ≠ k5TxFirst x := by decide
  exact h g

lemma k5Head_ne_txSecond (g : K5GroupIdx) : (k5GroupPair g).1 ≠ k5TxSecond g := by
  have h : ∀ x : K5GroupIdx, (k5GroupPair x).1 ≠ k5TxSecond x := by decide
  exact h g

lemma k5Head_notMem_tx (g : K5GroupIdx) : (k5GroupPair g).1 ∉ (k5GroupPair g).2 := by
  have h : ∀ x : K5GroupIdx, (k5GroupPair x).1 ∉ (k5GroupPair x).2 := by decide
  exact h g

private lemma det_effectiveChannelMinorMatrix_K5 (R : Type*) [CommRing R] (g : K5GroupIdx)
    (p' : Fin 5) (hp' : p' ∉ (k5GroupPair g).2) (hp1 : p' ≠ k5TxFirst g)
    (hp2 : p' ≠ k5TxSecond g) :
    Matrix.det (effectiveChannelMinorMatrix R (k5PairEquiv g) p') =
      X (Sum.inr ⟨(k5ZFNode g, k5TxFirst g), k5ZF_ne_txFirst g⟩) *
        X (Sum.inr ⟨(p', k5TxSecond g), hp2⟩) -
      X (Sum.inr ⟨(k5ZFNode g, k5TxSecond g), k5ZF_ne_txSecond g⟩) *
        X (Sum.inr ⟨(p', k5TxFirst g), hp1⟩) := by
  have hs : sortedNodes (zfNodeSet 5 (canonicalInterfSet 5) (k5PairEquiv g).1.1
      (k5PairEquiv g).1.2) = [k5ZFNode g] := k5SortedZF_eq g
  have ht : sortedNodes (k5PairEquiv g).1.2 = [k5TxFirst g, k5TxSecond g] := k5SortedTx_eq g
  have hcard : (sortedNodes (zfNodeSet 5 (canonicalInterfSet 5) (k5PairEquiv g).1.1
      (k5PairEquiv g).1.2)).length + 1 = (sortedNodes (k5PairEquiv g).1.2).length := by
    rw [hs, ht]
    rfl
  rw [effectiveChannelMinorMatrix_def]
  split_ifs with hif
  · let mLen := (sortedNodes (zfNodeSet 5 (canonicalInterfSet 5) (k5PairEquiv g).1.1
      (k5PairEquiv g).1.2)).length
    have hm1 : mLen = 1 := by
      dsimp only [mLen]
      rw [hs]
      rfl
    let eFin : Fin 2 ≃ Fin ((sortedNodes (zfNodeSet 5 (canonicalInterfSet 5)
        (k5PairEquiv g).1.1 (k5PairEquiv g).1.2)).length + 1) :=
      (Fin.castOrderIso (by omega)).toEquiv
    rw [← Matrix.det_reindex_self eFin.symm, Matrix.det_fin_two]
    have hz : (sortedNodes (zfNodeSet 5 (canonicalInterfSet 5) (k5PairEquiv g).1.1
        (k5PairEquiv g).1.2))[0]'(by rw [hs]; exact Nat.zero_lt_succ 0) = k5ZFNode g :=
      List.getElem_of_eq hs _
    have ht0 : (sortedNodes (k5PairEquiv g).1.2)[0]'(by
        rw [ht]; exact Nat.zero_lt_succ 1) = k5TxFirst g :=
      List.getElem_of_eq ht _
    have ht1 : (sortedNodes (k5PairEquiv g).1.2)[1]'(by
        rw [ht]; exact Nat.lt_succ_self 1) = k5TxSecond g :=
      List.getElem_of_eq ht _
    have hcast0 : eFin 0 = Fin.castSucc ⟨0, by rw [hs]; exact Nat.zero_lt_succ 0⟩ := by
      apply Fin.ext; rfl
    have hcast1 : eFin 1 = Fin.last (sortedNodes (zfNodeSet 5 (canonicalInterfSet 5)
        (k5PairEquiv g).1.1 (k5PairEquiv g).1.2)).length := by
      apply Fin.ext
      change 1 = mLen
      exact hm1.symm
    have hc0 : (Fin.castSucc (⟨0, by rw [hs]; exact Nat.zero_lt_succ 0⟩ :
        Fin (sortedNodes (zfNodeSet 5 (canonicalInterfSet 5)
          (k5PairEquiv g).1.1 (k5PairEquiv g).1.2)).length)).1 = 0 := rfl
    have hc1 : (Fin.last (sortedNodes (zfNodeSet 5 (canonicalInterfSet 5)
        (k5PairEquiv g).1.1 (k5PairEquiv g).1.2)).length).1 = 1 := hm1
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.of_apply,
      hcast0, hcast1, Fin.lastCases_castSucc, Fin.lastCases_last]
    congr 1
    · congr 1
      · congr 1; apply congrArg Sum.inr
        exact Subtype.ext (Prod.ext hz (by simpa only [hc0] using ht0))
      · congr 1; apply congrArg Sum.inr
        exact Subtype.ext (Prod.ext rfl (by simpa only [hc1] using ht1))
    · congr 1
      · congr 1; apply congrArg Sum.inr
        exact Subtype.ext (Prod.ext hz (by simpa only [hc1] using ht1))
      · congr 1; apply congrArg Sum.inr
        exact Subtype.ext (Prod.ext rfl (by simpa only [hc0] using ht0))
  · exact False.elim (hif ⟨hcard, hp'⟩)

private lemma k5Link_val {R : Type*} [CommRing R] (v : SchemeVar 5 (canonicalInterfSet 5) → R)
    (g : K5GroupIdx) (p' : Fin 5) (hp' : p' ∉ (k5GroupPair g).2) (hp1 : p' ≠ k5TxFirst g)
    (hp2 : p' ≠ k5TxSecond g) (e : OffDiagPair 5) :
    MvPolynomial.eval v (MvPolynomial.pderiv (Sum.inr e : SchemeVar 5 (canonicalInterfSet 5))
      (X (Sum.inl (k5PairEquiv g)) *
        Matrix.det (effectiveChannelMinorMatrix R (k5PairEquiv g) p'))) =
      v (Sum.inl (k5PairEquiv g)) *
        ((if e.1 = (k5ZFNode g, k5TxFirst g) then v (Sum.inr ⟨(p', k5TxSecond g), hp2⟩) else 0) +
         (if e.1 = (p', k5TxSecond g) then
            v (Sum.inr ⟨(k5ZFNode g, k5TxFirst g), k5ZF_ne_txFirst g⟩) else 0) -
        ((if e.1 = (k5ZFNode g, k5TxSecond g) then v (Sum.inr ⟨(p', k5TxFirst g), hp1⟩) else 0) +
         (if e.1 = (p', k5TxFirst g) then
            v (Sum.inr ⟨(k5ZFNode g, k5TxSecond g), k5ZF_ne_txSecond g⟩) else 0))) := by
  rw [det_effectiveChannelMinorMatrix_K5 R g p' hp' hp1 hp2, MvPolynomial.pderiv_mul]
  have hs0 : MvPolynomial.pderiv (Sum.inr e : SchemeVar 5 (canonicalInterfSet 5))
      (X (Sum.inl (k5PairEquiv g)) : MvPolynomial (SchemeVar 5 (canonicalInterfSet 5)) R) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by simp)
  rw [hs0, zero_mul, zero_add, map_mul, eval_X]
  congr 1
  simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
    Sum.inr.injEq, Subtype.ext_iff, map_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  simp only [apply_ite (MvPolynomial.eval v), eval_X, map_zero]
  have heq : ∀ p : Fin 5 × Fin 5, (p = e.1) = (e.1 = p) := fun p ↦ propext eq_comm
  simp only [heq]

/-- Evaluated $2\times 2$ minor $\mu_{(i, p'), \mathcal{T}}(v)$ matching equation (17). -/
@[expose]
def k5MinorEval {F : Type*} [CommRing F] (v : SchemeVar 5 (canonicalInterfSet 5) → F)
    (g : K5GroupIdx) (p' : Fin 5) (hp1 : p' ≠ k5TxFirst g) (hp2 : p' ≠ k5TxSecond g) : F :=
  v (Sum.inr ⟨(k5ZFNode g, k5TxFirst g), k5ZF_ne_txFirst g⟩) *
      v (Sum.inr ⟨(p', k5TxSecond g), hp2⟩) -
    v (Sum.inr ⟨(k5ZFNode g, k5TxSecond g), k5ZF_ne_txSecond g⟩) *
      v (Sum.inr ⟨(p', k5TxFirst g), hp1⟩)

private lemma eval_det_minor_eq_k5MinorEval {F : Type*} [CommRing F]
    (v : SchemeVar 5 (canonicalInterfSet 5) → F) (g : K5GroupIdx) (p' : Fin 5)
    (hp' : p' ∉ (k5GroupPair g).2) (hp1 : p' ≠ k5TxFirst g) (hp2 : p' ≠ k5TxSecond g) :
    MvPolynomial.eval v (Matrix.det (effectiveChannelMinorMatrix F (k5PairEquiv g) p')) =
      k5MinorEval v g p' hp1 hp2 := by
  rw [det_effectiveChannelMinorMatrix_K5 F g p' hp' hp1 hp2]
  simp [k5MinorEval]

/-- The $12 \times 12$ reduced channel Jacobian block $\mathbf{J}_h$ obtained after eliminating
$\partial \mathbf{g}_{\mathrm{use}} / \partial \mathbf{s}$ using
$\partial \mathbf{g}_{\mathrm{intf}} / \partial \mathbf{s}$ (Section IV-C, lines 600–625). -/
noncomputable def k5ReducedChannelBlock {F : Type*} [Field F]
    (v : SchemeVar 5 (canonicalInterfSet 5) → F) : Matrix K5GroupIdx K5GroupIdx F :=
  Matrix.of fun g c ↦
    let J := TauCeti.jacobiMatrixAt (effectiveChannelPoly F 5 (canonicalInterfSet 5)) v
    J (k5CoeffEquiv (Sum.inr g)) (k5SelectedCol (Sum.inr c)) -
      (k5MinorEval v g (k5GroupPair g).1 (k5Head_ne_txFirst g) (k5Head_ne_txSecond g) /
        k5MinorEval v g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g)) *
      J (k5CoeffEquiv (Sum.inl g)) (k5SelectedCol (Sum.inr c))

private lemma k5Reduced_apply {F : Type*} [Field F]
    (v : SchemeVar 5 (canonicalInterfSet 5) → F) (g c : K5GroupIdx) :
    k5ReducedChannelBlock v g c =
      TauCeti.jacobiMatrixAt (effectiveChannelPoly F 5 (canonicalInterfSet 5)) v
        (k5CoeffEquiv (Sum.inr g)) (Sum.inr (k5ChannelLink c)) -
      (k5MinorEval v g (k5GroupPair g).1 (k5Head_ne_txFirst g) (k5Head_ne_txSecond g) /
        k5MinorEval v g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g)) *
      TauCeti.jacobiMatrixAt (effectiveChannelPoly F 5 (canonicalInterfSet 5)) v
        (k5CoeffEquiv (Sum.inl g)) (Sum.inr (k5ChannelLink c)) := by
  rfl

private lemma k5_use_entry_eq {F : Type*} [CommRing F]
    (v : SchemeVar 5 (canonicalInterfSet 5) → F) (g c : K5GroupIdx) :
    TauCeti.jacobiMatrixAt (effectiveChannelPoly F 5 (canonicalInterfSet 5)) v
        (k5CoeffEquiv (Sum.inr g)) (Sum.inr (k5ChannelLink c)) =
      v (Sum.inl (k5PairEquiv g)) *
        ((if (k5ChannelLink c).1 = (k5ZFNode g, k5TxFirst g) then
            v (Sum.inr ⟨((k5GroupPair g).1, k5TxSecond g), k5Head_ne_txSecond g⟩) else 0) +
         (if (k5ChannelLink c).1 = ((k5GroupPair g).1, k5TxSecond g) then
            v (Sum.inr ⟨(k5ZFNode g, k5TxFirst g), k5ZF_ne_txFirst g⟩) else 0) -
        ((if (k5ChannelLink c).1 = (k5ZFNode g, k5TxSecond g) then
            v (Sum.inr ⟨((k5GroupPair g).1, k5TxFirst g), k5Head_ne_txFirst g⟩) else 0) +
         (if (k5ChannelLink c).1 = ((k5GroupPair g).1, k5TxFirst g) then
            v (Sum.inr ⟨(k5ZFNode g, k5TxSecond g), k5ZF_ne_txSecond g⟩) else 0))) := by
  rw [TauCeti.jacobiMatrixAt_apply, effectiveChannelPoly_apply]
  exact k5Link_val v g (k5GroupPair g).1 (k5Head_notMem_tx g) (k5Head_ne_txFirst g)
    (k5Head_ne_txSecond g) (k5ChannelLink c)

private lemma k5_intf_entry_eq {F : Type*} [CommRing F]
    (v : SchemeVar 5 (canonicalInterfSet 5) → F) (g c : K5GroupIdx) :
    TauCeti.jacobiMatrixAt (effectiveChannelPoly F 5 (canonicalInterfSet 5)) v
        (k5CoeffEquiv (Sum.inl g)) (Sum.inr (k5ChannelLink c)) =
      v (Sum.inl (k5PairEquiv g)) *
        ((if (k5ChannelLink c).1 = (k5ZFNode g, k5TxFirst g) then
            v (Sum.inr ⟨(4, k5TxSecond g), k5Four_ne_txSecond g⟩) else 0) +
         (if (k5ChannelLink c).1 = (4, k5TxSecond g) then
            v (Sum.inr ⟨(k5ZFNode g, k5TxFirst g), k5ZF_ne_txFirst g⟩) else 0) -
        ((if (k5ChannelLink c).1 = (k5ZFNode g, k5TxSecond g) then
            v (Sum.inr ⟨(4, k5TxFirst g), k5Four_ne_txFirst g⟩) else 0) +
         (if (k5ChannelLink c).1 = (4, k5TxFirst g) then
            v (Sum.inr ⟨(k5ZFNode g, k5TxSecond g), k5ZF_ne_txSecond g⟩) else 0))) := by
  rw [TauCeti.jacobiMatrixAt_apply, effectiveChannelPoly_apply]
  exact k5Link_val v g 4 (k5Four_notMem_tx g) (k5Four_ne_txFirst g)
    (k5Four_ne_txSecond g) (k5ChannelLink c)

/-- Structural zero blocks $\mathbf{J}_{32} = 0$, $\mathbf{J}_{34} = 0$, $\mathbf{J}_{42} = 0$,
and $\mathbf{J}_{43} = 0$ of $\mathbf{J}_h$ (Section IV-C, lines 731–742), holding identically
for all channel realizations. -/
theorem k5ReducedChannelBlock_zero_blocks {F : Type*} [Field F]
    (v : SchemeVar 5 (canonicalInterfSet 5) → F) :
    (∀ (i : Fin 2) (j : Fin 4),
      k5ReducedChannelBlock v (Sum.inr (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl j)) = 0) ∧
    (∀ (i : Fin 2) (j : Fin 2),
      k5ReducedChannelBlock v (Sum.inr (Sum.inr (Sum.inl i)))
        (Sum.inr (Sum.inr (Sum.inr j))) = 0) ∧
    (∀ (i : Fin 2) (j : Fin 4),
      k5ReducedChannelBlock v (Sum.inr (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inl j)) = 0) ∧
    (∀ (i : Fin 2) (j : Fin 2),
      k5ReducedChannelBlock v (Sum.inr (Sum.inr (Sum.inr i)))
        (Sum.inr (Sum.inr (Sum.inl j))) = 0) := by
  have hzero : ∀ g c : K5GroupIdx,
      (k5ChannelLink c).1 ≠ (k5ZFNode g, k5TxFirst g) →
      (k5ChannelLink c).1 ≠ (k5ZFNode g, k5TxSecond g) →
      (k5ChannelLink c).1 ≠ ((k5GroupPair g).1, k5TxFirst g) →
      (k5ChannelLink c).1 ≠ ((k5GroupPair g).1, k5TxSecond g) →
      (k5ChannelLink c).1 ≠ (4, k5TxFirst g) →
      (k5ChannelLink c).1 ≠ (4, k5TxSecond g) →
      k5ReducedChannelBlock v g c = 0 := by
    intro g c h1 h2 h3 h4 h5 h6
    rw [k5Reduced_apply, k5_use_entry_eq, k5_intf_entry_eq]
    simp [h1, h2, h3, h4, h5, h6]
  refine ⟨fun i j ↦ hzero _ _ ?_ ?_ ?_ ?_ ?_ ?_, fun i j ↦ hzero _ _ ?_ ?_ ?_ ?_ ?_ ?_,
    fun i j ↦ hzero _ _ ?_ ?_ ?_ ?_ ?_ ?_, fun i j ↦ hzero _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> decide

/-- Helper reading the channel link value $h_{a, b}(v)$ for $a \neq b$. -/
@[expose]
def hVal {F : Type*} (v : SchemeVar 5 (canonicalInterfSet 5) → F) (a b : Fin 5)
    (hab : a ≠ b) : F :=
  v (Sum.inr ⟨(a, b), hab⟩)

/-- Helper reading the precoding scalar $s_g(v)$ for $g \in \mathcal{B}_5$. -/
noncomputable def sVal {F : Type*} (v : SchemeVar 5 (canonicalInterfSet 5) → F)
    (g : K5GroupIdx) : F :=
  v (Sum.inl (k5PairEquiv g))

/-- Exact symbolic matrix for the diagonal block $\mathbf{J}_{22}$ under equation (17)'s minor
sign convention. -/
noncomputable def k5J22Exact {F : Type*} [Field F] (v : SchemeVar 5 (canonicalInterfSet 5) → F) :
    Matrix (Fin 4) (Fin 4) F
  | 0, 0 => -(sVal v (Sum.inr (Sum.inl 0))) * hVal v 1 3 (by decide)
  | 0, 1 => -(sVal v (Sum.inr (Sum.inl 0))) * hVal v 1 2 (by decide) *
      k5MinorEval v (Sum.inl 1) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _) /
      k5MinorEval v (Sum.inr (Sum.inl 0)) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _)
  | 1, 1 => sVal v (Sum.inr (Sum.inl 1)) * hVal v 2 0 (by decide)
  | 1, 2 => sVal v (Sum.inr (Sum.inl 1)) * hVal v 2 3 (by decide) *
      k5MinorEval v (Sum.inl 2) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _) /
      k5MinorEval v (Sum.inr (Sum.inl 1)) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _)
  | 2, 2 => -(sVal v (Sum.inr (Sum.inl 2))) * hVal v 3 1 (by decide)
  | 2, 3 => -(sVal v (Sum.inr (Sum.inl 2))) * hVal v 3 0 (by decide) *
      k5MinorEval v (Sum.inl 3) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _) /
      k5MinorEval v (Sum.inr (Sum.inl 2)) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _)
  | 3, 0 => -(sVal v (Sum.inr (Sum.inl 3))) * hVal v 0 1 (by decide) *
      k5MinorEval v (Sum.inl 0) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _) /
      k5MinorEval v (Sum.inr (Sum.inl 3)) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _)
  | 3, 3 => -(sVal v (Sum.inr (Sum.inl 3))) * hVal v 0 2 (by decide)
  | _, _ => 0

private lemma k5J22_entry_check {F : Type*} [Field F]
    (v : SchemeVar 5 (canonicalInterfSet 5) → F)
    (hpiv : ∀ i : Fin 4,
      k5MinorEval v (Sum.inr (Sum.inl i)) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _) ≠ 0)
    (r c : Fin 4) :
    k5ReducedChannelBlock v (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl c)) = k5J22Exact v r c := by
  have hp0 := hpiv 0
  have hp1 := hpiv 1
  have hp2 := hpiv 2
  have hp3 := hpiv 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> decide
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
  rw [k5Reduced_apply, k5_use_entry_eq, k5_intf_entry_eq]
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl
  all_goals
    try
      simp [k5J22Exact, k5MinorEval, sVal, hVal, k5ChannelLink, k5ZFNode, k5TxFirst, k5TxSecond,
        k5GroupPair]
      done
  all_goals
    dsimp only [k5J22Exact, sVal, hVal, k5ChannelLink, k5ZFNode, k5TxFirst,
      k5TxSecond, k5GroupPair]
    simp only [Fin.reduceEq, Prod.mk.injEq, and_true, and_false, ↓reduceIte,
      add_zero, sub_zero, zero_sub]
    dsimp only [k5MinorEval, k5ZFNode, k5TxFirst, k5TxSecond] at hp0 hp1 hp2 hp3 ⊢
    field_simp
    ring

/-- Exact symbolic equality for the $4 \times 4$ block $\mathbf{J}_{22}$ whenever the four
$\mathbf{G}_2$ interference pivots are nonzero. -/
theorem k5J22_eq_exact {F : Type*} [Field F] (v : SchemeVar 5 (canonicalInterfSet 5) → F)
    (hpiv : ∀ i : Fin 4,
      k5MinorEval v (Sum.inr (Sum.inl i)) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _) ≠ 0) :
    Matrix.of (fun r c : Fin 4 ↦
      k5ReducedChannelBlock v (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl c))) =
      k5J22Exact v := by
  ext r c
  exact k5J22_entry_check v hpiv r c

/-! ### 4. Source Discrepancy Check on Eqs. (27)–(30) and Admissible Realizations -/

/-- Left-hand side of Eq. (27) (`isit2026_ver7.tex`, line 750) in 0-indexed coordinates. -/
@[expose]
def eqSd1 {F : Type*} [Field F] (v : SchemeVar 5 (canonicalInterfSet 5) → F) : F :=
  -hVal v 0 2 (by decide) -
    (hVal v 0 2 (by decide) * hVal v 1 3 (by decide) -
      hVal v 0 3 (by decide) * hVal v 1 2 (by decide)) /
      (hVal v 2 0 (by decide) - hVal v 2 3 (by decide))

/-- Left-hand side of Eq. (28) (line 751). -/
@[expose]
def eqSd2 {F : Type*} [Field F] (v : SchemeVar 5 (canonicalInterfSet 5) → F) : F :=
  hVal v 1 3 (by decide) +
    (hVal v 1 0 (by decide) * hVal v 2 3 (by decide) -
      hVal v 1 3 (by decide) * hVal v 2 0 (by decide)) /
      (hVal v 3 0 (by decide) - hVal v 3 1 (by decide))

/-- Left-hand side of Eq. (29) (line 752). -/
@[expose]
def eqSd3 {F : Type*} [Field F] (v : SchemeVar 5 (canonicalInterfSet 5) → F) : F :=
  -hVal v 2 0 (by decide) -
    (hVal v 2 0 (by decide) * hVal v 3 1 (by decide) -
      hVal v 2 1 (by decide) * hVal v 3 0 (by decide)) /
      (hVal v 0 1 (by decide) - hVal v 0 2 (by decide))

/-- Left-hand side of Eq. (30) (line 753). -/
@[expose]
def eqSd4 {F : Type*} [Field F] (v : SchemeVar 5 (canonicalInterfSet 5) → F) : F :=
  (hVal v 0 1 (by decide) * hVal v 3 2 (by decide) -
      hVal v 0 2 (by decide) * hVal v 3 1 (by decide)) /
      (hVal v 1 2 (by decide) - hVal v 1 3 (by decide)) -
    hVal v 3 1 (by decide)

private def sdEdgeVal : Fin 5 × Fin 5 → ℚ
  | (0, 1) => 1 / 2
  | (1, 2) => 1 / 4
  | (2, 3) => 3 / 5
  | (3, 0) => 1 / 7
  | (0, 2) => 1 / 3
  | (1, 3) => 2 / 5
  | (2, 0) => 1 / 5
  | (3, 1) => 2 / 7
  | (1, 0) => 8 / 35
  | (3, 2) => 11 / 105
  | (2, 1) => 19 / 30
  | (0, 3) => 0
  | (4, _) => 1
  | (_, 4) => 1
  | _ => 0

/-- Admissible channel realization `vSdK5` in $[0, 1] \subseteq [-1, 1]$ with $\mathbf{s} = 1$
and $h_{5, 1..4} = 1$ satisfying Eqs. (27)–(30) with all $12$ interference
$s$-pivots nonzero, yet all four superdiagonal entries of $\mathbf{J}_{22}$ nonzero. -/
def vSdK5 : SchemeVar 5 (canonicalInterfSet 5) → ℚ
  | Sum.inl _ => 1
  | Sum.inr e => sdEdgeVal e.1

private def k5RatEdgeVal : Fin 5 × Fin 5 → ℚ
  | (0, 1) => 0
  | (1, 2) => 0
  | (2, 3) => 0
  | (3, 0) => 0
  | (0, 2) => 1 / 2
  | (1, 3) => 1 / 3
  | (2, 0) => 1 / 4
  | (3, 1) => 1 / 5
  | (1, 0) => 1 / 6
  | (3, 2) => 1 / 7
  | (2, 1) => 2 / 3
  | (0, 3) => 3 / 4
  | (4, _) => 1
  | (_, 4) => 1
  | _ => 0

/-- Admissible channel realization `vK5Rat` in $[0, 1] \subseteq [-1, 1]$ with $\mathbf{s} = 1$,
$h_{5, 1..4} = 1$, and $\mathbf{h}_1 = 0$, where $\mathbf{J}_{22}$ is strictly diagonal and the full
$24 \times 24$ Jacobian has nonzero determinant. -/
def vK5Rat : SchemeVar 5 (canonicalInterfSet 5) → ℚ
  | Sum.inl _ => 1
  | Sum.inr e => k5RatEdgeVal e.1

private lemma k5_sd_pivots_ne_zero :
    ∀ g : K5GroupIdx,
      k5MinorEval vSdK5 g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g) ≠ 0 := by
  intro g
  rcases g with i | i | i | i <;> fin_cases i <;>
  · simp only [k5MinorEval, vSdK5, sdEdgeVal, k5ZFNode, k5TxFirst, k5TxSecond]
    norm_num

private lemma k5_rat_pivots_ne_zero :
    ∀ g : K5GroupIdx,
      k5MinorEval vK5Rat g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g) ≠ 0 := by
  intro g
  rcases g with i | i | i | i <;> fin_cases i <;>
  · simp only [k5MinorEval, vK5Rat, k5RatEdgeVal, k5ZFNode, k5TxFirst, k5TxSecond]
    norm_num

private def k5EntryRat (v : SchemeVar 5 (canonicalInterfSet 5) → ℚ) (g : K5GroupIdx)
    (p' : Fin 5) (hp1 : p' ≠ k5TxFirst g) (hp2 : p' ≠ k5TxSecond g) (c : K5GroupIdx) : ℚ :=
  let e := (k5ChannelLink c).1
  1 * ((if e = (k5ZFNode g, k5TxFirst g) then v (Sum.inr ⟨(p', k5TxSecond g), hp2⟩) else 0) +
       (if e = (p', k5TxSecond g) then
          v (Sum.inr ⟨(k5ZFNode g, k5TxFirst g), k5ZF_ne_txFirst g⟩) else 0) -
      ((if e = (k5ZFNode g, k5TxSecond g) then v (Sum.inr ⟨(p', k5TxFirst g), hp1⟩) else 0) +
       (if e = (p', k5TxFirst g) then
          v (Sum.inr ⟨(k5ZFNode g, k5TxSecond g), k5ZF_ne_txSecond g⟩) else 0)))

private def k5ReducedRat (v : SchemeVar 5 (canonicalInterfSet 5) → ℚ) (g c : K5GroupIdx) : ℚ :=
  k5EntryRat v g (k5GroupPair g).1 (k5Head_ne_txFirst g) (k5Head_ne_txSecond g) c -
    (k5MinorEval v g (k5GroupPair g).1 (k5Head_ne_txFirst g) (k5Head_ne_txSecond g) /
      k5MinorEval v g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g)) *
    k5EntryRat v g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g) c

private lemma k5Reduced_sd_eq (g c : K5GroupIdx) :
    k5ReducedChannelBlock vSdK5 g c = k5ReducedRat vSdK5 g c := by
  rw [k5Reduced_apply, k5_use_entry_eq, k5_intf_entry_eq]
  rfl

private lemma k5Reduced_rat_eq (g c : K5GroupIdx) :
    k5ReducedChannelBlock vK5Rat g c = k5ReducedRat vK5Rat g c := by
  rw [k5Reduced_apply, k5_use_entry_eq, k5_intf_entry_eq]
  rfl

/-- Exact verification of the superdiagonal condition in Section IV-C
(Eqs. (27)–(30), `isit2026_ver7.tex:749–754`):
1. Under equation (17)'s minor sign convention with $s = 1$ and $h_{5, 1..4} = 1$, if all $12$
   interference $s$-pivots are nonzero and all four superdiagonal entries of $\mathbf{J}_{22}$
   vanish, then $\mathbf{h}_1 = (h_{12}, h_{23}, h_{34}, h_{41}) = 0$.
2. `vSdK5` is an admissible realization in $[0, 1] \subseteq [-1, 1]$ with $s = 1$,
   $h_{5, 1..4} = 1$, and all $12$ interference pivots nonzero, satisfying
   `eqSd1 = eqSd2 = eqSd3 = eqSd4 = 0`, yet all four superdiagonal entries of $\mathbf{J}_{22}$
   equal `(5/9, 9/35, -13/30, -19/35)` (none zero).
3. `vK5Rat` is an admissible realization in $[0, 1] \subseteq [-1, 1]$ with $s = 1$,
   $h_{5, 1..4} = 1$, $\mathbf{h}_1 = 0$, and all $12$ interference pivots nonzero, where
   $\mathbf{J}_{22}$ is strictly diagonal with diagonal `(-1/3, 1/4, -1/5, -1/2)`. -/
theorem eq_sd_sign_discrepancy_K5 :
    (∀ (v : SchemeVar 5 (canonicalInterfSet 5) → ℚ),
      (∀ g, sVal v g = 1) →
      (∀ g, k5MinorEval v g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g) ≠ 0) →
      k5ReducedChannelBlock v (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) = 0 →
      k5ReducedChannelBlock v (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inl 2)) = 0 →
      k5ReducedChannelBlock v (Sum.inr (Sum.inl 2)) (Sum.inr (Sum.inl 3)) = 0 →
      k5ReducedChannelBlock v (Sum.inr (Sum.inl 3)) (Sum.inr (Sum.inl 0)) = 0 →
      hVal v 1 2 (by decide) = 0 ∧ hVal v 2 3 (by decide) = 0 ∧
        hVal v 3 0 (by decide) = 0 ∧ hVal v 0 1 (by decide) = 0) ∧
    ((∀ w, |vSdK5 w| ≤ 1) ∧
      (∀ g, k5MinorEval vSdK5 g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g) ≠ 0) ∧
      eqSd1 vSdK5 = 0 ∧ eqSd2 vSdK5 = 0 ∧ eqSd3 vSdK5 = 0 ∧ eqSd4 vSdK5 = 0 ∧
      k5ReducedChannelBlock vSdK5 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 1)) = 5 / 9 ∧
      k5ReducedChannelBlock vSdK5 (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inl 2)) = 9 / 35 ∧
      k5ReducedChannelBlock vSdK5 (Sum.inr (Sum.inl 2)) (Sum.inr (Sum.inl 3)) = -(13 / 30) ∧
      k5ReducedChannelBlock vSdK5 (Sum.inr (Sum.inl 3)) (Sum.inr (Sum.inl 0)) = -(19 / 35)) ∧
    ((∀ w, |vK5Rat w| ≤ 1) ∧
      (∀ g, k5MinorEval vK5Rat g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g) ≠ 0) ∧
      (∀ r c : Fin 4,
        k5ReducedChannelBlock vK5Rat (Sum.inr (Sum.inl r)) (Sum.inr (Sum.inl c)) =
          if r = c then (![-(1 / 3), 1 / 4, -(1 / 5), -(1 / 2)] : Fin 4 → ℚ) r else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hs hpiv h01 h12 h23 h30
    have hpiv2 : ∀ i : Fin 4,
        k5MinorEval v (Sum.inr (Sum.inl i)) 4 (k5Four_ne_txFirst _) (k5Four_ne_txSecond _) ≠ 0 :=
      fun i ↦ hpiv (Sum.inr (Sum.inl i))
    rw [k5J22_entry_check v hpiv2 0 1] at h01
    rw [k5J22_entry_check v hpiv2 1 2] at h12
    rw [k5J22_entry_check v hpiv2 2 3] at h23
    rw [k5J22_entry_check v hpiv2 3 0] at h30
    simp only [k5J22Exact, hs, one_mul, neg_one_mul] at h01 h12 h23 h30
    have hmul01 := div_eq_zero_iff.mp h01
    have hmul12 := div_eq_zero_iff.mp h12
    have hmul23 := div_eq_zero_iff.mp h23
    have hmul30 := div_eq_zero_iff.mp h30
    have hp1_0 := hpiv (Sum.inl 1)
    have hp1_1 := hpiv (Sum.inl 2)
    have hp1_2 := hpiv (Sum.inl 3)
    have hp1_3 := hpiv (Sum.inl 0)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hmul01 with hnum | hden
      · rcases mul_eq_zero.mp hnum with hneg | hpz
        · exact neg_eq_zero.mp hneg
        · exact False.elim (hp1_0 hpz)
      · exact False.elim (hpiv2 0 hden)
    · rcases hmul12 with hnum | hden
      · rcases mul_eq_zero.mp hnum with hval | hpz
        · exact hval
        · exact False.elim (hp1_1 hpz)
      · exact False.elim (hpiv2 1 hden)
    · rcases hmul23 with hnum | hden
      · rcases mul_eq_zero.mp hnum with hneg | hpz
        · exact neg_eq_zero.mp hneg
        · exact False.elim (hp1_2 hpz)
      · exact False.elim (hpiv2 2 hden)
    · rcases hmul30 with hnum | hden
      · rcases mul_eq_zero.mp hnum with hneg | hpz
        · exact neg_eq_zero.mp hneg
        · exact False.elim (hp1_3 hpz)
      · exact False.elim (hpiv2 3 hden)
  · have hbound : ∀ w, |vSdK5 w| ≤ 1 := by
      rintro (b | ⟨⟨a, b⟩, hab⟩)
      · norm_num [vSdK5]
      · fin_cases a <;> fin_cases b <;>
        · first | exact absurd rfl hab | norm_num [vSdK5, sdEdgeVal]
    simp only [k5Reduced_sd_eq]
    refine ⟨hbound, k5_sd_pivots_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [eqSd1, hVal, vSdK5, sdEdgeVal]
    · norm_num [eqSd2, hVal, vSdK5, sdEdgeVal]
    · norm_num [eqSd3, hVal, vSdK5, sdEdgeVal]
    · norm_num [eqSd4, hVal, vSdK5, sdEdgeVal]
    · norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vSdK5, sdEdgeVal, k5ChannelLink,
        k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]
    · norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vSdK5, sdEdgeVal, k5ChannelLink,
        k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]
    · norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vSdK5, sdEdgeVal, k5ChannelLink,
        k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]
    · norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vSdK5, sdEdgeVal, k5ChannelLink,
        k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]
  · have hbound : ∀ w, |vK5Rat w| ≤ 1 := by
      rintro (b | ⟨⟨a, b⟩, hab⟩)
      · norm_num [vK5Rat]
      · fin_cases a <;> fin_cases b <;>
        · first | exact absurd rfl hab | norm_num [vK5Rat, k5RatEdgeVal]
    simp only [k5Reduced_rat_eq]
    refine ⟨hbound, k5_rat_pivots_ne_zero, fun r c ↦ ?_⟩
    fin_cases r <;> fin_cases c <;>
    · norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
        k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

/-! ### 5. Analytical Block-Triangular Determinant and Algebraic Independence for `K = 5` -/

private lemma k5Rat_submatrix_eq_fromBlocks :
    let J := TauCeti.jacobiMatrixAt (effectiveChannelPoly ℚ 5 (canonicalInterfSet 5)) vK5Rat
    let Ds : Matrix K5GroupIdx K5GroupIdx ℚ :=
      Matrix.diagonal fun g ↦ k5MinorEval vK5Rat g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g)
    let Du : Matrix K5GroupIdx K5GroupIdx ℚ :=
      Matrix.diagonal fun g ↦
        k5MinorEval vK5Rat g (k5GroupPair g).1 (k5Head_ne_txFirst g) (k5Head_ne_txSecond g)
    let Bi : Matrix K5GroupIdx K5GroupIdx ℚ :=
      Matrix.of fun g c ↦ J (k5CoeffEquiv (Sum.inl g)) (k5SelectedCol (Sum.inr c))
    let Bu : Matrix K5GroupIdx K5GroupIdx ℚ :=
      Matrix.of fun g c ↦ J (k5CoeffEquiv (Sum.inr g)) (k5SelectedCol (Sum.inr c))
    J.submatrix k5CoeffEquiv k5SelectedCol = Matrix.fromBlocks Ds Bi Du Bu := by
  ext r c
  rcases r with g | g <;> rcases c with b | c
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply,
      k5CoeffEquiv, k5SelectedCol, Equiv.coe_fn_mk, jacobiMatrixAt_effectiveChannelPoly_inl]
    by_cases hbg : b = g
    · subst hbg
      simp only [↓reduceIte]
      exact eval_det_minor_eq_k5MinorEval vK5Rat b 4 (k5Four_notMem_tx b)
        (k5Four_ne_txFirst b) (k5Four_ne_txSecond b)
    · have hne : k5PairEquiv b ≠ k5PairEquiv g := fun h ↦ hbg (k5PairEquiv.injective h)
      simp only [hne, ↓reduceIte, Ne.symm hbg]
  · rfl
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.diagonal_apply,
      k5CoeffEquiv, k5SelectedCol, Equiv.coe_fn_mk, jacobiMatrixAt_effectiveChannelPoly_inl]
    by_cases hbg : b = g
    · subst hbg
      simp only [↓reduceIte]
      exact eval_det_minor_eq_k5MinorEval vK5Rat b (k5GroupPair b).1 (k5Head_notMem_tx b)
        (k5Head_ne_txFirst b) (k5Head_ne_txSecond b)
    · have hne : k5PairEquiv b ≠ k5PairEquiv g := fun h ↦ hbg (k5PairEquiv.injective h)
      simp only [hne, ↓reduceIte, Ne.symm hbg]
  · rfl

private lemma k5Rat_bot_blocks :
    (∀ (i : Fin 4) (j : Fin 2),
      k5ReducedChannelBlock vK5Rat (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (Sum.inl j))) = 0) ∧
    (∀ (i : Fin 4) (j : Fin 2),
      k5ReducedChannelBlock vK5Rat (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (Sum.inr j))) = 0) ∧
    (∀ i j : Fin 2,
      k5ReducedChannelBlock vK5Rat (Sum.inr (Sum.inr (Sum.inl i)))
        (Sum.inr (Sum.inr (Sum.inl j))) =
        if i = j then (![-(1 / 7), 1 / 6] : Fin 2 → ℚ) i else 0) ∧
    (∀ i j : Fin 2,
      k5ReducedChannelBlock vK5Rat (Sum.inr (Sum.inr (Sum.inr i)))
        (Sum.inr (Sum.inr (Sum.inr j))) =
        ![![0, 2 / 3], ![-(3 / 4), 0]] i j) := by
  simp only [k5Reduced_rat_eq]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
  · fin_cases i <;> fin_cases j <;>
    · norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
        k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J11r_val :
    Matrix.of (fun i j : Fin 4 ↦ k5ReducedRat vK5Rat (Sum.inl i) (Sum.inl j)) =
      Matrix.of ![![-(1 / 7), 0, 0, 0], ![0, -(3 / 4), 0, 0], ![0, 0, 1 / 6, 0],
        ![0, 0, 0, -(2 / 3)]] := by
  ext i j
  dsimp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
      k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J12_val :
    Matrix.of (fun i j : Fin 4 ↦
        k5ReducedRat vK5Rat (Sum.inl i) (Sum.inr (Sum.inl j))) =
      Matrix.of ![![1 / 5, 0, 0, -(5 / 4)], ![1, 1 / 2, 0, 0], ![0, 1 / 4, -(1 / 3), 0],
        ![0, 0, 8 / 25, 1 / 4]] := by
  ext i j
  dsimp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
      k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J13_val :
    Matrix.of (fun (i : Fin 4) (j : Fin 2) ↦
        k5ReducedRat vK5Rat (Sum.inl i) (Sum.inr (Sum.inr (Sum.inl j)))) =
      Matrix.of ![![0, 7 / 4], ![0, 0], ![-(1 / 2), 0], ![0, 0]] := by
  ext i j
  dsimp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
      k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J14_val :
    Matrix.of (fun (i : Fin 4) (j : Fin 2) ↦
        k5ReducedRat vK5Rat (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr j)))) =
      Matrix.of ![![0, 0], ![0, -(2 / 3)], ![0, 0], ![-(3 / 25), 0]] := by
  ext i j
  dsimp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
      k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J21_val :
    Matrix.of (fun i j : Fin 4 ↦
        k5ReducedRat vK5Rat (Sum.inr (Sum.inl i)) (Sum.inl j)) =
      Matrix.of ![![0, 1 / 4, 0, 0], ![0, 0, 1 / 6, 0], ![0, 0, 0, 5 / 12],
        ![-(2 / 35), 0, 0, 0]] := by
  ext i j
  dsimp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
      k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J31_val :
    Matrix.of (fun (i : Fin 2) (j : Fin 4) ↦
        k5ReducedRat vK5Rat (Sum.inr (Sum.inr (Sum.inl i))) (Sum.inl j)) =
      Matrix.of ![![0, 0, 0, -(1 / 6)], ![0, 1 / 7, 0, 0]] := by
  ext i j
  dsimp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
      k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J41_val :
    Matrix.of (fun (i : Fin 2) (j : Fin 4) ↦
        k5ReducedRat vK5Rat (Sum.inr (Sum.inr (Sum.inr i))) (Sum.inl j)) =
      Matrix.of ![![0, 0, 3 / 4, 0], ![-(2 / 3), 0, 0, 0]] := by
  ext i j
  dsimp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [k5ReducedRat, k5EntryRat, k5MinorEval, vK5Rat, k5RatEdgeVal, k5ChannelLink,
      k5ZFNode, k5TxFirst, k5TxSecond, k5GroupPair]

private lemma k5Rat_J11_schur_det :
    let Jh := k5ReducedChannelBlock vK5Rat
    let J11 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j ↦ Jh (Sum.inl i) (Sum.inl j)
    let J22Inv : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal ![-(3 : ℚ), 4, -(5 : ℚ), -(2 : ℚ)]
    let J33Inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![-(7 : ℚ), (6 : ℚ)]
    let J44Inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -(4 / 3)], ![3 / 2, 0]]
    let JbotInv : Matrix (Fin 4 ⊕ Fin 2 ⊕ Fin 2) (Fin 4 ⊕ Fin 2 ⊕ Fin 2) ℚ :=
      Matrix.fromBlocks J22Inv 0 0 (Matrix.fromBlocks J33Inv 0 0 J44Inv)
    let J1b : Matrix (Fin 4) (Fin 4 ⊕ Fin 2 ⊕ Fin 2) ℚ :=
      Matrix.of fun i j ↦ Jh (Sum.inl i) (Sum.inr j)
    let Jb1 : Matrix (Fin 4 ⊕ Fin 2 ⊕ Fin 2) (Fin 4) ℚ :=
      Matrix.of fun i j ↦ Jh (Sum.inr i) (Sum.inl j)
    (J11 - J1b * JbotInv * Jb1).det = -(41 / 8400) := by
  intro Jh J11 J22Inv J33Inv J44Inv JbotInv J1b Jb1
  let J12 : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ k5ReducedRat vK5Rat (Sum.inl i) (Sum.inr (Sum.inl j))
  let J13 : Matrix (Fin 4) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ k5ReducedRat vK5Rat (Sum.inl i) (Sum.inr (Sum.inr (Sum.inl j)))
  let J14 : Matrix (Fin 4) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ k5ReducedRat vK5Rat (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr j)))
  let J21 : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ k5ReducedRat vK5Rat (Sum.inr (Sum.inl i)) (Sum.inl j)
  let J31 : Matrix (Fin 2) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ k5ReducedRat vK5Rat (Sum.inr (Sum.inr (Sum.inl i))) (Sum.inl j)
  let J41 : Matrix (Fin 2) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ k5ReducedRat vK5Rat (Sum.inr (Sum.inr (Sum.inr i))) (Sum.inl j)
  let J11r : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ k5ReducedRat vK5Rat (Sum.inl i) (Sum.inl j)
  have hJ11 : J11 = J11r := by ext i j; exact k5Reduced_rat_eq _ _
  have hJ1b_eq : J1b =
      Matrix.of fun i j ↦ match j with
        | Sum.inl k => J12 i k
        | Sum.inr (Sum.inl k) => J13 i k
        | Sum.inr (Sum.inr k) => J14 i k := by
    ext i (j | j | j) <;> exact k5Reduced_rat_eq _ _
  have hJb1_eq : Jb1 =
      Matrix.of fun i j ↦ match i with
        | Sum.inl k => J21 k j
        | Sum.inr (Sum.inl k) => J31 k j
        | Sum.inr (Sum.inr k) => J41 k j := by
    ext (i | i | i) j <;> exact k5Reduced_rat_eq _ _
  have hmul : J1b * JbotInv * Jb1 =
      J12 * J22Inv * J21 + J13 * J33Inv * J31 + J14 * J44Inv * J41 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, hJ1b_eq, hJb1_eq,
      JbotInv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, _root_.add_zero, _root_.zero_add, Finset.sum_mul, add_assoc]
  rw [hmul, hJ11]
  have hmat : J11r - (J12 * J22Inv * J21 + J13 * J33Inv * J31 + J14 * J44Inv * J41) =
      Matrix.of ![![0, -(27 / 20), 0, 0], ![0, 0, 5 / 12, 0], ![0, 0, 0, -(1 / 9)],
        ![41 / 525, 0, 0, 0]] := by
    dsimp only [J11r, J12, J13, J14, J21, J31, J41]
    rw [k5Rat_J11r_val, k5Rat_J12_val, k5Rat_J13_val, k5Rat_J14_val, k5Rat_J21_val,
      k5Rat_J31_val, k5Rat_J41_val]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, J22Inv, J33Inv, J44Inv,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hmat]
  have hs12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have hs21 : Fin.succAbove (2 : Fin 3) 1 = 1 := by decide
  have hs11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_fin_two,
    Matrix.submatrix_apply, Matrix.of_apply, hs12, hs21, hs11]

private lemma det_jacobiMatrixAt_submatrix_K5_rat_ne_zero :
    ((TauCeti.jacobiMatrixAt (effectiveChannelPoly ℚ 5 (canonicalInterfSet 5))
      vK5Rat).submatrix k5CoeffEquiv k5SelectedCol).det ≠ 0 := by
  let Ds : Matrix K5GroupIdx K5GroupIdx ℚ :=
    Matrix.diagonal fun g ↦ k5MinorEval vK5Rat g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g)
  let Du : Matrix K5GroupIdx K5GroupIdx ℚ :=
    Matrix.diagonal fun g ↦
      k5MinorEval vK5Rat g (k5GroupPair g).1 (k5Head_ne_txFirst g) (k5Head_ne_txSecond g)
  let Bi : Matrix K5GroupIdx K5GroupIdx ℚ := Matrix.of fun g c ↦
    TauCeti.jacobiMatrixAt (effectiveChannelPoly ℚ 5 (canonicalInterfSet 5)) vK5Rat
      (k5CoeffEquiv (Sum.inl g)) (k5SelectedCol (Sum.inr c))
  let Bu : Matrix K5GroupIdx K5GroupIdx ℚ := Matrix.of fun g c ↦
    TauCeti.jacobiMatrixAt (effectiveChannelPoly ℚ 5 (canonicalInterfSet 5)) vK5Rat
      (k5CoeffEquiv (Sum.inr g)) (k5SelectedCol (Sum.inr c))
  rw [k5Rat_submatrix_eq_fromBlocks]
  have hDs_det : Ds.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun g _ ↦ k5_rat_pivots_ne_zero g
  let DsInv : Matrix K5GroupIdx K5GroupIdx ℚ := Matrix.diagonal fun g ↦
    (k5MinorEval vK5Rat g 4 (k5Four_ne_txFirst g) (k5Four_ne_txSecond g))⁻¹
  have hDs_inv : DsInv * Ds = 1 := by
    ext i j
    simp only [Ds, DsInv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (k5_rat_pivots_ne_zero i)
    · rfl
  have : Invertible Ds := invertibleOfLeftInverse Ds DsInv hDs_inv
  rw [Matrix.det_fromBlocks₁₁]
  have hschur : Bu - Du * ⅟Ds * Bi = k5ReducedChannelBlock vK5Rat := by
    have hinv_eq : ⅟Ds = DsInv := invOf_eq_left_inv hDs_inv
    ext g c
    simp only [hinv_eq, Matrix.sub_apply, Du, DsInv, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul, Bi, Bu, Matrix.of_apply, k5ReducedChannelBlock, div_eq_mul_inv,
      mul_comm]
  rw [hschur]
  let Jh := k5ReducedChannelBlock vK5Rat
  let J11 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j ↦ Jh (Sum.inl i) (Sum.inl j)
  let J1b : Matrix (Fin 4) (Fin 4 ⊕ Fin 2 ⊕ Fin 2) ℚ :=
    Matrix.of fun i j ↦ Jh (Sum.inl i) (Sum.inr j)
  let Jb1 : Matrix (Fin 4 ⊕ Fin 2 ⊕ Fin 2) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ Jh (Sum.inr i) (Sum.inl j)
  let Jbot : Matrix (Fin 4 ⊕ Fin 2 ⊕ Fin 2) (Fin 4 ⊕ Fin 2 ⊕ Fin 2) ℚ :=
    Matrix.of fun i j ↦ Jh (Sum.inr i) (Sum.inr j)
  have hJh_blocks : Jh = Matrix.fromBlocks J11 J1b Jb1 Jbot := by
    ext (i | i) (j | j) <;> rfl
  let J22 : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦ Jh (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))
  let J33 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ Jh (Sum.inr (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inr (Sum.inl j)))
  let J44 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ Jh (Sum.inr (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr (Sum.inr j)))
  let J22Inv : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal ![-(3 : ℚ), 4, -(5 : ℚ), -(2 : ℚ)]
  let J33Inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![-(7 : ℚ), (6 : ℚ)]
  let J44Inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -(4 / 3)], ![3 / 2, 0]]
  let JbotInv : Matrix (Fin 4 ⊕ Fin 2 ⊕ Fin 2) (Fin 4 ⊕ Fin 2 ⊕ Fin 2) ℚ :=
    Matrix.fromBlocks J22Inv 0 0 (Matrix.fromBlocks J33Inv 0 0 J44Inv)
  have hJ22 : J22 = Matrix.diagonal ![-(1 / 3), 1 / 4, -(1 / 5), -(1 / 2)] := by
    have h0 := (eq_sd_sign_discrepancy_K5.2.2).2.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J22, Jh, h0]
  have hJ33 : J33 = Matrix.diagonal ![-(1 / 7), 1 / 6] := by
    ext i j
    exact k5Rat_bot_blocks.2.2.1 i j
  have hJ44 : J44 = Matrix.of ![![0, 2 / 3], ![-(3 / 4), 0]] := by
    ext i j
    exact k5Rat_bot_blocks.2.2.2 i j
  have hzero_bot := k5ReducedChannelBlock_zero_blocks vK5Rat
  have hbot_eq : Jbot = Matrix.fromBlocks J22 0 0 (Matrix.fromBlocks J33 0 0 J44) := by
    ext (i | i | i) (j | j | j)
    · rfl
    · exact k5Rat_bot_blocks.1 i j
    · exact k5Rat_bot_blocks.2.1 i j
    · exact hzero_bot.1 i j
    · rfl
    · exact hzero_bot.2.1 i j
    · exact hzero_bot.2.2.1 i j
    · exact hzero_bot.2.2.2 i j
    · rfl
  have hbot_left_inv : JbotInv * Jbot = 1 := by
    rw [hbot_eq]
    simp only [JbotInv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      _root_.add_zero, _root_.zero_add, ← Matrix.fromBlocks_one]
    refine congrArg₂ (Matrix.fromBlocks · 0 0 ·) ?_ ?_
    · rw [hJ22]
      ext i j
      rw [Matrix.mul_apply]
      simp only [Fin.sum_univ_four, J22Inv, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j <;> norm_num
    · refine congrArg₂ (Matrix.fromBlocks · 0 0 ·) ?_ ?_
      · rw [hJ33]
        ext i j
        rw [Matrix.mul_apply]
        simp only [Fin.sum_univ_two, J33Inv, Matrix.diagonal_apply]
        fin_cases i <;> fin_cases j <;> norm_num
      · rw [hJ44]
        ext i j
        rw [Matrix.mul_apply]
        simp only [Fin.sum_univ_two, J44Inv, Matrix.of_apply]
        fin_cases i <;> fin_cases j <;> norm_num
  have : Invertible Jbot := invertibleOfLeftInverse Jbot JbotInv hbot_left_inv
  have hinv_bot : ⅟Jbot = JbotInv := invOf_eq_left_inv hbot_left_inv
  have hJbot_det : Jbot.det ≠ 0 := by
    rw [hbot_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, hJ22, hJ33, hJ44,
      Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_fin_two]
    norm_num [Fin.prod_univ_four, Fin.prod_univ_two]
  have hJ11_det : (J11 - J1b * ⅟Jbot * Jb1).det ≠ 0 := by
    rw [hinv_bot]
    dsimp only [J11, J1b, Jb1, JbotInv, Jh]
    rw [k5Rat_J11_schur_det]
    norm_num
  rw [show (k5ReducedChannelBlock vK5Rat) = Jh from rfl, hJh_blocks, Matrix.det_fromBlocks₂₂]
  exact mul_ne_zero hDs_det (mul_ne_zero hJbot_det hJ11_det)

/-- Analytical $\mathsf{K} = 5$ algebraic independence theorem: for every characteristic-zero
integral domain `R` (e.g., `ℂ`, `ℚ`, `ℤ`) and every interference set
$\mathcal{L} \in [[5]]^{1}$, the post-ZF effective channel polynomials
`effectiveChannelPoly R 5 L` are algebraically independent over `R`. -/
theorem algebraicIndependent_effectiveChannelPoly_K5 (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] {L : Finset (Fin 5)} (hL : L ∈ rSubsets 5 (interfCard 5)) :
    AlgebraicIndependent R (effectiveChannelPoly R 5 L) := by
  have hcanon : AlgebraicIndependent R (effectiveChannelPoly R 5 (canonicalInterfSet 5)) := by
    let F := FractionRing R
    have hR_F : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
    have hcharF : CharZero F :=
      ⟨fun a b hab ↦ Nat.cast_injective (R := R)
        (hR_F (by rw [← map_natCast (algebraMap R F), ← map_natCast (algebraMap R F)] at hab
                  exact hab))⟩
    let φ : ℚ →+* F := Rat.castHom F
    have hφ_inj : Function.Injective φ := RingHom.injective φ
    have hdet_F : ((TauCeti.jacobiMatrixAt (effectiveChannelPoly F 5 (canonicalInterfSet 5))
        (φ ∘ vK5Rat)).submatrix k5CoeffEquiv k5SelectedCol).det ≠ 0 := by
      rw [jacobiMatrixAt_map_effectiveChannelPoly φ 5 (canonicalInterfSet 5) vK5Rat,
        Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff φ hφ_inj).mpr det_jacobiMatrixAt_submatrix_K5_rat_ne_zero
    have hsurj_F := mulVec_surjective_of_submatrix_det_ne_zero k5CoeffEquiv k5SelectedCol hdet_F
    have hind_F : AlgebraicIndependent F (effectiveChannelPoly F 5 (canonicalInterfSet 5)) :=
      TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hsurj_F
    refine algebraicIndependent_of_map_injective (algebraMap R F) hR_F ?_
    simpa only [Function.comp_def, map_effectiveChannelPoly (algebraMap R F)] using hind_F
  exact algebraicIndependent_effectiveChannelPoly_of_canonical (by decide) hcanon hL

end Papers.arxiv_2601_11844
