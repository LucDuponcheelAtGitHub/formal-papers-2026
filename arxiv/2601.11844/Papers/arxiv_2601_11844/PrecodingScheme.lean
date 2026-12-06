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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Papers.arxiv_2601_11844.PrecodingAssignment

import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Cofactor Zero-Forcing Precoding, Effective Channel Polynomials, and Node Symmetry

Formalizes the cofactor zero-forcing (ZF) transmit vectors associated with Algorithm 1, the
post-zero-forcing effective channel polynomials $g^{(p')}_{k, \mathcal{T}} = s_{k, \mathcal{T}}
\det M$, the Laplace expansion identity relating raw inner-product channel polynomials to maximal
minors, exact zero-forcing orthogonality at all nodes in
$[\mathsf{K}] \setminus (\mathcal{T} \cup \mathcal{L} \cup \{k\})$, ring-homomorphism
functoriality, and order-preserving node-relabelling symmetry reducing algebraic independence
across all $\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$ to the canonical
interference set $\mathcal{L}_0$.

## Main declarations

- `zfNodeSet`, `card_zfNodeSet`: zero-forcing receiver set
  $\mathcal{S} = [\mathsf{K}] \setminus (\mathcal{T} \cup \mathcal{L} \cup \{k\})$ of cardinality
  $\mathsf{r} - 1$.
- `PrecodingPairIdx`, `SchemeVar`, `EffCoeffIdx`: index types for Algorithm 1 pairs
  $\mathcal{B}_{\mathcal{L}}$, single-slot variables $(\mathbf{s}, \mathbf{h})$, and post-ZF
  effective channel coefficients.
- `zfVecPoly`, `effectiveChannelRawPoly`, `effectiveChannelMinorMatrix`, `effectiveChannelPoly`:
  cofactor ZF precoder vectors and post-ZF effective channel polynomials.
- `effectiveChannelRawPoly_eq_mul_det`, `effectiveChannelRawPoly_eq_effectiveChannelPoly`,
  `effectiveChannelRawPoly_eq_zero_of_mem_zfNodeSet`: Laplace minor identity and exact ZF
  orthogonality.
- `map_effectiveChannelMinorMatrix`, `map_effectiveChannelPoly`: functoriality under ring
  homomorphisms `R →+* S`.
- `algebraicIndependent_effectiveChannelPoly_of_canonical`: node-relabelling symmetry transferring
  `AlgebraicIndependent` from `canonicalInterfSet K` to any
  $\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-C, equations (7)–(17) (lines 498–559): `zfNodeSet`, `zfVecPoly`,
  `effectiveChannelRawPoly`, `effectiveChannelMinorMatrix`, `effectiveChannelPoly`,
  `effectiveChannelRawPoly_eq_mul_det`, `effectiveChannelRawPoly_eq_zero_of_mem_zfNodeSet`.
- Section IV-A/C symmetry reduction (lines 399, 490):
  `algebraicIndependent_effectiveChannelPoly_of_canonical`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_11844

open MvPolynomial

/-! ### 1. Zero-Forcing Receiver Set and Variable/Coefficient Index Types -/

/-- Zero-forcing receiver set
$\mathcal{S} = [\mathsf{K}] \setminus (\mathcal{T} \cup \mathcal{L} \cup \{k\})$ for message
$(k, \mathcal{T})$ precoded with $\mathbf{U}_{\mathcal{L}}$. -/
@[expose]
def zfNodeSet (K : ℕ) (L : Finset (Fin K)) (k : Fin K) (T : Finset (Fin K)) : Finset (Fin K) :=
  Finset.univ \ (T ∪ L ∪ {k})

@[simp]
lemma mem_zfNodeSet_iff {K : ℕ} {L : Finset (Fin K)} {k : Fin K} {T : Finset (Fin K)}
    {x : Fin K} :
    x ∈ zfNodeSet K L k T ↔ x ∉ T ∧ x ∉ L ∧ x ≠ k := by
  simp only [zfNodeSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton]
  tauto

lemma card_zfNodeSet {K : ℕ} (hK : 5 ≤ K) {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) {p : Fin K × Finset (Fin K)}
    (hp : p ∈ precodingPairs K L) :
    (zfNodeSet K L p.1 p.2).card = halfLoad K - 1 := by
  obtain ⟨hkL, hTL, hTr, hkT⟩ := mem_precodingPairs_valid hK hL hp
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hle := two_mul_halfLoad_le K
  have hT_card : p.2.card = halfLoad K := mem_rSubsets_iff.mp hTr
  have hL_card : L.card = interfCard K := mem_rSubsets_iff.mp hL
  have hk_not_TL : p.1 ∉ p.2 ∪ L := by simp [hkT, hkL]
  have hcard_union : (p.2 ∪ L ∪ {p.1}).card = K - (halfLoad K - 1) := by
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hk_not_TL,
      Finset.card_union_of_disjoint hTL, hT_card, hL_card, interfCard_def]
    omega
  rw [zfNodeSet, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hcard_union]
  omega

/-- Subtype of pairs $b = (k, \mathcal{T}) \in \mathcal{B}_{\mathcal{L}}$ assigned precoding matrix
$\mathbf{U}_{\mathcal{L}}$. -/
abbrev PrecodingPairIdx (K : ℕ) (L : Finset (Fin K)) : Type :=
  {p : Fin K × Finset (Fin K) // p ∈ precodingPairs K L}

/-- Polynomial indeterminates $(\mathbf{s}, \mathbf{h})$ for the single-slot Jacobian analysis of
precoding matrix $\mathbf{U}_{\mathcal{L}}$: random ZF scalars $s_{k, \mathcal{T}}$ for
$(k, \mathcal{T}) \in \mathcal{B}_{\mathcal{L}}$ together with off-diagonal channel links
$h_{p', u}$. -/
abbrev SchemeVar (K : ℕ) (L : Finset (Fin K)) : Type :=
  PrecodingPairIdx K L ⊕ OffDiagPair K

/-- Index type for all post-ZF effective channel coefficients $g^{(p')}_{k, \mathcal{T}}$
multiplying precoding matrix $\mathbf{U}_{\mathcal{L}}$, consisting of $(k, \mathcal{T}) \in
\mathcal{B}_{\mathcal{L}}$ and $p' \in \{k\} \cup \mathcal{L}$. -/
abbrev EffCoeffIdx (K : ℕ) (L : Finset (Fin K)) : Type :=
  Σ b : PrecodingPairIdx K L, {p' : Fin K // p' ∈ insert b.1.1 L}

/-! ### 2. Cofactor Zero-Forcing Vectors and Effective Post-ZF Polynomials -/

/-- Cofactor zero-forcing precoder polynomial $v^u_{k, \mathcal{T}}$ at transmitter $u \in
\mathcal{T}$: when $|\mathcal{S}| + 1 = |\mathcal{T}|$, equals $s_{k, \mathcal{T}}$ times the
signed maximal minor deleting column $u$ (matching $s_{k, \mathcal{T}} [-h_{i, p_2}, h_{i, p_1}]^T$
for $\mathsf{r} = 2$). -/
@[expose]
noncomputable def zfVecPoly (R : Type*) [CommRing R] {K : ℕ} {L : Finset (Fin K)}
    (b : PrecodingPairIdx K L) (u : {x : Fin K // x ∈ b.1.2}) :
    MvPolynomial (SchemeVar K L) R :=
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
  else 0

/-- Raw inner-product channel polynomial $\sum_{u \in \mathcal{T}} H_{p', u} v^u_{k, \mathcal{T}}$
received at node $p' \notin \mathcal{T}$ from message $b = (k, \mathcal{T})$. -/
@[expose]
noncomputable def effectiveChannelRawPoly (R : Type*) [CommRing R] {K : ℕ} {L : Finset (Fin K)}
    (b : PrecodingPairIdx K L) (p' : Fin K) (hp' : p' ∉ b.1.2) :
    MvPolynomial (SchemeVar K L) R :=
  ∑ u : {x : Fin K // x ∈ b.1.2},
    have hne : p' ≠ u.1 := fun h ↦ hp' (h ▸ u.2)
    X (Sum.inr ⟨(p', u.1), hne⟩) * zfVecPoly R b u

/-- Square $(|\mathcal{S}| + 1) \times (|\mathcal{S}| + 1)$ channel minor matrix stacking the
$|\mathcal{S}|$ zero-forcing rows $(H_{i, u})_{i \in \mathcal{S}, u \in \mathcal{T}}$ above the
receiver row $(H_{p', u})_{u \in \mathcal{T}}$ (matching $\mu_{(i, p'), \mathcal{T}}$ in
equation (17) for $\mathsf{r} = 2$). -/
@[expose]
noncomputable def effectiveChannelMinorMatrix (R : Type*) [CommRing R] {K : ℕ} {L : Finset (Fin K)}
    (b : PrecodingPairIdx K L) (p' : Fin K) :
    Matrix (Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1))
      (Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1))
      (MvPolynomial (SchemeVar K L) R) :=
  if h : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1 =
      (sortedNodes b.1.2).length ∧ p' ∉ b.1.2 then
    Matrix.of (Fin.lastCases
      (fun c ↦
        have hc_lt : c.1 < (sortedNodes b.1.2).length := h.1 ▸ c.2
        have hc : (sortedNodes b.1.2)[c.1] ∈ b.1.2 :=
          mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
        have hne : p' ≠ (sortedNodes b.1.2)[c.1] := fun heq ↦ h.2 (heq ▸ hc)
        X (Sum.inr ⟨(p', (sortedNodes b.1.2)[c.1]), hne⟩))
      (fun a c ↦
        have hc_lt : c.1 < (sortedNodes b.1.2).length := h.1 ▸ c.2
        have ha : (sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1] ∈ zfNodeSet K L b.1.1 b.1.2 :=
          mem_sortedNodes_iff.mp (List.getElem_mem a.2)
        have hc : (sortedNodes b.1.2)[c.1] ∈ b.1.2 :=
          mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
        have hne : (sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1] ≠ (sortedNodes b.1.2)[c.1] :=
          fun heq ↦ (mem_zfNodeSet_iff.mp ha).1 (heq ▸ hc)
        X (Sum.inr ⟨((sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a.1],
          (sortedNodes b.1.2)[c.1]), hne⟩)))
  else 0

/-- Post-zero-forcing effective channel polynomial
$g^{(p')}_{k, \mathcal{T}} = s_{k, \mathcal{T}} \det M_{(k, \mathcal{T}), p'}$ for
$(b, p') \in \mathrm{EffCoeffIdx}\;K\;L$. -/
@[expose]
noncomputable def effectiveChannelPoly (R : Type*) [CommRing R] (K : ℕ) (L : Finset (Fin K))
    (idx : EffCoeffIdx K L) : MvPolynomial (SchemeVar K L) R :=
  X (Sum.inl idx.1) * Matrix.det (effectiveChannelMinorMatrix R idx.1 idx.2.1)

lemma effectiveChannelPoly_apply (R : Type*) [CommRing R] (K : ℕ) (L : Finset (Fin K))
    (idx : EffCoeffIdx K L) :
    effectiveChannelPoly R K L idx =
      X (Sum.inl idx.1) * Matrix.det (effectiveChannelMinorMatrix R idx.1 idx.2.1) := by
  rfl

/-- Laplace expansion identity: for any $p' \notin \mathcal{T}$, the raw post-precoding received
channel polynomial $\sum_{u \in \mathcal{T}} H_{p', u} v^u_{k, \mathcal{T}}$ equals
$s_{k, \mathcal{T}} \det M_{(k, \mathcal{T}), p'}$. -/
theorem effectiveChannelRawPoly_eq_mul_det (R : Type*) [CommRing R] {K : ℕ} (hK : 5 ≤ K)
    {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K)) (b : PrecodingPairIdx K L)
    (p' : Fin K) (hp' : p' ∉ b.1.2) :
    effectiveChannelRawPoly R b p' hp' =
      X (Sum.inl b) * Matrix.det (effectiveChannelMinorMatrix R b p') := by
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hS : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length = halfLoad K - 1 := by
    rw [length_sortedNodes, card_zfNodeSet hK hL b.2]
  have hT : (sortedNodes b.1.2).length = halfLoad K := by
    rw [length_sortedNodes, mem_rSubsets_iff.mp (mem_precodingPairs_valid hK hL b.2).2.2.1]
  have hcard : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1 =
      (sortedNodes b.1.2).length := by
    omega
  let eT : Fin ((sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1) ≃
      {x : Fin K // x ∈ b.1.2} :=
    (Fin.castOrderIso hcard).toEquiv.trans (sortedNodesOrderIso b.1.2).toEquiv
  rw [effectiveChannelRawPoly]
  simp only [effectiveChannelMinorMatrix, hcard, hp', not_false_eq_true, and_self, ↓reduceDIte]
  rw [Matrix.det_succ_row _ (Fin.last _), Finset.mul_sum, ← Equiv.sum_comp eT]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_lt : j.1 < (sortedNodes b.1.2).length := hcard ▸ j.2
  have heT_val : (eT j).1 = (sortedNodes b.1.2)[j.1] := by
    simp [eT]
  have heT_symm : Fin.cast hcard.symm ((sortedNodesOrderIso b.1.2).symm (eT j)) = j := by
    have h1 : eT j = sortedNodesOrderIso b.1.2 (Fin.cast hcard j) := rfl
    rw [h1, OrderIso.symm_apply_apply]
    rfl
  simp only [zfVecPoly, hcard, ↓reduceDIte, heT_symm, Matrix.of_apply, Fin.lastCases_last,
    Fin.succAbove_last, Fin.val_last]
  have hX : (X (Sum.inr ⟨(p', (eT j).1), by dsimp only; rintro rfl; exact hp' (eT j).2⟩) :
        MvPolynomial (SchemeVar K L) R) =
      X (Sum.inr ⟨(p', (sortedNodes b.1.2)[j.1]), by
        dsimp only; rintro rfl
        exact hp' (mem_sortedNodes_iff.mp (List.getElem_mem hj_lt))⟩) := by
    congr 1
    apply congrArg Sum.inr
    exact Subtype.ext (Prod.ext rfl heT_val)
  rw [hX, mul_left_comm _ (X (Sum.inl b))]
  congr 1
  rw [← mul_assoc, mul_comm _ ((-1) ^ _)]
  congr 1
  congr 1
  refine Matrix.ext fun a c ↦ ?_
  simp [Matrix.submatrix]

/-- For every $(b, p') \in \mathrm{EffCoeffIdx}\;K\;L$, the raw post-precoding received channel
polynomial coincides with `effectiveChannelPoly R K L idx`. -/
theorem effectiveChannelRawPoly_eq_effectiveChannelPoly (R : Type*) [CommRing R] {K : ℕ}
    (hK : 5 ≤ K) {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K))
    (idx : EffCoeffIdx K L) :
    effectiveChannelRawPoly R idx.1 idx.2.1 (by
      obtain ⟨_, hTL, _, hkT⟩ := mem_precodingPairs_valid hK hL idx.1.2
      rcases Finset.mem_insert.mp idx.2.2 with heq | hmemL
      · rw [heq]; exact hkT
      · exact Finset.disjoint_right.mp hTL hmemL) =
      effectiveChannelPoly R K L idx :=
  effectiveChannelRawPoly_eq_mul_det R hK hL idx.1 idx.2.1 _

/-- Exact zero-forcing cancellation: for every receiver
$i \in \mathcal{S} = [\mathsf{K}] \setminus (\mathcal{T} \cup \mathcal{L} \cup \{k\})$, the
post-precoding channel polynomial $\sum_{u \in \mathcal{T}} H_{i, u} v^u_{k, \mathcal{T}}$ is
identically zero. -/
theorem effectiveChannelRawPoly_eq_zero_of_mem_zfNodeSet (R : Type*) [CommRing R] {K : ℕ}
    (hK : 5 ≤ K) {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K))
    (b : PrecodingPairIdx K L) {i : Fin K} (hi : i ∈ zfNodeSet K L b.1.1 b.1.2) :
    effectiveChannelRawPoly R b i (mem_zfNodeSet_iff.mp hi).1 = 0 := by
  have hp' : i ∉ b.1.2 := (mem_zfNodeSet_iff.mp hi).1
  rw [effectiveChannelRawPoly_eq_mul_det R hK hL b i hp']
  have hr2 : 2 ≤ halfLoad K := two_le_halfLoad hK
  have hS : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length = halfLoad K - 1 := by
    rw [length_sortedNodes, card_zfNodeSet hK hL b.2]
  have hT : (sortedNodes b.1.2).length = halfLoad K := by
    rw [length_sortedNodes, mem_rSubsets_iff.mp (mem_precodingPairs_valid hK hL b.2).2.2.1]
  have hcard : (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length + 1 =
      (sortedNodes b.1.2).length := by
    omega
  let isoS := sortedNodesOrderIso (zfNodeSet K L b.1.1 b.1.2)
  let a₀ : Fin (sortedNodes (zfNodeSet K L b.1.1 b.1.2)).length := isoS.symm ⟨i, hi⟩
  have ha₀ : (sortedNodes (zfNodeSet K L b.1.1 b.1.2))[a₀.1] = i := by
    change (sortedNodeAt (zfNodeSet K L b.1.1 b.1.2) a₀).1 = i
    rw [← sortedNodesOrderIso_apply]
    exact congrArg Subtype.val (isoS.apply_symm_apply ⟨i, hi⟩)
  simp only [effectiveChannelMinorMatrix, hcard, hp', not_false_eq_true, and_self, ↓reduceDIte]
  rw [Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last a₀) ?_, mul_zero]
  funext c
  simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
  congr 1
  apply congrArg Sum.inr
  exact Subtype.ext (Prod.ext ha₀ rfl)

/-- Functoriality of `effectiveChannelMinorMatrix` under ring homomorphisms. -/
lemma map_effectiveChannelMinorMatrix {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {K : ℕ} {L : Finset (Fin K)} (b : PrecodingPairIdx K L) (p' : Fin K) :
    (effectiveChannelMinorMatrix R b p').map (MvPolynomial.map f) =
      effectiveChannelMinorMatrix S b p' := by
  ext a c
  simp only [Matrix.map_apply, effectiveChannelMinorMatrix]
  split_ifs with h
  · cases a using Fin.lastCases <;> simp
  · simp

/-- Functoriality of `effectiveChannelPoly` under ring homomorphisms. -/
lemma map_effectiveChannelPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (K : ℕ) (L : Finset (Fin K)) (idx : EffCoeffIdx K L) :
    MvPolynomial.map f (effectiveChannelPoly R K L idx) = effectiveChannelPoly S K L idx := by
  rw [effectiveChannelPoly, effectiveChannelPoly, map_mul, MvPolynomial.map_X,
    RingHom.map_det (MvPolynomial.map f), RingHom.mapMatrix_apply,
    map_effectiveChannelMinorMatrix]

/-! ### 3. Order-Preserving Node Relabelling Symmetry -/

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, hmem =>
      False.elim (List.not_mem_nil ((hmem b).mpr List.mem_cons_self))
  | a :: as, [], _, _, hmem =>
      False.elim (List.not_mem_nil ((hmem a).mp List.mem_cons_self))
  | a :: as, b :: bs, hp₁, hp₂, hmem => by
      obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp hp₁
      obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp hp₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with heq | h_in_bs
        · exact heq
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with heq | h_in_as
          · exact heq.symm
          · exact False.elim (lt_asymm (ha_lt b h_in_as) (hb_lt a h_in_bs))
      subst hab
      congr 1
      refine list_eq_of_pairwise_lt has hbs fun x ↦ ?_
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact False.elim (lt_irrefl x (ha_lt x hx))
        · exact hx'
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx'
        · exact False.elim (lt_irrefl x (hb_lt x hx))
        · exact hx'

private def splitActiveInterf {K : ℕ} (S : Finset (Fin K)) :
    Fin K ≃ {x : Fin K // x ∈ activeNodes S} ⊕ {x : Fin K // x ∈ S} where
  toFun x := if hx : x ∈ S then Sum.inr ⟨x, hx⟩ else Sum.inl ⟨x, mem_activeNodes_iff.mpr hx⟩
  invFun s := match s with | Sum.inl y => y.1 | Sum.inr y => y.1
  left_inv x := by by_cases hx : x ∈ S <;> simp [hx]
  right_inv := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · have hnot : x ∉ S := mem_activeNodes_iff.mp hx
      simp [hnot]
    · simp [hx]

/-- Order-preserving node bijection mapping `activeNodes (canonicalInterfSet K)` increasingly onto
`activeNodes L` and `canonicalInterfSet K` increasingly onto `L`. -/
private noncomputable def canonicalToInterfEquiv {K : ℕ} {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) : Fin K ≃ Fin K :=
  have hAeq :
      (sortedNodes (activeNodes (canonicalInterfSet K))).length =
        (sortedNodes (activeNodes L)).length := by
    rw [length_sortedNodes, length_sortedNodes,
      card_activeNodes (canonicalInterfSet_mem_rSubsets K), card_activeNodes hL]
  have hLeq :
      (sortedNodes (canonicalInterfSet K)).length = (sortedNodes L).length := by
    rw [length_sortedNodes, length_sortedNodes, card_canonicalInterfSet, mem_rSubsets_iff.mp hL]
  let eA : {x : Fin K // x ∈ activeNodes (canonicalInterfSet K)} ≃o
      {x : Fin K // x ∈ activeNodes L} :=
    (sortedNodesOrderIso (activeNodes (canonicalInterfSet K))).symm.trans
      ((Fin.castOrderIso hAeq).trans (sortedNodesOrderIso (activeNodes L)))
  let eL : {x : Fin K // x ∈ canonicalInterfSet K} ≃o {x : Fin K // x ∈ L} :=
    (sortedNodesOrderIso (canonicalInterfSet K)).symm.trans
      ((Fin.castOrderIso hLeq).trans (sortedNodesOrderIso L))
  (splitActiveInterf (canonicalInterfSet K)).trans
    ((Equiv.sumCongr eA.toEquiv eL.toEquiv).trans (splitActiveInterf L).symm)

private lemma canonicalToInterfEquiv_mem_iff {K : ℕ} {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) (x : Fin K) :
    canonicalToInterfEquiv hL x ∈ L ↔ x ∈ canonicalInterfSet K := by
  by_cases hx : x ∈ canonicalInterfSet K
  · simp only [canonicalToInterfEquiv, splitActiveInterf, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, hx, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
      OrderIso.coe_toEquiv, Subtype.prop]
  · simp only [canonicalToInterfEquiv, splitActiveInterf, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, hx, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl,
      OrderIso.coe_toEquiv, iff_false]
    exact mem_activeNodes_iff.mp (Subtype.prop _)

private lemma canonicalToInterfEquiv_strictMono_active {K : ℕ} {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) {x y : Fin K}
    (hx : x ∉ canonicalInterfSet K) (hy : y ∉ canonicalInterfSet K) (hxy : x < y) :
    canonicalToInterfEquiv hL x < canonicalToInterfEquiv hL y := by
  simp only [canonicalToInterfEquiv, splitActiveInterf, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, hx, hy, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl,
    OrderIso.coe_toEquiv]
  have hAeq :
      (sortedNodes (activeNodes (canonicalInterfSet K))).length =
        (sortedNodes (activeNodes L)).length := by
    rw [length_sortedNodes, length_sortedNodes,
      card_activeNodes (canonicalInterfSet_mem_rSubsets K), card_activeNodes hL]
  let eA : {z : Fin K // z ∈ activeNodes (canonicalInterfSet K)} ≃o
      {z : Fin K // z ∈ activeNodes L} :=
    (sortedNodesOrderIso (activeNodes (canonicalInterfSet K))).symm.trans
      ((Fin.castOrderIso hAeq).trans (sortedNodesOrderIso (activeNodes L)))
  exact eA.strictMono hxy

private lemma sortedNodes_image_canonicalToInterfEquiv {K : ℕ} {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) {U : Finset (Fin K)}
    (hU : ∀ x ∈ U, x ∉ canonicalInterfSet K) :
    sortedNodes (U.image (canonicalToInterfEquiv hL)) =
      (sortedNodes U).map (canonicalToInterfEquiv hL) := by
  refine list_eq_of_pairwise_lt (pairwise_lt_sortedNodes _) ?_ ?_
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (pairwise_lt_sortedNodes U)
    intro x y hx hy hxy
    exact canonicalToInterfEquiv_strictMono_active hL
      (hU x (mem_sortedNodes_iff.mp hx)) (hU y (mem_sortedNodes_iff.mp hy)) hxy
  · intro y
    simp only [mem_sortedNodes_iff, Finset.mem_image, List.mem_map]

private lemma mem_image_equiv_iff {α β : Type*} [DecidableEq β] (e : α ≃ β) (S : Finset α)
    (x : α) :
    e x ∈ S.image e ↔ x ∈ S := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ e.injective heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma image_canonicalToInterfEquiv_precodingPairs {K : ℕ} {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) :
    (precodingPairs K (canonicalInterfSet K)).image
      (fun p ↦ (canonicalToInterfEquiv hL p.1, p.2.image (canonicalToInterfEquiv hL))) =
      precodingPairs K L := by
  let σ := canonicalToInterfEquiv hL
  have hA_img : activeNodes L = (activeNodes (canonicalInterfSet K)).image σ := by
    ext y
    simp only [mem_activeNodes_iff, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      intro hmem
      exact hy (σ.apply_symm_apply y ▸ (canonicalToInterfEquiv_mem_iff hL _).mpr hmem)
    · rintro ⟨x, hx, rfl⟩
      exact fun hmem ↦ hx ((canonicalToInterfEquiv_mem_iff hL x).mp hmem)
  have hnodes_eq :
      sortedNodes (activeNodes L) = (sortedNodes (activeNodes (canonicalInterfSet K))).map σ := by
    rw [hA_img]
    exact sortedNodes_image_canonicalToInterfEquiv hL fun x hx ↦ mem_activeNodes_iff.mp hx
  have hmeq : (sortedNodes (activeNodes L)).length =
      (sortedNodes (activeNodes (canonicalInterfSet K))).length := by
    rw [hnodes_eq, List.length_map]
  let castM : Fin (sortedNodes (activeNodes (canonicalInterfSet K))).length ≃
      Fin (sortedNodes (activeNodes L)).length :=
    (Fin.castOrderIso hmeq.symm).toEquiv
  have hnode_comm : ∀ j : Fin (sortedNodes (activeNodes (canonicalInterfSet K))).length,
      (sortedNodes (activeNodes L))[(castM j).1] =
        σ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1] := by
    intro j
    have hget : ((sortedNodes (activeNodes (canonicalInterfSet K))).map σ)[j.1] =
        σ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1] := List.getElem_map _
    exact (List.getElem_of_eq hnodes_eq _).trans hget
  ext ⟨k', T'⟩
  rw [precodingPairs_def, precodingPairs_def]
  dsimp only
  by_cases hm_pos : 0 < (sortedNodes (activeNodes (canonicalInterfSet K))).length
  · have hmL_pos : 0 < (sortedNodes (activeNodes L)).length := hmeq ▸ hm_pos
    simp only [hm_pos, hmL_pos, ↓reduceDIte, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_filter]
    have hpred : ∀ idx, cyclicPredIndices _ (halfLoad K) (castM idx) =
        (cyclicPredIndices _ (halfLoad K) idx).image castM := by
      intro idx
      ext j'
      simp only [mem_cyclicPredIndices_iff, Finset.mem_image]
      constructor
      · intro hj'
        refine ⟨castM.symm j', ?_, castM.apply_symm_apply j'⟩
        let i_nat : ℕ := idx.1
        let j_nat : ℕ := j'.1
        have hi1 : (castM idx).1 = i_nat := rfl
        have hi2 : idx.1 = i_nat := rfl
        have hj1 : j'.1 = j_nat := rfl
        have hj2 : (castM.symm j').1 = j_nat := rfl
        rw [hi2, hj2]
        rw [hi1, hj1, hmeq] at hj'
        exact hj'
      · rintro ⟨j, hj, rfl⟩
        let i_nat : ℕ := idx.1
        let j_nat : ℕ := j.1
        have hi1 : (castM idx).1 = i_nat := rfl
        have hi2 : idx.1 = i_nat := rfl
        have hj1 : (castM j).1 = j_nat := rfl
        have hj2 : j.1 = j_nat := rfl
        rw [hi1, hj1, hmeq]
        rw [hi2, hj2] at hj
        exact hj
    have hP_img : ∀ idx,
        ((cyclicPredIndices _ (halfLoad K) idx).image
          (fun j ↦ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1])).image σ =
        (cyclicPredIndices _ (halfLoad K) (castM idx)).image
          (fun j' ↦ (sortedNodes (activeNodes L))[j'.1]) := by
      intro idx
      rw [hpred idx, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun j _ ↦ (hnode_comm j).symm
    have hsucc_comm : ∀ idx, castM (cyclicSucc hm_pos idx) = cyclicSucc hmL_pos (castM idx) := by
      intro idx
      ext
      simp [castM, hmeq]
    constructor
    · rintro ⟨⟨k₀, T₀⟩, ⟨idx, t, ht, hp₀⟩, heq_pair⟩
      rcases Prod.mk.inj heq_pair with ⟨rfl, rfl⟩
      refine ⟨castM idx, castM t, ?_, ?_⟩
      · rw [hpred idx]
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hP
        · exact ht (Finset.mem_insert.mpr (Or.inl (castM.injective heq)))
        · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hP
          exact ht (Finset.mem_insert.mpr (Or.inr (castM.injective heq ▸ hj)))
      · have hT_img : (insert (sortedNodes (activeNodes (canonicalInterfSet K)))[t.1]
            ((cyclicPredIndices _ (halfLoad K) idx).image
              (fun j ↦ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1]))).image σ =
            insert (sortedNodes (activeNodes L))[(castM t).1]
              ((cyclicPredIndices _ (halfLoad K) (castM idx)).image
                (fun j' ↦ (sortedNodes (activeNodes L))[j'.1])) := by
          rw [Finset.image_insert, hnode_comm t, hP_img idx]
        have hnode_succ : (sortedNodes (activeNodes L))[(cyclicSucc hmL_pos (castM idx)).1] =
            σ (sortedNodes (activeNodes (canonicalInterfSet K)))[(cyclicSucc hm_pos idx).1] := by
          rw [← hnode_comm (cyclicSucc hm_pos idx)]
          exact congrArg (fun j : Fin (sortedNodes (activeNodes L)).length ↦
            (sortedNodes (activeNodes L))[j.1]) (hsucc_comm idx).symm
        have hkn_iff :
            ((sortedNodes (activeNodes (canonicalInterfSet K)))[(cyclicSucc hm_pos idx).1] ∉
              insert (sortedNodes (activeNodes (canonicalInterfSet K)))[t.1]
                ((cyclicPredIndices _ (halfLoad K) idx).image
                  (fun j ↦ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1]))) ↔
            ((sortedNodes (activeNodes L))[(cyclicSucc hmL_pos (castM idx)).1] ∉
              insert (sortedNodes (activeNodes L))[(castM t).1]
                ((cyclicPredIndices _ (halfLoad K) (castM idx)).image
                  (fun j' ↦ (sortedNodes (activeNodes L))[j'.1]))) := by
          rw [hnode_succ, ← hT_img, mem_image_equiv_iff]
        split_ifs at hp₀ with hcond₀
        · have hcondL : Odd K ∧ _ := ⟨hcond₀.1, hkn_iff.mp hcond₀.2⟩
          split_ifs with hcL
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hp₀ ⊢
            rcases hp₀ with h1 | h2
            · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              refine Or.inl ?_
              rw [Prod.mk.injEq]
              exact ⟨(hnode_comm idx).symm, hT_img⟩
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              refine Or.inr ?_
              rw [Prod.mk.injEq]
              exact ⟨hnode_succ.symm, hT_img⟩
          · exact False.elim (hcL hcondL)
        · have hnotL : ¬ (Odd K ∧ _) := fun hc ↦ hcond₀ ⟨hc.1, hkn_iff.mpr hc.2⟩
          split_ifs with hcL
          · exact False.elim (hnotL hcL)
          · simp only [Finset.mem_singleton] at hp₀ ⊢
            rcases Prod.mk.inj hp₀ with ⟨rfl, rfl⟩
            rw [Prod.mk.injEq]
            exact ⟨(hnode_comm idx).symm, hT_img⟩
    · rintro ⟨idxL, tL, htL, hpL⟩
      let idx := castM.symm idxL
      let t := castM.symm tL
      have hidx : castM idx = idxL := castM.apply_symm_apply idxL
      have ht_eq : castM t = tL := castM.apply_symm_apply tL
      rw [← hidx, ← ht_eq] at htL hpL
      have ht₀ : t ∉ insert idx (cyclicPredIndices _ (halfLoad K) idx) := by
        intro hmem
        apply htL
        rw [hpred idx]
        rcases Finset.mem_insert.mp hmem with heq | hP
        · rw [heq]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)
      have hT_img : (insert (sortedNodes (activeNodes (canonicalInterfSet K)))[t.1]
          ((cyclicPredIndices _ (halfLoad K) idx).image
            (fun j ↦ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1]))).image σ =
          insert (sortedNodes (activeNodes L))[(castM t).1]
            ((cyclicPredIndices _ (halfLoad K) (castM idx)).image
              (fun j' ↦ (sortedNodes (activeNodes L))[j'.1])) := by
        rw [Finset.image_insert, hnode_comm t, hP_img idx]
      have hnode_succ : (sortedNodes (activeNodes L))[(cyclicSucc hmL_pos (castM idx)).1] =
          σ (sortedNodes (activeNodes (canonicalInterfSet K)))[(cyclicSucc hm_pos idx).1] := by
        rw [← hnode_comm (cyclicSucc hm_pos idx)]
        exact congrArg (fun j : Fin (sortedNodes (activeNodes L)).length ↦
          (sortedNodes (activeNodes L))[j.1]) (hsucc_comm idx).symm
      have hkn_iff :
          ((sortedNodes (activeNodes (canonicalInterfSet K)))[(cyclicSucc hm_pos idx).1] ∉
            insert (sortedNodes (activeNodes (canonicalInterfSet K)))[t.1]
              ((cyclicPredIndices _ (halfLoad K) idx).image
                (fun j ↦ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1]))) ↔
          ((sortedNodes (activeNodes L))[(cyclicSucc hmL_pos (castM idx)).1] ∉
            insert (sortedNodes (activeNodes L))[(castM t).1]
              ((cyclicPredIndices _ (halfLoad K) (castM idx)).image
                (fun j' ↦ (sortedNodes (activeNodes L))[j'.1]))) := by
        rw [hnode_succ, ← hT_img, mem_image_equiv_iff]
      set T₀ := insert (sortedNodes (activeNodes (canonicalInterfSet K)))[t.1]
        ((cyclicPredIndices _ (halfLoad K) idx).image
          (fun j ↦ (sortedNodes (activeNodes (canonicalInterfSet K)))[j.1]))
      split_ifs at hpL with hcondL
      · have hcond₀ : Odd K ∧ _ := ⟨hcondL.1, hkn_iff.mpr hcondL.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpL
        rcases hpL with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          refine ⟨(_, T₀), ⟨idx, t, ht₀, ?_⟩, Prod.ext (hnode_comm idx).symm hT_img⟩
          split_ifs with hc₀
          · exact Finset.mem_insert_self _ _
          · exact False.elim (hc₀ hcond₀)
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          refine ⟨(_, T₀), ⟨idx, t, ht₀, ?_⟩, Prod.ext hnode_succ.symm hT_img⟩
          split_ifs with hc₀
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact False.elim (hc₀ hcond₀)
      · have hnot₀ : ¬ (Odd K ∧ _) := fun hc ↦ hcondL ⟨hc.1, hkn_iff.mp hc.2⟩
        simp only [Finset.mem_singleton] at hpL
        rcases Prod.mk.inj hpL with ⟨rfl, rfl⟩
        refine ⟨(_, T₀), ⟨idx, t, ht₀, ?_⟩, Prod.ext (hnode_comm idx).symm hT_img⟩
        split_ifs with hc₀
        · exact False.elim (hnot₀ hc₀)
        · exact Finset.mem_singleton_self _
  · have hmL_neg : ¬ 0 < (sortedNodes (activeNodes L)).length := hmeq ▸ hm_pos
    simp only [hm_pos, hmL_neg, ↓reduceDIte, Finset.image_empty, Finset.notMem_empty]

/-- Node-relabelling symmetry: if the post-ZF effective channel polynomials for the canonical
interference set $\mathcal{L}_0 = \mathrm{canonicalInterfSet}\;K$ are algebraically independent over
`R`, then so are the effective channel polynomials for every interference set
$\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$. -/
theorem algebraicIndependent_effectiveChannelPoly_of_canonical {R : Type*} [CommRing R]
    {K : ℕ} (hK : 5 ≤ K)
    (hcanon : AlgebraicIndependent R (effectiveChannelPoly R K (canonicalInterfSet K)))
    {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K)) :
    AlgebraicIndependent R (effectiveChannelPoly R K L) := by
  let L₀ := canonicalInterfSet K
  have hL₀ : L₀ ∈ rSubsets K (interfCard K) := canonicalInterfSet_mem_rSubsets K
  let σ := canonicalToInterfEquiv hL
  have himg := image_canonicalToInterfEquiv_precodingPairs hL
  let pairMap : (Fin K × Finset (Fin K)) ≃ (Fin K × Finset (Fin K)) :=
    { toFun := fun p ↦ (σ p.1, p.2.image σ)
      invFun := fun p ↦ (σ.symm p.1, p.2.image σ.symm)
      left_inv := fun ⟨k, T⟩ ↦ by simp [Finset.image_image, Function.comp_def]
      right_inv := fun ⟨k, T⟩ ↦ by simp [Finset.image_image, Function.comp_def] }
  have hpair_mem : ∀ p, pairMap p ∈ precodingPairs K L ↔ p ∈ precodingPairs K L₀ := by
    intro p
    rw [← himg, Finset.mem_image]
    exact ⟨fun ⟨q, hq, heq⟩ ↦ pairMap.injective heq ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
  let pairEquiv : PrecodingPairIdx K L₀ ≃ PrecodingPairIdx K L :=
    { toFun := fun b ↦ ⟨pairMap b.1, (hpair_mem b.1).mpr b.2⟩
      invFun := fun b ↦ ⟨pairMap.symm b.1, (hpair_mem (pairMap.symm b.1)).mp (by simp [b.2])⟩
      left_inv := fun b ↦ Subtype.ext (pairMap.left_inv b.1)
      right_inv := fun b ↦ Subtype.ext (pairMap.right_inv b.1) }
  let offDiagEquiv : OffDiagPair K ≃ OffDiagPair K :=
    { toFun := fun e ↦ ⟨(σ e.1.1, σ e.1.2), fun h ↦ e.2 (σ.injective h)⟩
      invFun := fun e ↦ ⟨(σ.symm e.1.1, σ.symm e.1.2), fun h ↦ e.2 (σ.symm.injective h)⟩
      left_inv := fun e ↦ Subtype.ext (Prod.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _))
      right_inv := fun e ↦ Subtype.ext (Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _)) }
  let varEquiv : SchemeVar K L₀ ≃ SchemeVar K L := Equiv.sumCongr pairEquiv offDiagEquiv
  let coeffEquiv : EffCoeffIdx K L₀ ≃ EffCoeffIdx K L :=
    { toFun := fun idx ↦
        ⟨pairEquiv idx.1, ⟨σ idx.2.1, by
          rcases Finset.mem_insert.mp idx.2.2 with heq | hmem
          · exact Finset.mem_insert.mpr (Or.inl (congrArg σ heq))
          · exact Finset.mem_insert_of_mem ((canonicalToInterfEquiv_mem_iff hL _).mpr hmem)⟩⟩
      invFun := fun idx ↦
        ⟨pairEquiv.symm idx.1, ⟨σ.symm idx.2.1, by
          rcases Finset.mem_insert.mp idx.2.2 with heq | hmem
          · refine Finset.mem_insert.mpr (Or.inl ?_)
            simpa [pairEquiv, pairMap] using congrArg σ.symm heq
          · refine Finset.mem_insert_of_mem ((canonicalToInterfEquiv_mem_iff hL _).mp ?_)
            simpa [σ] using hmem⟩⟩
      left_inv := fun ⟨b, ⟨p', _⟩⟩ ↦ by
        have hb_eq : pairEquiv.symm (pairEquiv b) = b := pairEquiv.left_inv b
        refine Sigma.ext hb_eq ?_
        exact (Subtype.heq_iff_coe_eq (fun x ↦ by
          dsimp only
          rw [hb_eq])).mpr (σ.symm_apply_apply p')
      right_inv := fun ⟨b, ⟨p', _⟩⟩ ↦ by
        have hb_eq : pairEquiv (pairEquiv.symm b) = b := pairEquiv.right_inv b
        refine Sigma.ext hb_eq ?_
        exact (Subtype.heq_iff_coe_eq (fun x ↦ by
          dsimp only
          rw [hb_eq])).mpr (σ.apply_symm_apply p') }
  have h_mapped : AlgebraicIndependent R
      (⇑(MvPolynomial.renameEquiv R varEquiv).toAlgHom ∘
        effectiveChannelPoly R K L₀) :=
    hcanon.map' (MvPolynomial.renameEquiv R varEquiv).injective
  rw [← algebraicIndependent_equiv coeffEquiv]
  have hfun_eq : (effectiveChannelPoly R K L ∘ coeffEquiv) =
      (⇑(MvPolynomial.renameEquiv R varEquiv).toAlgHom ∘ effectiveChannelPoly R K L₀) := by
    funext idx
    simp only [Function.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.renameEquiv_apply,
      effectiveChannelPoly, map_mul, MvPolynomial.rename_X]
    congr 1
    have hb₀ := mem_precodingPairs_valid hK hL₀ idx.1.2
    have hbL := mem_precodingPairs_valid hK hL (pairEquiv idx.1).2
    have hS_img : zfNodeSet K L (pairEquiv idx.1).1.1 (pairEquiv idx.1).1.2 =
        (zfNodeSet K L₀ idx.1.1.1 idx.1.1.2).image σ := by
      ext y
      simp only [mem_zfNodeSet_iff, Finset.mem_image]
      have hk_pair : (pairEquiv idx.1).1.1 = σ idx.1.1.1 := rfl
      have hT_pair : (pairEquiv idx.1).1.2 = idx.1.1.2.image σ := rfl
      rw [hk_pair, hT_pair]
      constructor
      · rintro ⟨hyT, hyL, hyk⟩
        refine ⟨σ.symm y, ⟨?_, ?_, ?_⟩, σ.apply_symm_apply y⟩
        · intro hmem
          exact hyT (σ.apply_symm_apply y ▸ Finset.mem_image_of_mem σ hmem)
        · intro hmem
          have hy_in : σ (σ.symm y) ∈ L := (canonicalToInterfEquiv_mem_iff hL _).mpr hmem
          rw [σ.apply_symm_apply] at hy_in
          exact hyL hy_in
        · intro heq
          exact hyk (by rw [← heq, σ.apply_symm_apply])
      · rintro ⟨x, ⟨hxT, hxL, hxk⟩, rfl⟩
        refine ⟨?_, ?_, fun h ↦ hxk (σ.injective h)⟩
        · rwa [mem_image_equiv_iff]
        · intro hmem
          exact hxL ((canonicalToInterfEquiv_mem_iff hL x).mp hmem)
    have hsNodes : sortedNodes (zfNodeSet K L (pairEquiv idx.1).1.1 (pairEquiv idx.1).1.2) =
        (sortedNodes (zfNodeSet K L₀ idx.1.1.1 idx.1.1.2)).map σ := by
      rw [hS_img]
      exact sortedNodes_image_canonicalToInterfEquiv hL
        fun x hx ↦ (mem_zfNodeSet_iff.mp hx).2.1
    have htNodes : sortedNodes (pairEquiv idx.1).1.2 = (sortedNodes idx.1.1.2).map σ :=
      sortedNodes_image_canonicalToInterfEquiv hL
        fun x hx ↦ Finset.disjoint_left.mp hb₀.2.1 hx
    have hn_eq :
        (sortedNodes (zfNodeSet K L (pairEquiv idx.1).1.1 (pairEquiv idx.1).1.2)).length =
          (sortedNodes (zfNodeSet K L₀ idx.1.1.1 idx.1.1.2)).length := by
      rw [hsNodes, List.length_map]
    have hcard₀ :
        (sortedNodes (zfNodeSet K L₀ idx.1.1.1 idx.1.1.2)).length + 1 =
          (sortedNodes idx.1.1.2).length := by
      have h1 := card_zfNodeSet hK hL₀ idx.1.2
      have h2 := mem_rSubsets_iff.mp hb₀.2.2.1
      have h3 := two_le_halfLoad hK
      rw [length_sortedNodes, length_sortedNodes]
      omega
    have hcardL :
        (sortedNodes (zfNodeSet K L (pairEquiv idx.1).1.1 (pairEquiv idx.1).1.2)).length + 1 =
          (sortedNodes (pairEquiv idx.1).1.2).length := by
      rw [hn_eq, htNodes, List.length_map]
      exact hcard₀
    have hp'₀ : idx.2.1 ∉ idx.1.1.2 := by
      rcases Finset.mem_insert.mp idx.2.2 with heq | hmem
      · rw [heq]; exact hb₀.2.2.2
      · exact Finset.disjoint_right.mp hb₀.2.1 hmem
    have hp'L : σ idx.2.1 ∉ (pairEquiv idx.1).1.2 := by
      rcases Finset.mem_insert.mp (coeffEquiv idx).2.2 with heq | hmem
      · rw [show σ idx.2.1 = (coeffEquiv idx).2.1 from rfl, heq]; exact hbL.2.2.2
      · exact Finset.disjoint_right.mp hbL.2.1 hmem
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    let castN1 := (Fin.castOrderIso (congrArg (· + 1) hn_eq.symm)).toEquiv
    change (effectiveChannelMinorMatrix R (pairEquiv idx.1) (σ idx.2.1)).det =
      ((MvPolynomial.rename (R := R) varEquiv).toRingHom.mapMatrix
        (effectiveChannelMinorMatrix R idx.1 idx.2.1)).det
    rw [← Matrix.det_reindex_self castN1.symm
      (effectiveChannelMinorMatrix R (pairEquiv idx.1) (σ idx.2.1))]
    congr 1
    refine Matrix.ext fun a c ↦ ?_
    have ht_get : (sortedNodes (pairEquiv idx.1).1.2)[(castN1 c).1] =
        σ (sortedNodes idx.1.1.2)[c.1] :=
      (List.getElem_of_eq htNodes _).trans (List.getElem_map _)
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, effectiveChannelMinorMatrix,
      hcard₀, hp'₀, hcardL, hp'L, not_false_eq_true, and_self, ↓reduceDIte, Matrix.of_apply]
    cases a using Fin.lastCases with
    | last =>
      have hlast : castN1 (Fin.last _) = Fin.last _ := by ext; simp [castN1]
      rw [hlast]
      simp only [Fin.lastCases_last, MvPolynomial.rename_X]
      congr 1
      apply congrArg Sum.inr
      exact Subtype.ext (Prod.ext rfl ht_get)
    | cast a₀ =>
      have hcast : castN1 a₀.castSucc = (Fin.cast hn_eq.symm a₀).castSucc := by
        ext; simp [castN1]
      have hs_get :
          (sortedNodes (zfNodeSet K L (pairEquiv idx.1).1.1 (pairEquiv idx.1).1.2))[a₀.1] =
            σ (sortedNodes (zfNodeSet K L₀ idx.1.1.1 idx.1.1.2))[a₀.1] :=
        (List.getElem_of_eq hsNodes _).trans (List.getElem_map _)
      rw [hcast]
      simp only [Fin.lastCases_castSucc, MvPolynomial.rename_X]
      congr 1
      apply congrArg Sum.inr
      exact Subtype.ext (Prod.ext hs_get ht_get)
  rw [hfun_eq]
  exact h_mapped

end Papers.arxiv_2601_11844
