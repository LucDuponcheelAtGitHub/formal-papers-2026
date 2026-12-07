module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351v1,
   https://arxiv.org/abs/2607.10351v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10351.MonomialSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# The Subgroup Chain $V \le \mathcal{M}_2(K) < L_K(1, 2)^\times$ and $\GL_\infty(K)$

This module formalizes the remaining subgroup results of Section 6 (`sec:subgroups`) from
Huynh Viet Khanh and Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*
(`arXiv:2607.10351v1`), building on `Papers.arxiv_2607_10351.MonomialSubgroup`:

* The subgroup chain $V \le \mathcal{M}_2(K) < L_K(1, 2)^\times$ (`thompsonV_le_monomialSubgroup`,
  `thompsonV_lt_monomialSubgroup_of_nontrivial`, `monomialSubgroup_eq_thompsonV_of_subsingleton`,
  `monomialSubgroup_lt_top`).
* Proposition 6.2 (`prop:GL-infinity`): the injective group homomorphism
  $\Phi : \GL_\infty(K) = \varinjlim_n \GL_n(K) \hookrightarrow L_K(1, 2)^\times$ landing inside
  $\mathrm{LM}_2(K)$ (`glInfLeafSet`, `glInfMap`, `glInfMap_stabilizeGL`, `glInfinityEmbedding`,
  `glInfinityEmbedding_of`, `glInfinityEmbedding_injective`,
  `range_glInfinityEmbedding_subset_leafMatrixSet`).

## Main declarations

* `Papers.arxiv_2607_10351.thompsonV_le_monomialSubgroup`,
  `Papers.arxiv_2607_10351.thompsonV_lt_monomialSubgroup_of_nontrivial`,
  `Papers.arxiv_2607_10351.monomialSubgroup_eq_thompsonV_of_subsingleton`,
  `Papers.arxiv_2607_10351.monomialSubgroup_lt_top`: the subgroup chain
  $V \le \mathcal{M}_2(K) < L_K(1, 2)^\times$.
* `Papers.arxiv_2607_10351.glInfLeafSet`, `Papers.arxiv_2607_10351.glInfMap`,
  `Papers.arxiv_2607_10351.glInfMap_stabilizeGL`,
  `Papers.arxiv_2607_10351.glInfinityEmbedding`,
  `Papers.arxiv_2607_10351.glInfinityEmbedding_of`,
  `Papers.arxiv_2607_10351.glInfinityEmbedding_injective`,
  `Papers.arxiv_2607_10351.range_glInfinityEmbedding_subset_leafMatrixSet`: injective embedding
  $\Phi : \GL_\infty(K) \hookrightarrow L_K(1, 2)^\times$ with image in $\mathrm{LM}_2(K)$
  (`prop:GL-infinity`).
* `Papers.arxiv_2607_10351.witness_subgroups`: unconditional non-vacuity witness over
  $\mathbb{Q}$ and $\mathbb{F}_2$.

## Source correspondence

* Section 6 (`sec:subgroups` and Proposition 6.2 `prop:GL-infinity`) of `arXiv:2607.10351v1`.

## Formalization notes

None.
-/

public section

open scoped BigOperators
open TauCeti TauCeti.LeavittPathAlgebra

namespace Papers.arxiv_2607_10351

/-! ### The proper subgroup chain $V \le \mathcal{M}_2(K) < L_K(1, 2)^\times$ -/

/-- Inclusion $V \le \mathcal{M}_2(K)$. -/
theorem thompsonV_le_monomialSubgroup (K : Type*) [Field K] :
    thompsonV K ≤ monomialSubgroup K := by
  intro u hu
  obtain ⟨n, A, B, rfl⟩ := (mem_thompsonV_iff K).mp hu
  exact (mem_monomialSubgroup_iff K).mpr
    ⟨n, A, B, 1, PaperLib.Matrix.GeneralLinearGroup.isMonomial_one, rfl⟩

private theorem exists_word_prefix_leaf {n : ℕ} (B : OrderedLeafSet 2 n) (w : Word 2)
    (hw : B.maxWordLen ≤ w.length) :
    ∃ (j : Fin n) (δ : Word 2), w = B.word j ++ δ := by
  let j : Fin n := B.leafIdx (prependWord w (fun _ ↦ 0))
  have hBj_len : (B.word j).length ≤ w.length := le_trans (B.length_le_maxWordLen j) hw
  let δ : Word 2 := List.ofFn fun m : Fin (w.length - (B.word j).length) ↦
    w[(B.word j).length + m.val]'(by omega)
  refine ⟨j, δ, List.ext_getElem (by simp [δ]; omega) fun m hm₁ _ ↦ ?_⟩
  by_cases hm : m < (B.word j).length
  · rw [List.getElem_append_left hm]
    have hmem := mem_cylinder_iff.mp (B.mem_cylinder_leafIdx (prependWord w (fun _ ↦ 0))) ⟨m, hm⟩
    rwa [prependWord_apply_lt w _ (Nat.lt_of_lt_of_le hm hBj_len)] at hmem
  · rw [List.getElem_append_right (Nat.le_of_not_gt hm)]
    simp only [δ, List.getElem_ofFn]
    congr 1
    omega

/-- Properness $V < \mathcal{M}_2(K)$ whenever $K^\times$ is nontrivial ($K \ne \mathbb{F}_2$),
witnessed by $\lambda e e^* + f f^*$ for $\lambda \in K^\times \setminus \{1\}$. -/
theorem thompsonV_lt_monomialSubgroup_of_nontrivial (K : Type*) [Field K] [Nontrivial Kˣ] :
    thompsonV K < monomialSubgroup K := by
  refine lt_of_le_of_ne (thompsonV_le_monomialSubgroup K) fun heq ↦ ?_
  obtain ⟨c, hc⟩ := exists_ne (1 : Kˣ)
  let t : Fin 2 → Kˣ := ![c, 1]
  let u : (leavittAlgebra K 2)ˣ :=
    leafMatrixUnit K (OrderedLeafSet.petals 2) (TauCeti.diagGL t) (OrderedLeafSet.petals 2)
  obtain ⟨n, A, B, hAB⟩ := (mem_thompsonV_iff K).mp <| heq ▸
    (mem_monomialSubgroup_iff_exists_diagGL K).mpr
      ⟨2, OrderedLeafSet.petals 2, OrderedLeafSet.petals 2, t, rfl⟩
  let N : ℕ := B.maxWordLen + 1
  let w : Word 2 := [0] ++ List.replicate N 0
  have hlhs : (u : leavittAlgebra K 2) * realWord K 2 w = (c : K) • realWord K 2 w := by
    simpa [u, t, w] using leafMatrixUnit_diag_mul_realWord_append K
      (OrderedLeafSet.petals 2) (OrderedLeafSet.petals 2) t 0 (List.replicate N 0)
  obtain ⟨j, δ, hw_eq⟩ := exists_word_prefix_leaf B w (by dsimp only [w, N]; simp; omega)
  have hrhs : (u : leavittAlgebra K 2) * realWord K 2 w = realWord K 2 (A.word j ++ δ) := by
    have hAB' : ((u : leavittAlgebra K 2) : leavittAlgebra K 2) =
        ((leafMatrixUnit K A (TauCeti.diagGL 1) B : (leavittAlgebra K 2)ˣ) :
          leavittAlgebra K 2) := by rw [map_one, hAB]
    rw [hAB', hw_eq, leafMatrixUnit_diag_mul_realWord_append, Pi.one_apply, Units.val_one, one_smul]
  by_cases hwA : w = A.word j ++ δ
  · have hlin : ((c : K) - 1) • realWord K 2 (A.word j ++ δ) = 0 := by
      rw [sub_smul, one_smul, ← hwA, ← hlhs, hrhs, hwA, sub_self]
    have hcoeff := linearIndependent_iff'.mp (linearIndependent_realWord K (by decide : 2 ≤ 2))
      {A.word j ++ δ} (fun _ ↦ (c : K) - 1) (by simpa using hlin)
      (A.word j ++ δ) (Finset.mem_singleton_self _)
    exact hc (Units.ext (sub_eq_zero.mp hcoeff))
  · exact false_of_smul_realWord_eq_smul_of_ne (Units.ne_zero c) hwA
      (by rw [← hlhs, hrhs, one_smul])

/-- Equality $\mathcal{M}_2(K) = V$ when $K^\times$ is trivial ($K \simeq \mathbb{F}_2$). -/
theorem monomialSubgroup_eq_thompsonV_of_subsingleton (K : Type*) [Field K] [Subsingleton Kˣ] :
    monomialSubgroup K = thompsonV K := by
  apply le_antisymm _ (thompsonV_le_monomialSubgroup K)
  rintro u hu
  obtain ⟨n, A, B, t, rfl⟩ := (mem_monomialSubgroup_iff_exists_diagGL K).mp hu
  have ht : TauCeti.diagGL t = 1 := by
    ext i j
    simp [Matrix.one_apply, Subsingleton.elim (t i) 1]
  rw [ht]
  exact leafMatrixUnit_one_mem_thompsonV K A B

private theorem ne_smul_realWord_of_realWord_add {K : Type*} [Field K] {u₁ u₂ u₃ : Word 2}
    {c : K} (hu12 : u₁ ≠ u₂)
    (heq : realWord K 2 u₁ + realWord K 2 u₂ = c • realWord K 2 u₃) : False := by
  by_cases h13 : u₁ = u₃
  · subst h13
    have h2 : (1 : K) • realWord K 2 u₂ = (c - 1) • realWord K 2 u₁ := by
      rw [one_smul, sub_smul, one_smul, ← heq]
      abel
    exact false_of_smul_realWord_eq_smul_of_ne one_ne_zero hu12.symm h2
  · let s : Finset (Word 2) := {u₁, u₂, u₃}
    let coeff : Word 2 → K := fun v ↦
      (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0) + (if v = u₃ then -c else 0)
    have hsum : ∑ v ∈ s, coeff v • realWord K 2 v = 0 := by
      simp only [coeff, add_smul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single u₁ (fun v _ hv ↦ by simp [hv]) (by simp [s]),
        Finset.sum_eq_single u₂ (fun v _ hv ↦ by simp [hv]) (by simp [s]),
        Finset.sum_eq_single u₃ (fun v _ hv ↦ by simp [hv]) (by simp [s])]
      simpa [neg_smul, ← sub_eq_add_neg, sub_eq_zero] using heq
    have hcoeff := linearIndependent_iff'.mp (linearIndependent_realWord K (by decide : 2 ≤ 2))
      s coeff hsum u₁ (Finset.mem_insert_self _ _)
    simp [coeff, hu12, h13] at hcoeff

/-- Strict inclusion $\mathcal{M}_2(K) < L_K(1, 2)^\times$ for every field $K$, witnessed by the
elementary transvection $q = e e^* + e f^* + f f^* = u((e, f), \bigl(\begin{smallmatrix} 1 & 1 \\
0 & 1 \end{smallmatrix}\bigr), (e, f)) \notin \mathcal{M}_2(K)$. -/
theorem monomialSubgroup_lt_top (K : Type*) [Field K] :
    monomialSubgroup K < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  let q : (leavittAlgebra K 2)ˣ :=
    leafMatrixUnit K (OrderedLeafSet.petals 2)
      (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : K))
      (OrderedLeafSet.petals 2)
  obtain ⟨n, A, B, t, hAB⟩ :=
    (mem_monomialSubgroup_iff_exists_diagGL K).mp (htop ▸ Subgroup.mem_top q)
  let N : ℕ := B.maxWordLen + 1
  let w : Word 2 := List.replicate N 1
  have hw_decomp : w = [1] ++ List.replicate (N - 1) 1 := by
    have hN : N = (N - 1) + 1 := by dsimp only [N]; omega
    conv_lhs => rw [show w = List.replicate ((N - 1) + 1) 1 by simp only [w, ← hN]]
    rw [List.replicate_succ]
    rfl
  have hlhs : (q : leavittAlgebra K 2) * realWord K 2 w =
      realWord K 2 ([0] ++ List.replicate (N - 1) 1) + realWord K 2 w := by
    simp only [q, coe_leafMatrixUnit, TauCeti.coe_transvectionUnit_eq_one_add_single,
      leafMatrix_add, leafMatrix_one, leafMatrix_single, OrderedLeafSet.petals_word,
      add_mul, one_mul, map_one]
    rw [hw_decomp, mul_assoc (realWord K 2 [0]), ghostWord_mul_realWord_of_prefix_left,
      ← realWord_append, add_comm]
  obtain ⟨j, δ, hw_eq⟩ := exists_word_prefix_leaf B w (by dsimp only [w, N]; simp)
  have hrhs : (q : leavittAlgebra K 2) * realWord K 2 w =
      (t j : K) • realWord K 2 (A.word j ++ δ) := by
    rw [← hAB, hw_eq, leafMatrixUnit_diag_mul_realWord_append]
  have hu12 : ([0] ++ List.replicate (N - 1) 1 : Word 2) ≠ w := by
    intro h
    have h0 := congrArg List.head? h
    simp [hw_decomp] at h0
  exact ne_smul_realWord_of_realWord_add hu12 (hlhs.symm.trans hrhs)

/-! ### Embedding $\GL_\infty(K)$ into $L_K(1, 2)^\times$ (`prop:GL-infinity`) -/

private def glInfWord (n : ℕ) (k : Fin (n + 1)) : Word 2 :=
  if k.val < n then List.replicate k.val 0 ++ [1] else List.replicate n 0

/-- The infinite-comb ordered binary leaf set
$C_n = (f, ef, \ldots, e^{n-1}f, e^n)$ of cardinality $n + 1$. -/
def glInfLeafSet (n : ℕ) : OrderedLeafSet 2 (n + 1) where
  word := glInfWord n
  injective a b h := by
    dsimp only [glInfWord] at h
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [ha, hb, ↓reduceIte] at h
      have hlen := congrArg List.length h
      simp at hlen
      exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at h
      have hmem : (1 : Fin 2) ∈ List.replicate n 0 := h ▸ (by simp)
      exact absurd (List.mem_replicate.mp hmem).2 (by decide)
    · simp only [ha, hb, ↓reduceIte] at h
      have hmem : (1 : Fin 2) ∈ List.replicate n 0 := h.symm ▸ (by simp)
      exact absurd (List.mem_replicate.mp hmem).2 (by decide)
    · exact Fin.ext (by omega)
  isLeafSet := by
    have hincomp : ∀ a b : Fin (n + 1), a ≠ b →
        PrefixIncomparable (glInfWord n a) (glInfWord n b) := by
      suffices hlt : ∀ a b : Fin (n + 1), a.val < b.val →
          PrefixIncomparable (glInfWord n a) (glInfWord n b) from fun a b hab ↦
        (lt_or_gt_of_ne (Fin.val_ne_of_ne hab)).elim (hlt a b) fun h ↦ (hlt b a h).symm
      intro a b hab
      have ha : a.val < n := by omega
      rw [prefixIncomparable_iff]
      simp only [glInfWord, ha, ↓reduceIte]
      refine ⟨fun hpref ↦ ?_, fun hpref ↦ ?_⟩
      · have hget := hpref.getElem
          (by simp : a.val < (List.replicate a.val 0 ++ ([1] : Word 2)).length)
        by_cases hb : b.val < n
        · simp only [hb, ↓reduceIte] at hget
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [hab])] at hget
          simp at hget
        · simp only [hb, ↓reduceIte] at hget
          rw [List.getElem_append_right (by simp)] at hget
          simp at hget
      · by_cases hb : b.val < n
        · have hlen := hpref.length_le
          simp only [hb, ↓reduceIte] at hlen
          simp at hlen
          omega
        · have hget := hpref.getElem (by simp [hb, ha] :
            a.val < (if b.val < n then List.replicate b.val 0 ++ ([1] : Word 2)
              else List.replicate n 0).length)
          simp only [hb, ↓reduceIte] at hget
          rw [List.getElem_append_right (by simp)] at hget
          simp at hget
    rw [isLeafSet_iff]
    intro ξ
    have hex_idx : ∃ idx : Fin (n + 1), ξ ∈ cylinder (glInfWord n idx) := by
      by_cases hex : ∃ m < n, ξ m = 1
      · classical
        let k₀ : ℕ := Nat.find hex
        have hk₀_spec : k₀ < n ∧ ξ k₀ = 1 := Nat.find_spec hex
        have hk₀_min : ∀ m < k₀, ξ m ≠ 1 := fun m hm ↦ not_and.mp (Nat.find_min hex hm) (by omega)
        refine ⟨⟨k₀, by omega⟩, ?_⟩
        simp only [glInfWord, hk₀_spec.1, ↓reduceIte, mem_cylinder_iff]
        intro m
        have hm_lt : m.val < k₀ + 1 := by simpa using m.isLt
        by_cases hm : m.val < k₀
        · rw [List.getElem_append_left (by simp [hm]), List.getElem_replicate]
          have hne1 := hk₀_min m.val hm
          generalize hxm : ξ m.val = c
          fin_cases c <;> simp_all
        · simp [show m.val = k₀ by omega, hk₀_spec.2]
      · push Not at hex
        refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
        simp only [glInfWord, lt_irrefl, ↓reduceIte, mem_cylinder_iff]
        intro m
        have hm_lt : m.val < n := by simpa using m.isLt
        simp only [List.getElem_replicate]
        have hne1 := hex m.val hm_lt
        generalize hxm : ξ m.val = c
        fin_cases c <;> simp_all
    obtain ⟨idx, hξ_idx⟩ := hex_idx
    refine ⟨glInfWord n idx, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ idx), hξ_idx⟩, ?_⟩
    rintro v ⟨hv, hξv⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    by_contra hne
    exact Set.disjoint_left.mp
      (disjoint_cylinder_of_incomparable (hincomp j idx fun h ↦ hne (by rw [h]))) hξv hξ_idx

@[simp]
theorem glInfLeafSet_word_castSucc (n : ℕ) (k : Fin n) :
    (glInfLeafSet n).word k.castSucc = List.replicate k.val 0 ++ [1] := by
  simp [glInfLeafSet, glInfWord, k.isLt]

@[simp]
theorem glInfLeafSet_word_last (n : ℕ) :
    (glInfLeafSet n).word (Fin.last n) = List.replicate n 0 := by
  simp [glInfLeafSet, glInfWord]

/-- The finite-stage embedding $\Phi_n : \GL_n(K) \to L_K(1, 2)^\times$ sending
$M \mapsto u(C_n, \mathrm{diag}(M, 1), C_n)$. -/
noncomputable def glInfMap (K : Type*) [Field K] (n : ℕ) :
    GL (Fin n) K →* (leavittAlgebra K 2)ˣ where
  toFun M :=
    leafMatrixUnit K (glInfLeafSet n)
      ((finSumFinEquiv (m := n) (n := 1)).reindexGL K
        (TauCeti.fromBlocksGL (M, (1 : GL (Fin 1) K))))
      (glInfLeafSet n)
  map_one' := by
    have h1 : (finSumFinEquiv (m := n) (n := 1)).reindexGL K
        (TauCeti.fromBlocksGL ((1 : GL (Fin n) K), (1 : GL (Fin 1) K))) = 1 := by
      rw [← TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL, map_one]
    rw [h1]
    ext
    simp
  map_mul' M N := by
    have hprod : (M * N, (1 : GL (Fin 1) K)) = (M, 1) * (N, 1) := by simp
    rw [hprod, map_mul, map_mul, leafMatrixUnit_mul]

private theorem sum_glInf_stabilizeGL (K : Type*) [Field K] (m : ℕ) (U : GL (Fin m) K)
    (w : ℕ → Word 2) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      algebraMap K (leavittAlgebra K 2)
        ((TauCeti.stabilizeGL K (Nat.le_succ m) U : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j) *
        realWord K 2 (w i.val) * ghostWord K 2 (w j.val)) =
    (∑ i : Fin m, ∑ j : Fin m,
      algebraMap K (leavittAlgebra K 2) (U i j) *
        realWord K 2 (w i.val) * ghostWord K 2 (w j.val)) +
    realWord K 2 (w m) * ghostWord K 2 (w m) := by
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib, TauCeti.coe_stabilizeGL_apply,
    Fin.val_castSucc, Fin.val_last]
  have h11 : ∀ i j : Fin m, (if hij : i.val < m ∧ j.val < m then U ⟨i.val, hij.1⟩ ⟨j.val, hij.2⟩
      else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i.castSucc j.castSucc) = U i j :=
    fun i j ↦ by simp [i.isLt, j.isLt]
  have h12 : ∀ i : Fin m, (if hij : i.val < m ∧ m < m then U ⟨i.val, hij.1⟩ ⟨m, hij.2⟩
      else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i.castSucc (Fin.last m)) = 0 :=
    fun i ↦ by simp [Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
  have h21 : ∀ j : Fin m, (if hij : m < m ∧ j.val < m then U ⟨m, hij.1⟩ ⟨j.val, hij.2⟩
      else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) j.castSucc) = 0 :=
    fun j ↦ by simp [Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
  have h22 : (if hij : m < m ∧ m < m then U ⟨m, hij.1⟩ ⟨m, hij.2⟩
      else (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m)) = 1 := by simp
  conv_lhs => arg 1; arg 1; arg 2; ext i; arg 2; ext j; rw [h11 i j]
  conv_lhs => arg 1; arg 2; arg 2; ext i; rw [h12 i]
  conv_lhs => arg 2; arg 1; arg 2; ext j; rw [h21 j]
  conv_lhs => arg 2; arg 2; rw [h22]
  simp

private theorem leafMatrix_glInfLeafSet_stabilizeGL (K : Type*) [Field K] (m : ℕ)
    (M : GL (Fin m) K) :
    leafMatrix K (glInfLeafSet m)
      (TauCeti.stabilizeGL K (Nat.le_succ m) M : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      (glInfLeafSet m) =
      (∑ i : Fin m, ∑ j : Fin m,
        algebraMap K (leavittAlgebra K 2) (M i j) *
          realWord K 2 (List.replicate i.val 0 ++ ([1] : Word 2)) *
          ghostWord K 2 (List.replicate j.val 0 ++ ([1] : Word 2))) +
      realWord K 2 (List.replicate m 0) * ghostWord K 2 (List.replicate m 0) := by
  have h := sum_glInf_stabilizeGL K m M
    (fun k ↦ if k < m then List.replicate k 0 ++ ([1] : Word 2) else List.replicate m 0)
  simpa [leafMatrix_def, glInfLeafSet, glInfWord] using h

/-- Compatibility of $\Phi_n$ with the stabilization embeddings $\GL_n(K) \hookrightarrow
\GL_{n+1}(K)$ (`prop:GL-infinity`). -/
theorem glInfMap_stabilizeGL (K : Type*) [Field K] (n : ℕ) (M : GL (Fin n) K) :
    glInfMap K (n + 1) (TauCeti.stabilizeGL K (Nat.le_succ n) M) = glInfMap K n M := by
  ext
  simp only [glInfMap, MonoidHom.coe_mk, OneHom.coe_mk, coe_leafMatrixUnit,
    ← TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL]
  rw [leafMatrix_glInfLeafSet_stabilizeGL, leafMatrix_glInfLeafSet_stabilizeGL,
    sum_glInf_stabilizeGL K n M (fun k ↦ List.replicate k 0 ++ ([1] : Word 2))]
  have hlayer1 :
      realWord K 2 (List.replicate n (0 : Fin 2) ++ [1]) *
          ghostWord K 2 (List.replicate n (0 : Fin 2) ++ [1]) +
        realWord K 2 (List.replicate (n + 1) (0 : Fin 2)) *
          ghostWord K 2 (List.replicate (n + 1) (0 : Fin 2)) =
      realWord K 2 (List.replicate n (0 : Fin 2)) *
        ghostWord K 2 (List.replicate n (0 : Fin 2)) := by
    have href := realWord_mul_ghostWord_eq_sum_layer K
      (List.replicate n (0 : Fin 2)) (List.replicate n (0 : Fin 2)) 1
    have hsum : (∑ w : Fin 1 → Fin 2,
        realWord K 2 (List.replicate n (0 : Fin 2) ++ List.ofFn w) *
          ghostWord K 2 (List.replicate n (0 : Fin 2) ++ List.ofFn w)) =
        ∑ c : Fin 2, realWord K 2 (List.replicate n (0 : Fin 2) ++ [c]) *
          ghostWord K 2 (List.replicate n (0 : Fin 2) ++ [c]) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ fun w ↦ ?_
      rw [show List.ofFn w = [w ⟨0, Nat.zero_lt_one⟩] from
        List.ext_getElem (by simp) fun i hi₁ _ ↦ by
          have hi0 : i = 0 := by simp at hi₁; omega
          subst hi0
          rfl]
      rfl
    rw [hsum, Fin.sum_univ_two, ← List.replicate_succ'] at href
    rw [href, add_comm]
  simp only [add_assoc, hlayer1]

/-- The induced group homomorphism $\Phi : \GL_\infty(K) = \varinjlim_n \GL_n(K) \to
L_K(1, 2)^\times$ (`prop:GL-infinity`). -/
noncomputable def glInfinityEmbedding (K : Type*) [Field K] :
    TauCeti.StableGeneralLinearGroup K →* (leavittAlgebra K 2)ˣ :=
  TauCeti.StableGeneralLinearGroup.lift (glInfMap K) (by
    intro m n h
    induction h with
    | refl => intro M; rw [TauCeti.stabilizeGL_refl, MonoidHom.id_apply]
    | @step k hk ih =>
      intro M
      rw [← TauCeti.stabilizeGL_stabilizeGL hk (Nat.le_succ k), glInfMap_stabilizeGL, ih M])

@[simp]
theorem glInfinityEmbedding_of (K : Type*) [Field K] (n : ℕ) (M : GL (Fin n) K) :
    glInfinityEmbedding K (TauCeti.StableGeneralLinearGroup.of K n M) = glInfMap K n M :=
  TauCeti.StableGeneralLinearGroup.lift_of (glInfMap K) _ n M

/-- Injectivity of $\Phi : \GL_\infty(K) \hookrightarrow L_K(1, 2)^\times$ (`prop:GL-infinity`). -/
theorem glInfinityEmbedding_injective (K : Type*) [Field K] :
    Function.Injective (glInfinityEmbedding K) := by
  intro x y hxy
  obtain ⟨n, M, N, rfl, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of₂ x y
  simp only [glInfinityEmbedding_of] at hxy
  congr 1
  ext r s
  have hentry : ∀ (U : GL (Fin n) K),
      ghostWord K 2 ((glInfLeafSet n).word r.castSucc) *
        ((glInfMap K n U : (leavittAlgebra K 2)ˣ) : leavittAlgebra K 2) *
        realWord K 2 ((glInfLeafSet n).word s.castSucc) =
      algebraMap K (leavittAlgebra K 2) (U r s) := fun U ↦ by
    simp only [glInfMap, MonoidHom.coe_mk, OneHom.coe_mk, coe_leafMatrixUnit,
      ← TauCeti.stabilizeGL_eq_reindexGL_fromBlocksGL, leafMatrix_eq_thetaAlgEquiv]
    have hsymm := thetaAlgEquiv_symm_apply K (glInfLeafSet n)
      (thetaAlgEquiv K (glInfLeafSet n)
        (((TauCeti.stabilizeGL K (Nat.le_succ n) U : Matrix (Fin (n + 1)) (Fin (n + 1)) K)).map
          (algebraMap K (leavittAlgebra K 2)))) r.castSucc s.castSucc
    rw [(thetaAlgEquiv K (glInfLeafSet n)).symm_apply_apply] at hsymm
    simp only [Matrix.map_apply, TauCeti.coe_stabilizeGL_apply, Fin.val_castSucc, r.isLt, s.isLt,
      and_self, ↓reduceDIte, Fin.eta] at hsymm
    exact hsymm.symm
  have hmap : algebraMap K (leavittAlgebra K 2) (M r s) =
      algebraMap K (leavittAlgebra K 2) (N r s) := by
    rw [← hentry M, ← hentry N, congrArg Units.val hxy]
  have hnontriv : Nontrivial (leavittAlgebra K 2) := ⟨⟨1, 0, fun h10 ↦ one_ne_zero
    (linearIndependent_iff'.mp (linearIndependent_realWord K (by decide : 2 ≤ 2))
      {[]} (fun _ ↦ (1 : K)) (by simp [h10]) [] (Finset.mem_singleton_self _))⟩⟩
  exact (algebraMap K (leavittAlgebra K 2)).injective hmap

/-- The image of $\Phi : \GL_\infty(K) \to L_K(1, 2)^\times$ is contained in $\mathrm{LM}_2(K)$
(`prop:GL-infinity`). -/
theorem range_glInfinityEmbedding_subset_leafMatrixSet (K : Type*) [Field K] :
    Set.range (glInfinityEmbedding K) ⊆ leafMatrixSet K 2 := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, M, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x
  rw [glInfinityEmbedding_of]
  exact leafMatrixUnit_mem_leafMatrixSet K _ _ _

/-! ### Non-vacuity witness -/

/-- Unconditional non-degenerate non-vacuity witness instantiating the strict subgroup chain
$V < \mathcal{M}_2(\mathbb{Q}) < L_{\mathbb{Q}}(1, 2)^\times$, the $\mathbb{F}_2$ equality
$\mathcal{M}_2(\mathbb{F}_2) = V < L_{\mathbb{F}_2}(1, 2)^\times$, and a nontrivial element in
the image of $\Phi : \GL_\infty(\mathbb{Q}) \hookrightarrow \mathrm{LM}_2(\mathbb{Q})$. -/
theorem witness_subgroups :
    thompsonV ℚ < monomialSubgroup ℚ ∧
      monomialSubgroup ℚ < ⊤ ∧
      monomialSubgroup (ZMod 2) = thompsonV (ZMod 2) ∧
      monomialSubgroup (ZMod 2) < ⊤ ∧
      (let g : TauCeti.StableGeneralLinearGroup ℚ :=
          TauCeti.StableGeneralLinearGroup.of ℚ 2
            (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℚ));
        glInfinityEmbedding ℚ g ≠ 1 ∧
          glInfinityEmbedding ℚ g ∈ leafMatrixSet ℚ 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsub_u : Subsingleton (ZMod 2)ˣ := by
    refine ⟨fun a b ↦ Units.ext ?_⟩
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact ((hcases a).resolve_left a.ne_zero).trans ((hcases b).resolve_left b.ne_zero).symm
  let U : GL (Fin 2) ℚ := TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℚ)
  let g : TauCeti.StableGeneralLinearGroup ℚ := TauCeti.StableGeneralLinearGroup.of ℚ 2 U
  have hg_ne1 : glInfinityEmbedding ℚ g ≠ 1 := by
    intro heq
    have hge1 : g = 1 := glInfinityEmbedding_injective ℚ (heq.trans (map_one _).symm)
    have hU1 : U = 1 :=
      (TauCeti.StableGeneralLinearGroup.of_injective (A := ℚ) 2)
        (hge1.trans (map_one _).symm)
    have h01 := congrArg (fun M : GL (Fin 2) ℚ ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hU1
    simp [U, TauCeti.coe_transvectionUnit_eq_one_add_single] at h01
  let _ : Nontrivial ℚˣ := ⟨⟨1, Units.mk0 2 (by norm_num), fun h ↦ by
    have hv := congrArg Units.val h
    norm_num at hv⟩⟩
  exact ⟨thompsonV_lt_monomialSubgroup_of_nontrivial ℚ, monomialSubgroup_lt_top ℚ,
    monomialSubgroup_eq_thompsonV_of_subsingleton (ZMod 2), monomialSubgroup_lt_top (ZMod 2),
    hg_ne1, range_glInfinityEmbedding_subset_leafMatrixSet ℚ ⟨g, rfl⟩⟩

end Papers.arxiv_2607_10351

end
