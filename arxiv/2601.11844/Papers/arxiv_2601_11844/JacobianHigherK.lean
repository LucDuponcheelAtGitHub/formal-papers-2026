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

public import Papers.arxiv_2601_11844.JacobianCertSpec

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_11844.PrecodingScheme

/-!
# Verified Jacobian Algebraic Independence for $5 \le \mathsf{K} \le 15$

Certifies algebraic independence of the post-zero-forcing effective channel polynomials
`effectiveChannelPoly R K L` for all $5 \le \mathsf{K} \le 15$ and every interference set
$\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$, dispatching $\mathsf{K} = 5$ to the
analytical proof in `JacobianK5` and $\mathsf{K} \in \{6, \dots, 15\}$ to verified
$\mathbb{F}_{241}$ Schur-complement invertibility certificates lifted through
$\mathbb{Z} \hookrightarrow \mathrm{Frac}(R)$.

## Main declarations

- `algebraicIndependent_effectiveChannelPoly_over`: algebraic independence of
  `effectiveChannelPoly R K L` over any `[CommRing R] [IsDomain R] [CharZero R]` for
  $5 \le \mathsf{K} \le 15$ and $\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$.
- `algebraicIndependent_effectiveChannelPoly`: specialization to $\mathbb{C}$ for
  $5 \le \mathsf{K} \le 15$ and $\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$.

## Source correspondence

In `isit2026_ver7.tex` (`arXiv:2601.11844v1`):
- Section IV-B (`isit2026_ver7.tex:469`, algebraic independence for
  $6 \le \mathsf{K} \le 15$, combined with $\mathsf{K} = 5$ in Section IV-C):
  `algebraicIndependent_effectiveChannelPoly_over`, `algebraicIndependent_effectiveChannelPoly`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_11844

open MvPolynomial

/-! ### 1. Schur-Complement Row Extraction -/

private lemma inv_det_mul_jacobi_eq {c : CertData} (hm : CertMetaSpec c.K c)
    (b : PrecodingPairIdx c.K (canonicalInterfSet c.K))
    (p' : Fin c.K) (hp' : p' ∉ b.1.2)
    (hp'_mem : p' ∈ insert b.1.1 (canonicalInterfSet c.K))
    (T : List ℕ) (hT_eq : (sortedNodes b.1.2).map Fin.val = T)
    (hT_len : T.length = c.r) (hT_K : ∀ x ∈ T, x < c.K)
    (S : List ℕ)
    (hS_eq : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2)).map Fin.val = S)
    (hS_len : S.length = c.r - 1) (hS_K : ∀ x ∈ S, x < c.K)
    {B : List (List ℕ)}
    (hB : computeAndCheckB c.HTree (S ++ [p'.1]) T c.r = some B)
    (e : Fin c.N) :
    let M_eval := (effectiveChannelMinorMatrix (ZMod 241) b p').map
      (MvPolynomial.eval (certVarFn c))
    M_eval.det ≠ 0 ∧
      (MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')))⁻¹ *
      TauCeti.jacobiMatrixAt (effectiveChannelPoly (ZMod 241) c.K (canonicalInterfSet c.K))
        (certVarFn c) ⟨b, ⟨p', hp'_mem⟩⟩ (certSelectedCol c hm (Sum.inl e)) =
      ∑ c_idx ∈ Finset.range c.r, if hc : c_idx < c.r then
        (∑ a_idx ∈ Finset.range (c.r - 1), if ha : a_idx < c.r - 1 then
          if edgeIdxOf c.K c.r c.N (S[a_idx]'(by rw [hS_len]; exact ha))
              (T[c_idx]'(by rw [hT_len]; exact hc)) = some e.1 then
            (((B.getD c_idx []).getD a_idx 0 : ℕ) : ZMod 241)
          else 0 else 0) +
        (if edgeIdxOf c.K c.r c.N p'.1 (T[c_idx]'(by rw [hT_len]; exact hc)) = some e.1 then
          (((B.getD c_idx []).getD (c.r - 1) 0 : ℕ) : ZMod 241)
        else 0)
      else 0 := by
  have : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  have hr2 : 2 ≤ c.r := by have := hm.hK6; rw [hm.hcr]; omega
  have hspec := minor_det_and_adj_of_computeAndCheckB hm b p' hp' T hT_eq hT_len hT_K
    S hS_eq hS_len hS_K hB
  dsimp only
  refine ⟨hspec.2.1, ?_⟩
  obtain ⟨hsLen, htLen, hcard, hcard_r⟩ := sortedNodes_S_T_lens hS_eq hS_len hT_eq hT_len hr2
  rw [isValidB_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hspec
  have hBlen : B.length = c.r := hspec.1.1
  have hBrows : ∀ row ∈ B, row.length = c.r := fun row hr ↦ by
    have := hspec.1.2 row hr
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  have hdet_ne : (MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p'))) ≠ 0 := by
    simpa [RingHom.map_det, RingHom.mapMatrix_apply] using hspec.2.1
  obtain ⟨u, v, huv, hcol, hedge⟩ := certSelectedCol_inl_edgeIdxOf c hm e
  rw [TauCeti.jacobiMatrixAt_apply, effectiveChannelPoly_apply, hcol, MvPolynomial.pderiv_mul]
  have hs0 : MvPolynomial.pderiv
      (Sum.inr ⟨(u, v), huv⟩ : SchemeVar c.K (canonicalInterfSet c.K))
      (X (Sum.inl b) : MvPolynomial (SchemeVar c.K (canonicalInterfSet c.K)) (ZMod 241)) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by simp)
  rw [hs0, zero_mul, zero_add, map_mul, eval_X, certVarFn_inl c b, one_mul,
    pderiv_det_minor_eq_adj_sum b p' hp' hcard (certVarFn c) u v huv]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ c.r]
  let eFin : Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
      b.1.1 b.1.2)).length + 1) ≃ Fin c.r := (Fin.castOrderIso hcard_r).toEquiv
  rw [← Equiv.sum_comp eFin.symm]
  refine Finset.sum_congr rfl fun c_r _ ↦ ?_
  simp only [c_r.2, ↓reduceDIte]
  have hcB : c_r.1 < B.length := by rw [hBlen]; exact c_r.2
  have hcBrow : (B[c_r.1]'hcB).length = c.r := hBrows _ (List.getElem_mem hcB)
  have hT_c : (sortedNodes b.1.2)[c_r.1]'(by rw [htLen]; exact c_r.2) =
      T[c_r.1]'(by rw [hT_len]; exact c_r.2) := by
    have hv := congrArg (fun l ↦ l[c_r.1]?) hT_eq
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [htLen]; exact c_r.2),
      List.getElem?_eq_getElem (by rw [hT_len]; exact c_r.2)] at hv
    exact Option.some.inj (by simpa using hv)
  have hdet_eq : MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')) =
      ((effectiveChannelMinorMatrix (ZMod 241) b p').map
        (MvPolynomial.eval (certVarFn c))).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hM_eq_of :
      ((effectiveChannelMinorMatrix (ZMod 241) b p').map (MvPolynomial.eval (certVarFn c))) =
        Matrix.of (Fin.lastCases
          (fun c_i : Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
              b.1.1 b.1.2)).length + 1) ↦
            have hc_lt : c_i.1 < (sortedNodes b.1.2).length := hcard ▸ c_i.2
            have hc : (sortedNodes b.1.2)[c_i.1]'hc_lt ∈ b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
            have hne : p' ≠ (sortedNodes b.1.2)[c_i.1]'hc_lt := fun h ↦ hp' (h ▸ hc)
            certVarFn c (Sum.inr ⟨(p', (sortedNodes b.1.2)[c_i.1]'hc_lt), hne⟩))
          (fun (a_i : Fin (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
              b.1.1 b.1.2)).length)
              (c_i : Fin ((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
                b.1.1 b.1.2)).length + 1)) ↦
            have hc_lt : c_i.1 < (sortedNodes b.1.2).length := hcard ▸ c_i.2
            have ha : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
                b.1.1 b.1.2))[a_i.1] ∈ zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem a_i.2)
            have hc : (sortedNodes b.1.2)[c_i.1]'hc_lt ∈ b.1.2 :=
              mem_sortedNodes_iff.mp (List.getElem_mem hc_lt)
            have hne : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
                b.1.1 b.1.2))[a_i.1] ≠ (sortedNodes b.1.2)[c_i.1]'hc_lt :=
              fun h ↦ (mem_zfNodeSet_iff.mp ha).1 (h ▸ hc)
            certVarFn c (Sum.inr ⟨((sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
              b.1.1 b.1.2))[a_i.1], (sortedNodes b.1.2)[c_i.1]'hc_lt), hne⟩))) := by
    refine Matrix.ext fun a_i c_i ↦ ?_
    simp only [Matrix.map_apply, effectiveChannelMinorMatrix_def, hcard, hp',
      not_false_eq_true, and_self, ↓reduceDIte]
    cases a_i using Fin.lastCases with
    | last => simp
    | cast a => simp
  have hS_sum :
      (MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')))⁻¹ *
        ∑ a : Fin (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2)).length,
          (if (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2))[a.1] = u ∧
              (sortedNodes b.1.2)[(eFin.symm c_r).1]'(hcard ▸ (eFin.symm c_r).2) = v then
            ((effectiveChannelMinorMatrix (ZMod 241) b p').map
              (MvPolynomial.eval (certVarFn c))).adjugate (eFin.symm c_r) a.castSucc
          else 0) =
      ∑ a_idx ∈ Finset.range (c.r - 1), if ha : a_idx < c.r - 1 then
        if edgeIdxOf c.K c.r c.N (S[a_idx]'(by rw [hS_len]; exact ha))
            (T[c_r.1]'(by rw [hT_len]; exact c_r.2)) = some e.1 then
          (((B.getD c_r.1 []).getD a_idx 0 : ℕ) : ZMod 241)
        else 0 else 0 := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range _ (c.r - 1)]
    let eS : Fin (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
        b.1.1 b.1.2)).length ≃ Fin (c.r - 1) := (Fin.castOrderIso hsLen).toEquiv
    rw [← Equiv.sum_comp eS.symm]
    refine Finset.sum_congr rfl fun a_r _ ↦ ?_
    simp only [a_r.2, ↓reduceDIte]
    have hS_a : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
        b.1.1 b.1.2))[a_r.1]'(by rw [hsLen]; exact a_r.2) =
        S[a_r.1]'(by rw [hS_len]; exact a_r.2) := by
      have hv := congrArg (fun l ↦ l[a_r.1]?) hS_eq
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hsLen]; exact a_r.2),
        List.getElem?_eq_getElem (by rw [hS_len]; exact a_r.2)] at hv
      exact Option.some.inj (by simpa using hv)
    have hedge_iff : edgeIdxOf c.K c.r c.N (S[a_r.1]'(by rw [hS_len]; exact a_r.2))
        (T[c_r.1]'(by rw [hT_len]; exact c_r.2)) = some e.1 ↔
        (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2))[a_r.1]'(by
          rw [hsLen]; exact a_r.2) = u ∧
          (sortedNodes b.1.2)[c_r.1]'(by rw [htLen]; exact c_r.2) = v := by
      constructor
      · intro he_some
        have hpair := edgeIdxOf_inj hr2 he_some hedge
        exact ⟨Fin.ext (hS_a.trans hpair.1), Fin.ext (hT_c.trans hpair.2)⟩
      · rintro ⟨hu_eq, hv_eq⟩
        rw [← hS_a, ← hT_c, hu_eq, hv_eq]
        exact hedge
    have hadj_eq := hspec.2.2 hBlen hBrows hcard_r (eFin.symm c_r) (eS.symm a_r).castSucc
    have ha_lt_r : a_r.1 < (B[c_r.1]'hcB).length := by rw [hcBrow]; omega
    have hgetD_a : (B.getD c_r.1 []).getD a_r.1 0 = (B[c_r.1]'hcB)[a_r.1]'ha_lt_r := by
      simp [List.getD_eq_getElem?_getD, hcB, ha_lt_r]
    have hidx_a : (eS.symm a_r).1 = a_r.1 := rfl
    have hidx_c : (eFin.symm c_r).1 = c_r.1 := rfl
    by_cases hcond : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
        b.1.1 b.1.2))[a_r.1]'(by rw [hsLen]; exact a_r.2) = u ∧
        (sortedNodes b.1.2)[c_r.1]'(by rw [htLen]; exact c_r.2) = v
    · have hedge' := hedge_iff.mpr hcond
      simp only [hidx_a, hidx_c, hedge', ↓reduceIte, hgetD_a]
      split_ifs with h_if
      · have hinv_cancel : (MvPolynomial.eval (certVarFn c)
            (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')))⁻¹ *
            MvPolynomial.eval (certVarFn c)
              (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')) = 1 :=
          inv_mul_cancel₀ hdet_ne
        rw [hadj_eq, ← hdet_eq, ← mul_assoc, hinv_cancel, one_mul]
        rfl
      · exact False.elim (h_if hcond)
    · have hnot' : ¬ edgeIdxOf c.K c.r c.N (S[a_r.1]'(by rw [hS_len]; exact a_r.2))
          (T[c_r.1]'(by rw [hT_len]; exact c_r.2)) = some e.1 := fun hh ↦ hcond (hedge_iff.mp hh)
      simp only [hidx_a, hidx_c, hcond, hnot', ↓reduceIte, mul_zero]
  have hlast_term :
      (MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')))⁻¹ *
        (if p' = u ∧ (sortedNodes b.1.2)[(eFin.symm c_r).1]'(hcard ▸ (eFin.symm c_r).2) = v then
          ((effectiveChannelMinorMatrix (ZMod 241) b p').map
            (MvPolynomial.eval (certVarFn c))).adjugate (eFin.symm c_r)
            (Fin.last (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2)).length)
        else 0) =
      if edgeIdxOf c.K c.r c.N p'.1 (T[c_r.1]'(by rw [hT_len]; exact c_r.2)) = some e.1 then
        (((B.getD c_r.1 []).getD (c.r - 1) 0 : ℕ) : ZMod 241)
      else 0 := by
    have hedge_iff : edgeIdxOf c.K c.r c.N p'.1 (T[c_r.1]'(by rw [hT_len]; exact c_r.2)) =
        some e.1 ↔ p' = u ∧ (sortedNodes b.1.2)[c_r.1]'(by rw [htLen]; exact c_r.2) = v := by
      constructor
      · intro he_some
        have hpair := edgeIdxOf_inj hr2 he_some hedge
        exact ⟨Fin.ext hpair.1, Fin.ext (hT_c.trans hpair.2)⟩
      · rintro ⟨hu_eq, hv_eq⟩
        rw [← hT_c, hu_eq, hv_eq]
        exact hedge
    have hadj_eq := hspec.2.2 hBlen hBrows hcard_r (eFin.symm c_r)
      (Fin.last (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2)).length)
    have hlast_val : (Fin.last (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K)
        b.1.1 b.1.2)).length).1 = c.r - 1 := hsLen
    have hlast_lt_r : c.r - 1 < (B[c_r.1]'hcB).length := by rw [hcBrow]; omega
    have hgetD_last : (B.getD c_r.1 []).getD (c.r - 1) 0 =
        (B[c_r.1]'hcB)[c.r - 1]'hlast_lt_r := by
      simp [List.getD_eq_getElem?_getD, hcB, hlast_lt_r]
    have hidx_c : (eFin.symm c_r).1 = c_r.1 := rfl
    by_cases hcond : p' = u ∧ (sortedNodes b.1.2)[c_r.1]'(by rw [htLen]; exact c_r.2) = v
    · have hedge' := hedge_iff.mpr hcond
      simp only [hidx_c, hedge', ↓reduceIte, hgetD_last]
      split_ifs with h_if
      · have hinv_cancel : (MvPolynomial.eval (certVarFn c)
            (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')))⁻¹ *
            MvPolynomial.eval (certVarFn c)
              (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')) = 1 :=
          inv_mul_cancel₀ hdet_ne
        rw [hadj_eq, ← hdet_eq, ← mul_assoc, hinv_cancel, one_mul]
        simp only [hidx_c, hlast_val]
      · exact False.elim (h_if hcond)
    · have hnot' : ¬ edgeIdxOf c.K c.r c.N p'.1 (T[c_r.1]'(by rw [hT_len]; exact c_r.2)) =
          some e.1 := fun hh ↦ hcond (hedge_iff.mp hh)
      simp only [hidx_c, hcond, hnot', ↓reduceIte, mul_zero]
  rw [mul_add, ← hM_eq_of, hS_sum, hlast_term]

private lemma canon_piv_mem_insert {K : ℕ} (hK : 5 ≤ K)
    (b : PrecodingPairIdx K (canonicalInterfSet K)) :
    (⟨K - 1, by omega⟩ : Fin K) ∈ insert b.1.1 (canonicalInterfSet K) := by
  refine Finset.mem_insert_of_mem ?_
  rw [mem_canonicalInterfSet_iff, halfLoad_def]
  dsimp only
  omega

private lemma canon_p2_mem_insert {K : ℕ} (hK : 6 ≤ K) (heven : K % 2 = 0)
    (b : PrecodingPairIdx K (canonicalInterfSet K)) :
    (⟨K - 2, by omega⟩ : Fin K) ∈ insert b.1.1 (canonicalInterfSet K) := by
  refine Finset.mem_insert_of_mem ?_
  rw [mem_canonicalInterfSet_iff, halfLoad_def]
  dsimp only
  omega

private lemma schur_row_entry_eq_buildRowCoeff {c : CertData} (hm : CertMetaSpec c.K c)
    (b : PrecodingPairIdx c.K (canonicalInterfSet c.K))
    (p' : Fin c.K) (p'_nat : ℕ) (hp'_eq : p'.1 = p'_nat)
    (T : List ℕ) (hT_eq : (sortedNodes b.1.2).map Fin.val = T)
    (hT_len : T.length = c.r) (hT_K : ∀ x ∈ T, x < c.K)
    (S : List ℕ)
    (hS_eq : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2)).map Fin.val = S)
    (hS_len : S.length = c.r - 1) (hS_nd : S.Nodup) (hS_K : ∀ x ∈ S, x < c.K)
    (hp'S : p'_nat ∉ S) (hpivS : c.K - 1 ∉ S) (hp'_piv : p'_nat ≠ c.K - 1)
    (hp'_notT : p' ∉ b.1.2)
    (hp'_mem : p' ∈ insert b.1.1 (canonicalInterfSet c.K))
    (hpiv_notT : (⟨c.K - 1, by have := hm.hK6; omega⟩ : Fin c.K) ∉ b.1.2)
    {B_1 B_piv : List (List ℕ)}
    (hB1 : computeAndCheckB c.HTree (S ++ [p'_nat]) T c.r = some B_1)
    (hBp : computeAndCheckB c.HTree (S ++ [c.K - 1]) T c.r = some B_piv)
    (e : Fin c.N) :
    let J := TauCeti.jacobiMatrixAt (effectiveChannelPoly (ZMod 241) c.K (canonicalInterfSet c.K))
      (certVarFn c)
    let p_piv : Fin c.K := ⟨c.K - 1, by have := hm.hK6; omega⟩
    let d_1 := MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p'))
    let d_piv := MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv))
    d_piv ≠ 0 ∧ d_1 ≠ 0 ∧
      ((buildRowCoeff c.K c.r c.N S (c.K - 1) p'_nat T B_1 B_piv e.1 : ℕ) : ZMod 241) =
        d_1⁻¹ * J ⟨b, ⟨p', hp'_mem⟩⟩ (certSelectedCol c hm (Sum.inl e)) -
          d_piv⁻¹ * J ⟨b, ⟨p_piv, canon_piv_mem_insert (by have := hm.hK6; omega) b⟩⟩
            (certSelectedCol c hm (Sum.inl e)) := by
  have hr2 : 2 ≤ c.r := by have := hm.hK6; rw [hm.hcr]; omega
  have hp_piv_mem := canon_piv_mem_insert (by have := hm.hK6; omega) b
  set p_piv : Fin c.K := ⟨c.K - 1, by have := hm.hK6; omega⟩
  have h1_calc := inv_det_mul_jacobi_eq hm b p' hp'_notT hp'_mem T hT_eq hT_len hT_K
    S hS_eq hS_len hS_K (hp'_eq ▸ hB1) e
  have hp_calc := inv_det_mul_jacobi_eq hm b p_piv hpiv_notT hp_piv_mem T hT_eq hT_len hT_K
    S hS_eq hS_len hS_K hBp e
  have hd1_ne : MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p')) ≠ 0 := by
    simpa [RingHom.map_det, RingHom.mapMatrix_apply] using h1_calc.1
  have hdp_ne : MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv)) ≠ 0 := by
    simpa [RingHom.map_det, RingHom.mapMatrix_apply] using hp_calc.1
  refine ⟨hdp_ne, hd1_ne, ?_⟩
  have hspec_1 := minor_det_and_adj_of_computeAndCheckB hm b p' hp'_notT T hT_eq hT_len hT_K
    S hS_eq hS_len hS_K (hp'_eq ▸ hB1)
  have hspec_p := minor_det_and_adj_of_computeAndCheckB hm b p_piv hpiv_notT T hT_eq hT_len hT_K
    S hS_eq hS_len hS_K hBp
  rw [isValidB_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hspec_1 hspec_p
  have hB1_len : B_1.length = c.r := hspec_1.1.1
  have hBp_len : B_piv.length = c.r := hspec_p.1.1
  have hB1_rows : ∀ row ∈ B_1, row.length = c.r ∧ ∀ x ∈ row, x < 241 := fun row hr ↦ by
    have := hspec_1.1.2 row hr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    exact ⟨this.1, fun x hx ↦ by simpa using this.2 x hx⟩
  have hBp_rows : ∀ row ∈ B_piv, row.length = c.r ∧ ∀ x ∈ row, x < 241 := fun row hr ↦ by
    have := hspec_p.1.2 row hr
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    exact ⟨this.1, fun x hx ↦ by simpa using this.2 x hx⟩
  have hzip_sum : ((buildRowCoeff c.K c.r c.N S (c.K - 1) p'_nat T B_1 B_piv e.1 : ℕ) :
      ZMod 241) =
      ∑ c_idx ∈ Finset.range c.r, if hc : c_idx < c.r then
        (∑ a_idx ∈ Finset.range (c.r - 1), if ha : a_idx < c.r - 1 then
          if edgeIdxOf c.K c.r c.N (S[a_idx]'(by rw [hS_len]; exact ha))
              (T[c_idx]'(by rw [hT_len]; exact hc)) = some e.1 then
            (((B_1.getD c_idx []).getD a_idx 0 : ℕ) : ZMod 241) -
              (((B_piv.getD c_idx []).getD a_idx 0 : ℕ) : ZMod 241)
          else 0 else 0) +
        (if edgeIdxOf c.K c.r c.N p'_nat (T[c_idx]'(by rw [hT_len]; exact hc)) = some e.1 then
          (((B_1.getD c_idx []).getD (c.r - 1) 0 : ℕ) : ZMod 241) else 0) -
        (if edgeIdxOf c.K c.r c.N (c.K - 1) (T[c_idx]'(by rw [hT_len]; exact hc)) = some e.1 then
          (((B_piv.getD c_idx []).getD (c.r - 1) 0 : ℕ) : ZMod 241) else 0)
      else 0 := by
    rw [buildRowCoeff_eq_sum_T c.K c.r c.N S (c.K - 1) p'_nat T B_1 B_piv
      (by omega) (by omega) e.1, Nat.cast_sum]
    refine Finset.sum_congr (by rw [hT_len]) fun c_idx hc' ↦ ?_
    rw [Finset.mem_range] at hc'
    have hc_r : c_idx < c.r := hc'
    have hc_T : c_idx < T.length := by rw [hT_len]; exact hc_r
    have hc_B1 : c_idx < B_1.length := by rw [hB1_len]; exact hc_r
    have hc_Bp : c_idx < B_piv.length := by rw [hBp_len]; exact hc_r
    simp only [hc_r, ↓reduceDIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hc_T, List.getElem?_eq_getElem hc_B1,
      List.getElem?_eq_getElem hc_Bp, Option.getD_some]
    have h1_row := hB1_rows (B_1[c_idx]'hc_B1) (List.getElem_mem hc_B1)
    have hp_row := hBp_rows (B_piv[c_idx]'hc_Bp) (List.getElem_mem hc_Bp)
    have hzz := zipCoeff_zmod241 c.K c.r c.N (T[c_idx]'hc_T) p'_nat (c.K - 1) hr2 hp'_piv S
      (B_1[c_idx]'hc_B1) (B_piv[c_idx]'hc_Bp)
      (by omega) (by omega) hS_nd hp'S hpivS h1_row.2 hp_row.2 e.1
    rw [hzz]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · refine Finset.sum_congr (by rw [hS_len]) fun a_idx ha' ↦ ?_
      rw [Finset.mem_range] at ha'
      have ha_r : a_idx < c.r - 1 := ha'
      have ha_S : a_idx < S.length := by rw [hS_len]; exact ha_r
      have ha_B1 : a_idx < (B_1[c_idx]'hc_B1).length := by rw [h1_row.1]; omega
      have ha_Bp : a_idx < (B_piv[c_idx]'hc_Bp).length := by rw [hp_row.1]; omega
      simp [ha_r, ha_S, ha_B1, ha_Bp]
    · have hlast_B1 : c.r - 1 < (B_1[c_idx]'hc_B1).length := by rw [h1_row.1]; omega
      simp [hS_len, hlast_B1]
    · have hlast_Bp : c.r - 1 < (B_piv[c_idx]'hc_Bp).length := by rw [hp_row.1]; omega
      simp [hS_len, hlast_Bp]
  rw [hzip_sum, h1_calc.2, hp_calc.2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c_idx hc' ↦ ?_
  rw [Finset.mem_range] at hc'
  have hc_r : c_idx < c.r := hc'
  simp only [hc_r, ↓reduceDIte, hp'_eq]
  have hp_val : p_piv.1 = c.K - 1 := rfl
  rw [hp_val]
  have hsub_in :
      (∑ a_idx ∈ Finset.range (c.r - 1), if ha : a_idx < c.r - 1 then
          if edgeIdxOf c.K c.r c.N (S[a_idx]'(by rw [hS_len]; exact ha))
              (T[c_idx]'(by rw [hT_len]; exact hc_r)) = some e.1 then
            (((B_1.getD c_idx []).getD a_idx 0 : ℕ) : ZMod 241) -
              (((B_piv.getD c_idx []).getD a_idx 0 : ℕ) : ZMod 241)
          else 0 else 0) =
      (∑ a_idx ∈ Finset.range (c.r - 1), if ha : a_idx < c.r - 1 then
          if edgeIdxOf c.K c.r c.N (S[a_idx]'(by rw [hS_len]; exact ha))
              (T[c_idx]'(by rw [hT_len]; exact hc_r)) = some e.1 then
            (((B_1.getD c_idx []).getD a_idx 0 : ℕ) : ZMod 241)
          else 0 else 0) -
      (∑ a_idx ∈ Finset.range (c.r - 1), if ha : a_idx < c.r - 1 then
          if edgeIdxOf c.K c.r c.N (S[a_idx]'(by rw [hS_len]; exact ha))
              (T[c_idx]'(by rw [hT_len]; exact hc_r)) = some e.1 then
            (((B_piv.getD c_idx []).getD a_idx 0 : ℕ) : ZMod 241)
          else 0 else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a_idx ha' ↦ ?_
    rw [Finset.mem_range] at ha'
    by_cases he : edgeIdxOf c.K c.r c.N (S[a_idx]'(by rw [hS_len]; exact ha'))
        (T[c_idx]'(by rw [hT_len]; exact hc_r)) = some e.1 <;> simp [ha', he]
  rw [hsub_in]
  ring

private lemma verifyCertRows_spec (c : CertData) (hm : CertMetaSpec c.K c)
    (hN_le : c.N ≤ 256)
    (pt : BTree (ℕ × List ℕ)) (i0 : ℕ)
    (hpt_wf : pt.wf = true)
    (hpt_all : pt.all (isCanonPair c.K) = true)
    (hchk : verifyCertRows c (buildColTree c) pt i0 = true) :
    let colTree := buildColTree c
    let M_inv : Matrix (Fin c.N) (Fin c.N) (ZMod 241) :=
      Matrix.of fun e j ↦ (limb24 (colTree.get 0 j.1) (c.N - 1 - e.1) : ZMod 241)
    ∀ (idx : ℕ) (hidx : idx < pt.size),
      let p := pt.toList[idx]'(by rw [bTree_toList_length]; exact hidx)
      ∃ (hk : p.1 < c.K)
        (hb : (⟨p.1, hk⟩, finsetOfList c.K p.2) ∈ precodingPairs c.K (canonicalInterfSet c.K)),
      let b : PrecodingPairIdx c.K (canonicalInterfSet c.K) :=
        ⟨(⟨p.1, hk⟩, finsetOfList c.K p.2), hb⟩
      let p_piv : Fin c.K := ⟨c.K - 1, by have := hm.hK6; omega⟩
      let d_piv := MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv))
      let J := TauCeti.jacobiMatrixAt (effectiveChannelPoly (ZMod 241) c.K (canonicalInterfSet c.K))
        (certVarFn c)
      d_piv ≠ 0 ∧
      (let p_k := b.1.1
       let d_k := MvPolynomial.eval (certVarFn c)
         (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_k))
       d_k ≠ 0 ∧
       ∀ j : Fin c.N,
         ∑ e : Fin c.N,
           (d_k⁻¹ * J ⟨b, ⟨p_k, Finset.mem_insert_self _ _⟩⟩ (certSelectedCol c hm (Sum.inl e)) -
            d_piv⁻¹ * J ⟨b, ⟨p_piv, canon_piv_mem_insert (by have := hm.hK6; omega) b⟩⟩
              (certSelectedCol c hm (Sum.inl e))) * M_inv e j =
           if (if c.K % 2 = 0 then 2 * (i0 + idx) else i0 + idx) = j.1 then 1 else 0) ∧
      (∀ heven : c.K % 2 = 0,
       let p2 : Fin c.K := ⟨c.K - 2, by have := hm.hK6; omega⟩
       let d2 := MvPolynomial.eval (certVarFn c)
         (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p2))
       d2 ≠ 0 ∧
       ∀ j : Fin c.N,
         ∑ e : Fin c.N,
           (d2⁻¹ * J ⟨b, ⟨p2, canon_p2_mem_insert (by have := hm.hK6; omega) heven b⟩⟩
              (certSelectedCol c hm (Sum.inl e)) -
            d_piv⁻¹ * J ⟨b, ⟨p_piv, canon_piv_mem_insert (by have := hm.hK6; omega) b⟩⟩
              (certSelectedCol c hm (Sum.inl e))) * M_inv e j =
           if 2 * (i0 + idx) + 1 = j.1 then 1 else 0) := by
  have hcolSpec := buildColTree_spec c hm
  have hK6 := hm.hK6
  have hr_eq := hm.hcr
  have hr2 : 2 ≤ c.r := by omega
  have hmK : 2 * c.r ≤ c.K := by
    rw [hm.hcr, ← halfLoad_def]; exact two_mul_halfLoad_le c.K
  induction pt generalizing i0 with
  | leaf pair =>
    rcases pair with ⟨k, T⟩
    intro colTree M_inv idx hidx
    have hsz : (BTree.leaf (k, T)).size = 1 := by rw [BTree.size_def]
    have hidx0 : idx = 0 := by omega
    subst hidx0
    have hlist : (BTree.leaf (k, T)).toList = [(k, T)] := by rw [BTree.toList_def]
    simp only [hlist, List.getElem_cons_zero, add_zero]
    rw [BTree.all_def] at hpt_all
    have hcanon : isCanonPair c.K (k, T) = true := hpt_all
    obtain ⟨hk, hb⟩ := mem_precodingPairs_of_isCanonPair hK6 (k, T) (hm.hcK.symm ▸ hcanon)
    refine ⟨hk, hb, ?_⟩
    set b : PrecodingPairIdx c.K (canonicalInterfSet c.K) :=
      ⟨(⟨k, hk⟩, finsetOfList c.K T), hb⟩
    set p_piv : Fin c.K := ⟨c.K - 1, by omega⟩
    have hcp := hcanon
    rw [isCanonPair_def] at hcp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq, ← hm.hcr] at hcp
    rcases hcp with ⟨⟨⟨⟨⟨hTlen, hTsort⟩, hTall⟩, hk_lt⟩, hk_notT⟩, _hcase⟩
    have hk_lt_r : k < 2 * c.r := by omega
    have hT_nd : T.Nodup := (listSorted_lt_pairwise hTsort).imp ne_of_lt
    have hTall_K : T.all (· < c.K) = true := by
      rw [List.all_eq_true]
      intro x hx
      have := (List.all_eq_true.mp hTall) x hx
      simp only [decide_eq_true_eq] at this ⊢
      exact this.trans_le hmK
    have hT_K : ∀ x ∈ T, x < c.K := fun x hx ↦ by
      have := (List.all_eq_true.mp hTall_K) x hx
      simpa using this
    have hT_eq : (sortedNodes b.1.2).map Fin.val = T :=
      sortedNodes_finsetOfList_val hTsort hTall_K
    let S := (List.range (2 * c.r)).filter fun i ↦ i != k && !(T.contains i)
    have hS_eq : (sortedNodes (zfNodeSet c.K (canonicalInterfSet c.K) b.1.1 b.1.2)).map
        Fin.val = S := by
      simpa [S, b, halfLoad_def, hm.hcr] using sortedNodes_zfNodeSet_canon_val k hk T
    have hS_len : S.length = c.r - 1 := by
      have hcard_S := card_zfNodeSet (by omega) (canonicalInterfSet_mem_rSubsets c.K) hb
      have hv := congrArg List.length hS_eq
      rw [List.length_map, length_sortedNodes, hcard_S, halfLoad_def, ← hm.hcr] at hv
      exact hv.symm
    have hS_nd : S.Nodup := List.nodup_range.filter _
    have hS_K : ∀ x ∈ S, x < c.K := by
      intro x hx
      rw [List.mem_filter, List.mem_range] at hx
      exact hx.1.trans_le hmK
    have hkS : k ∉ S := by simp [S]
    have hpivS : c.K - 1 ∉ S := by
      intro hx
      rw [List.mem_filter, List.mem_range] at hx
      omega
    have hk_piv : k ≠ c.K - 1 := by omega
    have hvalid_b := mem_precodingPairs_valid (by omega)
      (canonicalInterfSet_mem_rSubsets c.K) hb
    have hpiv_notT : p_piv ∉ b.1.2 := Finset.disjoint_right.mp hvalid_b.2.1
      (Finset.mem_of_mem_insert_of_ne (canon_piv_mem_insert (by omega) b) (by
        intro h; have h1 := congrArg Fin.val h; change c.K - 1 = k at h1; omega))
    rw [verifyCertRows_def] at hchk
    dsimp only at hchk
    cases hBp : computeAndCheckB c.HTree (S ++ [c.K - 1]) T c.r with
    | none =>
      have : computeAndCheckB c.HTree ((List.range (2 * c.r)).filter
          (fun i ↦ i != k && !(T.contains i)) ++ [c.K - 1]) T c.r = none := hBp
      rw [this] at hchk
      cases hchk
    | some B_piv =>
      have hBp' : computeAndCheckB c.HTree ((List.range (2 * c.r)).filter
          (fun i ↦ i != k && !(T.contains i)) ++ [c.K - 1]) T c.r = some B_piv := hBp
      rw [hBp'] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hokK, hok2⟩
      cases hBk : computeAndCheckB c.HTree (S ++ [k]) T c.r with
      | none =>
        have : computeAndCheckB c.HTree ((List.range (2 * c.r)).filter
            (fun i ↦ i != k && !(T.contains i)) ++ [k]) T c.r = none := hBk
        rw [this] at hokK
        cases hokK
      | some B_k =>
        have hBk' : computeAndCheckB c.HTree ((List.range (2 * c.r)).filter
            (fun i ↦ i != k && !(T.contains i)) ++ [k]) T c.r = some B_k := hBk
        rw [hBk'] at hokK
        dsimp only at hokK
        have hokK' : checkOneCol (buildRowCols c.K c.r c.N S (c.K - 1) k T B_k B_piv)
            (24 * (c.N - 1)) (if c.K % 2 = 0 then 2 * i0 else i0) colTree 0 = true := by
          by_cases hev : c.K % 2 = 0
          · have hev_b : (c.K % 2 == 0) = true := beq_iff_eq.mpr hev
            change checkOneCol (buildRowCols c.K c.r c.N S (c.K - 1) k T B_k B_piv)
              (24 * (c.N - 1)) (if (c.K % 2 == 0) = true then 2 * i0 else i0) colTree 0 = true
              at hokK
            rw [hev_b] at hokK
            simp only [↓reduceIte] at hokK
            simp only [hev, ↓reduceIte]
            exact hokK
          · have hev_b : (c.K % 2 == 0) = false := beq_false_of_ne hev
            change checkOneCol (buildRowCols c.K c.r c.N S (c.K - 1) k T B_k B_piv)
              (24 * (c.N - 1)) (if (c.K % 2 == 0) = true then 2 * i0 else i0) colTree 0 = true
              at hokK
            rw [hev_b] at hokK
            simp only [Bool.false_eq_true, ↓reduceIte] at hokK
            simp only [hev, ↓reduceIte]
            exact hokK
        have hk_row := buildRowCoeff_lt_and_supp c.K c.r c.N S (c.K - 1) k hr2 hk_piv hS_len
          hS_nd hkS hpivS T B_k B_piv
        have hspec_k := minor_det_and_adj_of_computeAndCheckB hm b b.1.1 hvalid_b.2.2.2 T hT_eq
          hTlen hT_K S hS_eq hS_len hS_K hBk
        have hspec_p := minor_det_and_adj_of_computeAndCheckB hm b p_piv hpiv_notT T hT_eq
          hTlen hT_K S hS_eq hS_len hS_K hBp
        rw [isValidB_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hspec_k hspec_p
        have hBk_rows : ∀ row ∈ B_k, row.length = c.r ∧ ∀ x ∈ row, x < 241 := fun row hr ↦ by
          have := hspec_k.1.2 row hr
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
          exact ⟨this.1, fun x hx ↦ by simpa using this.2 x hx⟩
        have hBp_rows : ∀ row ∈ B_piv, row.length = c.r ∧ ∀ x ∈ row, x < 241 := fun row hr ↦ by
          have := hspec_p.1.2 row hr
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
          exact ⟨this.1, fun x hx ↦ by simpa using this.2 x hx⟩
        have hrow_k_lt : ∀ e, buildRowCoeff c.K c.r c.N S (c.K - 1) k T B_k B_piv e < 241 :=
          fun e ↦ (hk_row (by omega) (by omega) hT_nd hBk_rows hBp_rows e).1
        have hrow_k_sum : buildRowCols c.K c.r c.N S (c.K - 1) k T B_k B_piv =
            ∑ e ∈ Finset.range c.N,
              buildRowCoeff c.K c.r c.N S (c.K - 1) k T B_k B_piv e * 2 ^ (24 * e) :=
          buildRowCols_eq_sum c.K c.r c.N S (c.K - 1) k T B_k B_piv
        have hcol_ext := checkOneCol_extract _ (24 * (c.N - 1))
          (if c.K % 2 = 0 then 2 * i0 else i0) c.N
          (buildRowCoeff c.K c.r c.N S (c.K - 1) k T B_k B_piv) colTree 0 hokK' rfl hm.hcN_pos
          hN_le hrow_k_sum (fun e _ ↦ hrow_k_lt e) hcolSpec.1
          (fun j hj ↦ hcolSpec.2.2 j (hcolSpec.2.1 ▸ hj))
        have hschur_k := fun e : Fin c.N ↦ schur_row_entry_eq_buildRowCoeff hm b b.1.1 k rfl T
          hT_eq hTlen hT_K S hS_eq hS_len hS_nd hS_K hkS hpivS hk_piv hvalid_b.2.2.2
          (Finset.mem_insert_self _ _) hpiv_notT hBk hBp e
        refine ⟨(hschur_k ⟨0, hm.hcN_pos⟩).1,
          ⟨(hschur_k ⟨0, hm.hcN_pos⟩).2.1, fun j ↦ ?_⟩, ?_⟩
        · have hj_sz : j.1 < colTree.size := by rw [hcolSpec.2.1]; exact j.2
          have hce := hcol_ext j.1 hj_sz
          rw [zero_add, ← Fin.sum_univ_eq_sum_range _ c.N] at hce
          refine Eq.trans ?_ hce
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [(hschur_k e).2.2]
          rfl
        · intro heven
          have heven_b : (c.K % 2 == 0) = true := beq_iff_eq.mpr heven
          simp only [heven_b, ↓reduceIte] at hok2
          let p2 : Fin c.K := ⟨c.K - 2, by omega⟩
          have hp2_mem := canon_p2_mem_insert hK6 heven b
          have hp2_notT : p2 ∉ b.1.2 := Finset.disjoint_right.mp hvalid_b.2.1
            (Finset.mem_of_mem_insert_of_ne hp2_mem (by
              intro h; have h1 := congrArg Fin.val h; change c.K - 2 = k at h1; omega))
          have hp2_not_S : c.K - 2 ∉ S := by
            intro hx
            rw [List.mem_filter, List.mem_range] at hx
            omega
          have hp2_ne_piv : c.K - 2 ≠ c.K - 1 := by omega
          cases hB2 : computeAndCheckB c.HTree (S ++ [c.K - 2]) T c.r with
          | none =>
            have : computeAndCheckB c.HTree ((List.range (2 * c.r)).filter
                (fun i ↦ i != k && !(T.contains i)) ++ [c.K - 2]) T c.r = none := hB2
            rw [this] at hok2
            cases hok2
          | some B_2 =>
            have hB2' : computeAndCheckB c.HTree ((List.range (2 * c.r)).filter
                (fun i ↦ i != k && !(T.contains i)) ++ [c.K - 2]) T c.r = some B_2 := hB2
            rw [hB2'] at hok2
            have h2_row := buildRowCoeff_lt_and_supp c.K c.r c.N S (c.K - 1) (c.K - 2) hr2
              hp2_ne_piv hS_len hS_nd hp2_not_S hpivS T B_2 B_piv
            have hspec_2 := minor_det_and_adj_of_computeAndCheckB hm b p2 hp2_notT T hT_eq
              hTlen hT_K S hS_eq hS_len hS_K hB2
            rw [isValidB_def, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hspec_2
            have hB2_rows : ∀ row ∈ B_2, row.length = c.r ∧ ∀ x ∈ row, x < 241 := fun row hr ↦ by
              have := hspec_2.1.2 row hr
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
              exact ⟨this.1, fun x hx ↦ by simpa using this.2 x hx⟩
            have hrow_2_lt : ∀ e, buildRowCoeff c.K c.r c.N S (c.K - 1) (c.K - 2) T B_2 B_piv e <
                241 :=
              fun e ↦ (h2_row (by omega) (by omega) hT_nd hB2_rows hBp_rows e).1
            have hrow_2_sum : buildRowCols c.K c.r c.N S (c.K - 1) (c.K - 2) T B_2 B_piv =
                ∑ e ∈ Finset.range c.N,
                  buildRowCoeff c.K c.r c.N S (c.K - 1) (c.K - 2) T B_2 B_piv e * 2 ^ (24 * e) :=
              buildRowCols_eq_sum c.K c.r c.N S (c.K - 1) (c.K - 2) T B_2 B_piv
            have hcol_ext2 := checkOneCol_extract _ (24 * (c.N - 1)) (2 * i0 + 1) c.N
              (buildRowCoeff c.K c.r c.N S (c.K - 1) (c.K - 2) T B_2 B_piv) colTree 0 hok2 rfl
              hm.hcN_pos hN_le hrow_2_sum (fun e _ ↦ hrow_2_lt e) hcolSpec.1
              (fun j hj ↦ hcolSpec.2.2 j (hcolSpec.2.1 ▸ hj))
            have hschur_2 := fun e : Fin c.N ↦ schur_row_entry_eq_buildRowCoeff hm b p2 (c.K - 2)
              rfl T hT_eq hTlen hT_K S hS_eq hS_len hS_nd hS_K hp2_not_S hpivS hp2_ne_piv
              hp2_notT hp2_mem hpiv_notT hB2 hBp e
            refine ⟨(hschur_2 ⟨0, hm.hcN_pos⟩).2.1, fun j ↦ ?_⟩
            have hj_sz : j.1 < colTree.size := by rw [hcolSpec.2.1]; exact j.2
            have hce := hcol_ext2 j.1 hj_sz
            rw [zero_add, ← Fin.sum_univ_eq_sum_range _ c.N] at hce
            refine Eq.trans ?_ hce
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [(hschur_2 e).2.2]
            rfl
  | node ls l r ihl ihr =>
    rw [BTree.wf_def, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hpt_wf
    rcases hpt_wf with ⟨⟨rfl, hwfl⟩, hwfr⟩
    rw [BTree.all_def, Bool.and_eq_true] at hpt_all
    rw [verifyCertRows_def, Bool.and_eq_true] at hchk
    have hl := ihl i0 hwfl hpt_all.1 hchk.1
    have hr' := ihr (i0 + l.size) hwfr hpt_all.2 hchk.2
    intro colTree M_inv idx hidx
    have hsz_node : (BTree.node l.size l r).size = l.size + r.size := by rw [BTree.size_def]
    have hlist_node : (BTree.node l.size l r).toList = l.toList ++ r.toList := by
      rw [BTree.toList_def]
    have hidx_list : idx < (BTree.node l.size l r).toList.length := by
      rw [bTree_toList_length]; exact hidx
    have hcongr_pair : ∀ (p₁ p₂ : ℕ × List ℕ) (i₁ i₂ : ℕ), p₁ = p₂ → i₁ = i₂ →
        (∃ (hk : p₁.1 < c.K)
          (hb : (⟨p₁.1, hk⟩, finsetOfList c.K p₁.2) ∈ precodingPairs c.K (canonicalInterfSet c.K)),
          let b : PrecodingPairIdx c.K (canonicalInterfSet c.K) :=
            ⟨(⟨p₁.1, hk⟩, finsetOfList c.K p₁.2), hb⟩
          let p_piv : Fin c.K := ⟨c.K - 1, by omega⟩
          let d_piv := MvPolynomial.eval (certVarFn c)
            (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv))
          let J := TauCeti.jacobiMatrixAt (effectiveChannelPoly (ZMod 241) c.K
            (canonicalInterfSet c.K)) (certVarFn c)
          d_piv ≠ 0 ∧
          (let p_k := b.1.1
           let d_k := MvPolynomial.eval (certVarFn c)
             (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_k))
           d_k ≠ 0 ∧ ∀ j : Fin c.N, ∑ e : Fin c.N,
             (d_k⁻¹ * J ⟨b, ⟨p_k, Finset.mem_insert_self _ _⟩⟩
                 (certSelectedCol c hm (Sum.inl e)) -
               d_piv⁻¹ * J ⟨b, ⟨p_piv, canon_piv_mem_insert (by omega) b⟩⟩
                 (certSelectedCol c hm (Sum.inl e))) * M_inv e j =
             if (if c.K % 2 = 0 then 2 * i₁ else i₁) = j.1 then 1 else 0) ∧
          (∀ heven : c.K % 2 = 0,
           let p2 : Fin c.K := ⟨c.K - 2, by omega⟩
           let d2 := MvPolynomial.eval (certVarFn c)
             (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p2))
           d2 ≠ 0 ∧ ∀ j : Fin c.N, ∑ e : Fin c.N,
             (d2⁻¹ * J ⟨b, ⟨p2, canon_p2_mem_insert hK6 heven b⟩⟩
                 (certSelectedCol c hm (Sum.inl e)) -
               d_piv⁻¹ * J ⟨b, ⟨p_piv, canon_piv_mem_insert (by omega) b⟩⟩
                 (certSelectedCol c hm (Sum.inl e))) * M_inv e j =
             if 2 * i₁ + 1 = j.1 then 1 else 0)) →
        (∃ (hk : p₂.1 < c.K)
          (hb : (⟨p₂.1, hk⟩, finsetOfList c.K p₂.2) ∈ precodingPairs c.K (canonicalInterfSet c.K)),
          let b : PrecodingPairIdx c.K (canonicalInterfSet c.K) :=
            ⟨(⟨p₂.1, hk⟩, finsetOfList c.K p₂.2), hb⟩
          let p_piv : Fin c.K := ⟨c.K - 1, by omega⟩
          let d_piv := MvPolynomial.eval (certVarFn c)
            (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv))
          let J := TauCeti.jacobiMatrixAt (effectiveChannelPoly (ZMod 241) c.K
            (canonicalInterfSet c.K)) (certVarFn c)
          d_piv ≠ 0 ∧
          (let p_k := b.1.1
           let d_k := MvPolynomial.eval (certVarFn c)
             (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_k))
           d_k ≠ 0 ∧ ∀ j : Fin c.N, ∑ e : Fin c.N,
             (d_k⁻¹ * J ⟨b, ⟨p_k, Finset.mem_insert_self _ _⟩⟩
                 (certSelectedCol c hm (Sum.inl e)) -
               d_piv⁻¹ * J ⟨b, ⟨p_piv, canon_piv_mem_insert (by omega) b⟩⟩
                 (certSelectedCol c hm (Sum.inl e))) * M_inv e j =
             if (if c.K % 2 = 0 then 2 * i₂ else i₂) = j.1 then 1 else 0) ∧
          (∀ heven : c.K % 2 = 0,
           let p2 : Fin c.K := ⟨c.K - 2, by omega⟩
           let d2 := MvPolynomial.eval (certVarFn c)
             (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p2))
           d2 ≠ 0 ∧ ∀ j : Fin c.N, ∑ e : Fin c.N,
             (d2⁻¹ * J ⟨b, ⟨p2, canon_p2_mem_insert hK6 heven b⟩⟩
                 (certSelectedCol c hm (Sum.inl e)) -
               d_piv⁻¹ * J ⟨b, ⟨p_piv, canon_piv_mem_insert (by omega) b⟩⟩
                 (certSelectedCol c hm (Sum.inl e))) * M_inv e j =
             if 2 * i₂ + 1 = j.1 then 1 else 0)) := by
      rintro p₁ p₂ i₁ i₂ rfl rfl h; exact h
    by_cases hlt : idx < l.size
    · have hl_len : idx < l.toList.length := by rw [bTree_toList_length]; exact hlt
      have helem : l.toList[idx]'hl_len = (BTree.node l.size l r).toList[idx]'hidx_list := by
        simp only [hlist_node, List.getElem_append_left hl_len]
      exact hcongr_pair _ _ _ _ helem rfl (hl idx hlt)
    · have hl_len : l.toList.length ≤ idx := by rw [bTree_toList_length]; omega
      have hidx_r : idx - l.size < r.size := by rw [hsz_node] at hidx; omega
      have helem : r.toList[idx - l.size]'(by rw [bTree_toList_length]; omega) =
          (BTree.node l.size l r).toList[idx]'hidx_list := by
        simp only [hlist_node, List.getElem_append_right hl_len, bTree_toList_length]
      exact hcongr_pair _ _ _ _ helem (by omega) (hr' (idx - l.size) hidx_r)

private lemma cert_jacobi_submatrix_det_ne_zero (K : ℕ) (c : CertData)
    (hmeta : checkCertMeta K c = true) (hN_le : c.N ≤ 256)
    (hcert : verifyCertSlice c c.PTree 0 = true) :
    ∃ (rows : (Fin c.N ⊕ PrecodingPairIdx c.K (canonicalInterfSet c.K)) ≃
        EffCoeffIdx c.K (canonicalInterfSet c.K))
      (cols : (Fin c.N ⊕ PrecodingPairIdx c.K (canonicalInterfSet c.K)) →
        SchemeVar c.K (canonicalInterfSet c.K)),
      ((TauCeti.jacobiMatrixAt (effectiveChannelPoly (ZMod 241) c.K (canonicalInterfSet c.K))
        (certVarFn c)).submatrix rows cols).det ≠ 0 := by
  have hprime241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  have hm := checkCertMeta_spec hmeta
  have hcK : c.K = K := hm.hcK
  subst hcK
  have hr_eq := hm.hcr; have hK6 := hm.hK6; have hcN := hm.hcN; have hPsz := hm.hPsz
  rw [verifyCertSlice_def] at hcert
  have hspec := verifyCertRows_spec c hm hN_le c.PTree 0 hm.hPwf hm.hPall hcert
  have hP_len : c.PTree.toList.length = c.PTree.size := bTree_toList_length c.PTree
  have hP_nd : c.PTree.toList.Nodup := bTree_boundsSorted_nodup c.PTree hm.hPsort
  have hP_all : ∀ p ∈ c.PTree.toList, isCanonPair c.K p = true :=
    (bTree_all_iff _ _).mp hm.hPall
  have hN_case : (c.K % 2 = 0 ∧ c.N = 2 * c.PTree.size) ∨
      (c.K % 2 ≠ 0 ∧ c.N = c.PTree.size) := by
    by_cases heven : c.K % 2 = 0
    · left; refine ⟨heven, ?_⟩; rw [hcN, hPsz]; simp [heven]; ring
    · right; refine ⟨heven, ?_⟩; rw [hcN, hPsz]; simp [heven]
  let p_piv : Fin c.K := ⟨c.K - 1, by omega⟩
  have hp_piv_in_L : p_piv ∈ canonicalInterfSet c.K := by
    rw [mem_canonicalInterfSet_iff, halfLoad_def]
    change 2 * ((c.K - 1) / 2) ≤ c.K - 1
    omega
  let toPairIdx : Fin c.PTree.size → PrecodingPairIdx c.K (canonicalInterfSet c.K) := fun i ↦
    let hsp := hspec i.1 i.2
    ⟨(⟨(c.PTree.toList[i.1]'(by rw [hP_len]; exact i.2)).1, hsp.choose⟩,
      finsetOfList c.K (c.PTree.toList[i.1]'(by rw [hP_len]; exact i.2)).2), hsp.choose_spec.choose⟩
  have htoPairIdx_inj : Function.Injective toPairIdx := by
    intro i₁ i₂ heq
    have h1 := hP_all _ (List.getElem_mem (by rw [hP_len]; exact i₁.2))
    have h2 := hP_all _ (List.getElem_mem (by rw [hP_len]; exact i₂.2))
    have hk : (c.PTree.toList[i₁.1]'(by rw [hP_len]; exact i₁.2)).1 =
        (c.PTree.toList[i₂.1]'(by rw [hP_len]; exact i₂.2)).1 :=
      congrArg (fun x : PrecodingPairIdx c.K (canonicalInterfSet c.K) ↦ x.1.1.1) heq
    have hT : finsetOfList c.K (c.PTree.toList[i₁.1]'(by rw [hP_len]; exact i₁.2)).2 =
        finsetOfList c.K (c.PTree.toList[i₂.1]'(by rw [hP_len]; exact i₂.2)).2 :=
      congrArg (fun x : PrecodingPairIdx c.K (canonicalInterfSet c.K) ↦ x.1.2) heq
    exact Fin.ext (hP_nd.getElem_inj_iff.mp (isCanonPair_inj h1 h2 hk hT))
  have hcard_P : Fintype.card (Fin c.PTree.size) =
      Fintype.card (PrecodingPairIdx c.K (canonicalInterfSet c.K)) := by
    rw [Fintype.card_fin, Fintype.card_coe,
      card_precodingPairs (by omega) (canonicalInterfSet_mem_rSubsets c.K), hPsz]
    by_cases heven : Even c.K
    · have hmod : c.K % 2 = 0 := Nat.even_iff.mp heven
      rw [colCount_of_even heven, halfLoad_def]; simp [hmod]
    · have hodd : Odd c.K := Nat.not_even_iff_odd.mp heven
      have hmod : c.K % 2 ≠ 0 := fun h ↦ heven (Nat.even_iff.mpr h)
      rw [colCount_of_odd hodd, halfLoad_def]; simp [hmod]
  let pairBij : Fin c.PTree.size ≃ PrecodingPairIdx c.K (canonicalInterfSet c.K) :=
    Equiv.ofBijective toPairIdx ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨htoPairIdx_inj, hcard_P⟩)
  have hL_card : (canonicalInterfSet c.K).card = if c.K % 2 = 0 then 2 else 1 := by
    rw [card_canonicalInterfSet]
    by_cases heven : c.K % 2 = 0
    · simp [heven, interfCard_of_even (by omega) (Nat.even_iff.mpr heven)]
    · have hodd : Odd c.K := Nat.odd_iff.mpr (by omega)
      simp [heven, interfCard_of_odd hodd]
  have hp2_in_L : c.K % 2 = 0 →
      (⟨c.K - 2, by omega⟩ : Fin c.K) ∈ canonicalInterfSet c.K := by
    intro heven
    rw [mem_canonicalInterfSet_iff, halfLoad_def]
    change 2 * ((c.K - 1) / 2) ≤ c.K - 2
    omega
  let rowFin : Fin c.N → EffCoeffIdx c.K (canonicalInterfSet c.K) := fun r ↦
    if heven : c.K % 2 = 0 then
      let b := pairBij ⟨r.1 / 2, by
        rcases hN_case with ⟨_, hN2⟩ | ⟨hno, _⟩ <;> [omega; exact False.elim (hno heven)]⟩
      if r.1 % 2 = 0 then ⟨b, ⟨b.1.1, Finset.mem_insert_self _ _⟩⟩
      else ⟨b, ⟨⟨c.K - 2, by omega⟩, Finset.mem_insert_of_mem (hp2_in_L heven)⟩⟩
    else
      let b := pairBij ⟨r.1, by
        rcases hN_case with ⟨hyes, _⟩ | ⟨_, hN1⟩ <;> [exact False.elim (heven hyes); omega]⟩
      ⟨b, ⟨b.1.1, Finset.mem_insert_self _ _⟩⟩
  have hrowFin_even_even : ∀ (r : Fin c.N) (heven : c.K % 2 = 0) (hrp : r.1 % 2 = 0)
      (hq : r.1 / 2 < c.PTree.size),
      rowFin r = ⟨pairBij ⟨r.1 / 2, hq⟩, ⟨(pairBij ⟨r.1 / 2, hq⟩).1.1,
        Finset.mem_insert_self _ _⟩⟩ := by
    intro r heven hrp hq
    dsimp only [rowFin]
    simp only [heven, hrp, ↓reduceDIte, ↓reduceIte]
  have hrowFin_even_odd : ∀ (r : Fin c.N) (heven : c.K % 2 = 0) (hrp : r.1 % 2 ≠ 0)
      (hq : r.1 / 2 < c.PTree.size),
      rowFin r = ⟨pairBij ⟨r.1 / 2, hq⟩, ⟨⟨c.K - 2, by omega⟩,
        Finset.mem_insert_of_mem (hp2_in_L heven)⟩⟩ := by
    intro r heven hrp hq
    dsimp only [rowFin]
    simp only [heven, hrp, ↓reduceDIte, ↓reduceIte]
  have hrowFin_odd : ∀ (r : Fin c.N) (heven : c.K % 2 ≠ 0) (hq : r.1 < c.PTree.size),
      rowFin r = ⟨pairBij ⟨r.1, hq⟩, ⟨(pairBij ⟨r.1, hq⟩).1.1,
        Finset.mem_insert_self _ _⟩⟩ := by
    intro r heven hq
    dsimp only [rowFin]
    simp only [heven, ↓reduceDIte]
  let rowRight : PrecodingPairIdx c.K (canonicalInterfSet c.K) →
      EffCoeffIdx c.K (canonicalInterfSet c.K) := fun b ↦
    ⟨b, ⟨p_piv, Finset.mem_insert_of_mem hp_piv_in_L⟩⟩
  let rowFun : Fin c.N ⊕ PrecodingPairIdx c.K (canonicalInterfSet c.K) →
      EffCoeffIdx c.K (canonicalInterfSet c.K) := Sum.elim rowFin rowRight
  have hrow_inj : Function.Injective rowFun := by
    have hk_ne_piv : ∀ (b : PrecodingPairIdx c.K (canonicalInterfSet c.K)), b.1.1 ≠ p_piv :=
      fun b heq ↦ (mem_precodingPairs_valid (by omega)
        (canonicalInterfSet_mem_rSubsets c.K) b.2).1 (heq ▸ hp_piv_in_L)
    have hk_ne_p2 : ∀ (b : PrecodingPairIdx c.K (canonicalInterfSet c.K)),
        c.K % 2 = 0 → b.1.1.1 ≠ c.K - 2 := fun b heven heq ↦
      (mem_precodingPairs_valid (by omega) (canonicalInterfSet_mem_rSubsets c.K) b.2).1
        ((Fin.ext heq : b.1.1 = ⟨c.K - 2, by omega⟩) ▸ hp2_in_L heven)
    have hrowFin_p2_ne_piv : ∀ r : Fin c.N, (rowFin r).2.1 ≠ p_piv := by
      intro r hval
      by_cases heven : c.K % 2 = 0
      · have hq : r.1 / 2 < c.PTree.size := by
          rcases hN_case with ⟨_, _⟩ | ⟨hno, _⟩ <;> [omega; exact False.elim (hno heven)]
        by_cases hrp : r.1 % 2 = 0
        · rw [hrowFin_even_even r heven hrp hq] at hval; exact hk_ne_piv _ hval
        · rw [hrowFin_even_odd r heven hrp hq] at hval
          exact (by omega : c.K - 2 ≠ c.K - 1) (congrArg Fin.val hval)
      · have hq : r.1 < c.PTree.size := by
          rcases hN_case with ⟨hyes, _⟩ | ⟨_, _⟩ <;> [exact False.elim (heven hyes); omega]
        rw [hrowFin_odd r heven hq] at hval; exact hk_ne_piv _ hval
    intro x y hxy
    rcases x with r₁ | b₁ <;> rcases y with r₂ | b₂
    · dsimp only [rowFun, Sum.elim_inl] at hxy
      by_cases heven : c.K % 2 = 0
      · have hq1 : r₁.1 / 2 < c.PTree.size := by
          rcases hN_case with ⟨_, _⟩ | ⟨hno, _⟩ <;> [omega; exact False.elim (hno heven)]
        have hq2 : r₂.1 / 2 < c.PTree.size := by
          rcases hN_case with ⟨_, _⟩ | ⟨hno, _⟩ <;> [omega; exact False.elim (hno heven)]
        by_cases hr1 : r₁.1 % 2 = 0 <;> by_cases hr2 : r₂.1 % 2 = 0
        · rw [hrowFin_even_even r₁ heven hr1 hq1, hrowFin_even_even r₂ heven hr2 hq2] at hxy
          have hb : pairBij ⟨r₁.1 / 2, hq1⟩ = pairBij ⟨r₂.1 / 2, hq2⟩ := (Sigma.ext_iff.mp hxy).1
          have hq : r₁.1 / 2 = r₂.1 / 2 := congrArg Fin.val (pairBij.injective hb)
          exact congrArg Sum.inl (Fin.ext (by omega))
        · rw [hrowFin_even_even r₁ heven hr1 hq1, hrowFin_even_odd r₂ heven hr2 hq2] at hxy
          exact False.elim (hk_ne_p2 _ heven
            (congrArg (fun s : EffCoeffIdx c.K (canonicalInterfSet c.K) ↦ s.2.1.1) hxy))
        · rw [hrowFin_even_odd r₁ heven hr1 hq1, hrowFin_even_even r₂ heven hr2 hq2] at hxy
          exact False.elim (hk_ne_p2 _ heven
            (congrArg (fun s : EffCoeffIdx c.K (canonicalInterfSet c.K) ↦ s.2.1.1) hxy).symm)
        · rw [hrowFin_even_odd r₁ heven hr1 hq1, hrowFin_even_odd r₂ heven hr2 hq2] at hxy
          have hb : pairBij ⟨r₁.1 / 2, hq1⟩ = pairBij ⟨r₂.1 / 2, hq2⟩ := (Sigma.ext_iff.mp hxy).1
          have hq : r₁.1 / 2 = r₂.1 / 2 := congrArg Fin.val (pairBij.injective hb)
          exact congrArg Sum.inl (Fin.ext (by omega))
      · have hq1 : r₁.1 < c.PTree.size := by
          rcases hN_case with ⟨hyes, _⟩ | ⟨_, _⟩ <;> [exact False.elim (heven hyes); omega]
        have hq2 : r₂.1 < c.PTree.size := by
          rcases hN_case with ⟨hyes, _⟩ | ⟨_, _⟩ <;> [exact False.elim (heven hyes); omega]
        rw [hrowFin_odd r₁ heven hq1, hrowFin_odd r₂ heven hq2] at hxy
        have hb : pairBij ⟨r₁.1, hq1⟩ = pairBij ⟨r₂.1, hq2⟩ := (Sigma.ext_iff.mp hxy).1
        have hq : r₁.1 = r₂.1 :=
          congrArg (fun x : Fin c.PTree.size ↦ x.1) (pairBij.injective hb)
        exact congrArg Sum.inl (Fin.ext hq)
    · exact False.elim (hrowFin_p2_ne_piv r₁
        (congrArg (fun s : EffCoeffIdx c.K (canonicalInterfSet c.K) ↦ s.2.1) hxy))
    · exact False.elim (hrowFin_p2_ne_piv r₂
        (congrArg (fun s : EffCoeffIdx c.K (canonicalInterfSet c.K) ↦ s.2.1) hxy).symm)
    · dsimp only [rowFun, Sum.elim_inr, rowRight] at hxy
      exact congrArg Sum.inr (Sigma.ext_iff.mp hxy).1
  have hcard_rows :
      Fintype.card (Fin c.N ⊕ PrecodingPairIdx c.K (canonicalInterfSet c.K)) =
      Fintype.card (EffCoeffIdx c.K (canonicalInterfSet c.K)) := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    have hinner : ∀ b : PrecodingPairIdx c.K (canonicalInterfSet c.K),
        Fintype.card {p' : Fin c.K // p' ∈ insert b.1.1 (canonicalInterfSet c.K)} =
          (if c.K % 2 = 0 then 2 else 1) + 1 := fun b ↦ by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem
        (mem_precodingPairs_valid (by omega)
          (canonicalInterfSet_mem_rSubsets c.K) b.2).1, hL_card]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
    rw [← hcard_P, Fintype.card_fin]
    rcases hN_case with ⟨heven, hN2⟩ | ⟨hodd, hN1⟩
    · simp only [heven, ↓reduceIte]; omega
    · simp only [hodd, ↓reduceIte]; omega
  let rows : (Fin c.N ⊕ PrecodingPairIdx c.K (canonicalInterfSet c.K)) ≃
      EffCoeffIdx c.K (canonicalInterfSet c.K) :=
    Equiv.ofBijective rowFun ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hrow_inj, hcard_rows⟩)
  refine ⟨rows, certSelectedCol c hm, ?_⟩
  let J := TauCeti.jacobiMatrixAt (effectiveChannelPoly (ZMod 241) c.K (canonicalInterfSet c.K))
    (certVarFn c)
  let A : Matrix (Fin c.N) (Fin c.N) (ZMod 241) :=
    Matrix.of fun i e ↦ J (rowFin i) (certSelectedCol c hm (Sum.inl e))
  let B : Matrix (Fin c.N) (PrecodingPairIdx c.K (canonicalInterfSet c.K)) (ZMod 241) :=
    Matrix.of fun i b ↦ J (rowFin i) (Sum.inl b)
  let C : Matrix (PrecodingPairIdx c.K (canonicalInterfSet c.K)) (Fin c.N) (ZMod 241) :=
    Matrix.of fun b e ↦ J (rowRight b) (certSelectedCol c hm (Sum.inl e))
  let D : Matrix (PrecodingPairIdx c.K (canonicalInterfSet c.K))
      (PrecodingPairIdx c.K (canonicalInterfSet c.K)) (ZMod 241) :=
    Matrix.of fun b₁ b₂ ↦ J (rowRight b₁) (Sum.inl b₂)
  have hsub_eq : J.submatrix rows (certSelectedCol c hm) = Matrix.fromBlocks A B C D := by
    refine Matrix.ext fun r c' ↦ ?_
    rcases r with i | b₁ <;> rcases c' with e | b₂ <;>
      simp [J, A, B, C, D, rows, rowFun, certSelectedCol_inr]
  rw [hsub_eq]
  have hD_diag : D = Matrix.diagonal fun b ↦
      MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv)) := by
    refine Matrix.ext fun b₁ b₂ ↦ ?_
    simp only [D, Matrix.of_apply, rowRight, J]; rw [jacobiMatrixAt_effectiveChannelPoly_inl]
    simp only [Matrix.diagonal_apply]
    by_cases h1 : b₁ = b₂
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  have hD_ne : ∀ b : PrecodingPairIdx c.K (canonicalInterfSet c.K),
      MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv)) ≠ 0 := fun b ↦ by
    obtain ⟨q, hq⟩ := pairBij.surjective b
    rw [hq.symm]; exact (hspec q.1 q.2).choose_spec.choose_spec.1
  let D_inv : Matrix (PrecodingPairIdx c.K (canonicalInterfSet c.K))
      (PrecodingPairIdx c.K (canonicalInterfSet c.K)) (ZMod 241) :=
    Matrix.diagonal fun b ↦ (MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) b p_piv)))⁻¹
  have hD_inv : D_inv * D = 1 := by
    rw [hD_diag]; ext b₁ b₂
    simp only [D_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> [exact inv_mul_cancel₀ (hD_ne b₁); rfl]
  have : Invertible D := invertibleOfLeftInverse D D_inv hD_inv
  have hD_det : D.det ≠ 0 := by
    rw [hD_diag, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun b _ ↦ hD_ne b
  rw [Matrix.det_fromBlocks₂₂]
  have hinvD : ⅟D = D_inv := invOf_eq_left_inv hD_inv
  have hDu_ne_congr : ∀ (r1 r2 : EffCoeffIdx c.K (canonicalInterfSet c.K)), r1 = r2 →
      MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) r1.1 r1.2.1)) ≠ 0 →
      MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) r2.1 r2.2.1)) ≠ 0 := by
    rintro r1 r2 rfl h; exact h
  have hDu_ne : ∀ i : Fin c.N,
      MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1)) ≠ 0 := by
    intro i
    by_cases heven : c.K % 2 = 0
    · have hq : i.1 / 2 < c.PTree.size := by
        rcases hN_case with ⟨_, _⟩ | ⟨hno, _⟩ <;> [omega; exact False.elim (hno heven)]
      have hsp := hspec (i.1 / 2) hq
      by_cases hpar : i.1 % 2 = 0
      · exact hDu_ne_congr _ (rowFin i) (hrowFin_even_even i heven hpar hq).symm
          hsp.choose_spec.choose_spec.2.1.1
      · exact hDu_ne_congr _ (rowFin i) (hrowFin_even_odd i heven hpar hq).symm
          (hsp.choose_spec.choose_spec.2.2 heven).1
    · have hq : i.1 < c.PTree.size := by
        rcases hN_case with ⟨hyes, _⟩ | ⟨_, _⟩ <;> [exact False.elim (heven hyes); omega]
      exact hDu_ne_congr _ (rowFin i) (hrowFin_odd i heven hq).symm
        (hspec i.1 hq).choose_spec.choose_spec.2.1.1
  let Du_inv : Matrix (Fin c.N) (Fin c.N) (ZMod 241) := Matrix.diagonal fun i ↦
    (MvPolynomial.eval (certVarFn c)
      (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1)))⁻¹
  have hDu_det : Du_inv.det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hDu_ne i)
  let colTree := buildColTree c
  let M_inv : Matrix (Fin c.N) (Fin c.N) (ZMod 241) :=
    Matrix.of fun e j ↦ (limb24 (colTree.get 0 j.1) (c.N - 1 - e.1) : ZMod 241)
  have hprod_id : Du_inv * (A - B * ⅟D * C) * M_inv = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hrow_entry : ∀ e : Fin c.N,
        (Du_inv * (A - B * ⅟D * C)) i e =
        (MvPolynomial.eval (certVarFn c) (Matrix.det
          (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1)))⁻¹ *
          J (rowFin i) (certSelectedCol c hm (Sum.inl e)) -
        (MvPolynomial.eval (certVarFn c) (Matrix.det
          (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 p_piv)))⁻¹ *
          J (rowRight (rowFin i).1) (certSelectedCol c hm (Sum.inl e)) := fun e ↦ by
      have hmul_diag : (Du_inv * (A - B * ⅟D * C)) i e =
          (MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1)))⁻¹ *
            (A i e - ∑ b, B i b * (MvPolynomial.eval (certVarFn c) (Matrix.det
              (effectiveChannelMinorMatrix (ZMod 241) b p_piv)))⁻¹ * C b e) := by
        simp only [hinvD, Du_inv, D_inv, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
          ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hmul_diag, mul_sub]; congr 1
      have hB_sum : ∑ b : PrecodingPairIdx c.K (canonicalInterfSet c.K),
          B i b * (MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) b p_piv)))⁻¹ * C b e =
          B i (rowFin i).1 * (MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 p_piv)))⁻¹ *
            C (rowFin i).1 e := by
        rw [Finset.sum_eq_single (rowFin i).1]
        · intro b _ hne
          simp only [B, Matrix.of_apply, J]
          rw [jacobiMatrixAt_effectiveChannelPoly_inl]; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hB_sum]
      have hB_self : B i (rowFin i).1 = MvPolynomial.eval (certVarFn c)
          (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1)) := by
        simp only [B, Matrix.of_apply, J]; rw [jacobiMatrixAt_effectiveChannelPoly_inl]; simp
      rw [hB_self]
      set d1 := MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1))
      set dp := MvPolynomial.eval (certVarFn c)
        (Matrix.det (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 p_piv))
      calc
        d1⁻¹ * (d1 * dp⁻¹ * C (rowFin i).1 e) = (d1⁻¹ * d1) * dp⁻¹ * C (rowFin i).1 e := by ring
        _ = dp⁻¹ * J (rowRight (rowFin i).1) (certSelectedCol c hm (Sum.inl e)) := by
          rw [inv_mul_cancel₀ (hDu_ne i), one_mul]; rfl
    simp_rw [hrow_entry]
    have hfin_dot {q : Fin c.PTree.size} {p' : Fin c.K}
        {hp'2 : p' ∈ insert (toPairIdx q).1.1 (canonicalInterfSet c.K)}
        {hpiv2 : p_piv ∈ insert (toPairIdx q).1.1 (canonicalInterfSet c.K)}
        (hrow1 : (rowFin i).1 = toPairIdx q) (hrow2 : (rowFin i).2.1 = p') {idx_row : ℕ}
        (hdot : ∑ e : Fin c.N,
          ((MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (toPairIdx q) p')))⁻¹ *
              J ⟨toPairIdx q, ⟨p', hp'2⟩⟩ (certSelectedCol c hm (Sum.inl e)) -
            (MvPolynomial.eval (certVarFn c) (Matrix.det
              (effectiveChannelMinorMatrix (ZMod 241) (toPairIdx q) p_piv)))⁻¹ *
              J ⟨toPairIdx q, ⟨p_piv, hpiv2⟩⟩ (certSelectedCol c hm (Sum.inl e))) *
            M_inv e j = if idx_row = j.1 then 1 else 0)
        (hidx : idx_row = i.1) :
        ∑ e : Fin c.N,
          ((MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1)))⁻¹ *
              J (rowFin i) (certSelectedCol c hm (Sum.inl e)) -
            (MvPolynomial.eval (certVarFn c) (Matrix.det
              (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 p_piv)))⁻¹ *
              J (rowRight (rowFin i).1) (certSelectedCol c hm (Sum.inl e))) * M_inv e j =
          if i = j then 1 else 0 := by
      rw [hidx] at hdot
      have hsub_l : ∀ (e : Fin c.N),
          (MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 (rowFin i).2.1)))⁻¹ *
            J (rowFin i) (certSelectedCol c hm (Sum.inl e)) =
          (MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (toPairIdx q) p')))⁻¹ *
            J ⟨toPairIdx q, ⟨p', hp'2⟩⟩ (certSelectedCol c hm (Sum.inl e)) := fun e ↦ by
        have hcong : ∀ (b1 b2 : PrecodingPairIdx c.K (canonicalInterfSet c.K))
            (q1 q2 : Fin c.K) (hq1 : q1 ∈ insert b1.1.1 (canonicalInterfSet c.K))
            (hq2 : q2 ∈ insert b2.1.1 (canonicalInterfSet c.K)), b1 = b2 → q1 = q2 →
            (MvPolynomial.eval (certVarFn c) (Matrix.det
              (effectiveChannelMinorMatrix (ZMod 241) b1 q1)))⁻¹ *
              J ⟨b1, ⟨q1, hq1⟩⟩ (certSelectedCol c hm (Sum.inl e)) =
            (MvPolynomial.eval (certVarFn c) (Matrix.det
              (effectiveChannelMinorMatrix (ZMod 241) b2 q2)))⁻¹ *
              J ⟨b2, ⟨q2, hq2⟩⟩ (certSelectedCol c hm (Sum.inl e)) := by
          rintro b1 b2 q1 q2 hq1 hq2 rfl rfl; rfl
        exact hcong (rowFin i).1 (toPairIdx q) (rowFin i).2.1 p' (rowFin i).2.2 hp'2 hrow1 hrow2
      have hsub_r : ∀ (e : Fin c.N),
          (MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (rowFin i).1 p_piv)))⁻¹ *
            J (rowRight (rowFin i).1) (certSelectedCol c hm (Sum.inl e)) =
          (MvPolynomial.eval (certVarFn c) (Matrix.det
            (effectiveChannelMinorMatrix (ZMod 241) (toPairIdx q) p_piv)))⁻¹ *
            J ⟨toPairIdx q, ⟨p_piv, hpiv2⟩⟩ (certSelectedCol c hm (Sum.inl e)) := fun e ↦ by
        have hcong : ∀ (b1 b2 : PrecodingPairIdx c.K (canonicalInterfSet c.K))
            (hp1 : p_piv ∈ insert b1.1.1 (canonicalInterfSet c.K))
            (hp2 : p_piv ∈ insert b2.1.1 (canonicalInterfSet c.K)), b1 = b2 →
            (MvPolynomial.eval (certVarFn c) (Matrix.det
              (effectiveChannelMinorMatrix (ZMod 241) b1 p_piv)))⁻¹ *
              J ⟨b1, ⟨p_piv, hp1⟩⟩ (certSelectedCol c hm (Sum.inl e)) =
            (MvPolynomial.eval (certVarFn c) (Matrix.det
              (effectiveChannelMinorMatrix (ZMod 241) b2 p_piv)))⁻¹ *
              J ⟨b2, ⟨p_piv, hp2⟩⟩ (certSelectedCol c hm (Sum.inl e)) := by
          rintro b1 b2 hp1 hp2 rfl; rfl
        exact hcong (rowFin i).1 (toPairIdx q) (Finset.mem_insert_of_mem hp_piv_in_L) hpiv2 hrow1
      simp_rw [hsub_l, hsub_r]
      rw [hdot]; simp [Fin.ext_iff]
    by_cases heven : c.K % 2 = 0
    · have hq : i.1 / 2 < c.PTree.size := by
        rcases hN_case with ⟨_, _⟩ | ⟨hno, _⟩ <;> [omega; exact False.elim (hno heven)]
      have hsp := hspec (i.1 / 2) hq
      by_cases hpar : i.1 % 2 = 0
      · have hdot := hsp.choose_spec.choose_spec.2.1.2 j
        simp only [zero_add, heven, ↓reduceIte] at hdot
        have hrf := hrowFin_even_even i heven hpar hq
        have hr_pair : (rowFin i).1 = pairBij ⟨i.1 / 2, hq⟩ := congrArg Sigma.fst hrf
        have hr_p' : (rowFin i).2.1 = (pairBij ⟨i.1 / 2, hq⟩).1.1 :=
          congrArg (fun s : EffCoeffIdx c.K (canonicalInterfSet c.K) ↦ s.2.1) hrf
        exact hfin_dot (q := ⟨i.1 / 2, hq⟩) (p' := (toPairIdx ⟨i.1 / 2, hq⟩).1.1)
          (hp'2 := Finset.mem_insert_self _ _) (hpiv2 := canon_piv_mem_insert (by omega) _)
          hr_pair hr_p' hdot (by omega)
      · have hdot := (hsp.choose_spec.choose_spec.2.2 heven).2 j
        simp only [zero_add] at hdot
        have hrf := hrowFin_even_odd i heven hpar hq
        have hr_pair : (rowFin i).1 = pairBij ⟨i.1 / 2, hq⟩ := congrArg Sigma.fst hrf
        have hr_p' : (rowFin i).2.1 = ⟨c.K - 2, by omega⟩ :=
          congrArg (fun s : EffCoeffIdx c.K (canonicalInterfSet c.K) ↦ s.2.1) hrf
        exact hfin_dot (q := ⟨i.1 / 2, hq⟩) (p' := ⟨c.K - 2, by omega⟩)
          (hp'2 := canon_p2_mem_insert (by omega) heven _)
          (hpiv2 := canon_piv_mem_insert (by omega) _)
          hr_pair hr_p' hdot (by omega)
    · have hq : i.1 < c.PTree.size := by
        rcases hN_case with ⟨hyes, _⟩ | ⟨_, _⟩ <;> [exact False.elim (heven hyes); omega]
      have hdot := (hspec i.1 hq).choose_spec.choose_spec.2.1.2 j
      simp only [zero_add, heven, ↓reduceIte] at hdot
      have hrf := hrowFin_odd i heven hq
      have hr_pair : (rowFin i).1 = pairBij ⟨i.1, hq⟩ := congrArg Sigma.fst hrf
      have hr_p' : (rowFin i).2.1 = (pairBij ⟨i.1, hq⟩).1.1 :=
        congrArg (fun s : EffCoeffIdx c.K (canonicalInterfSet c.K) ↦ s.2.1) hrf
      exact hfin_dot (q := ⟨i.1, hq⟩) (p' := (toPairIdx ⟨i.1, hq⟩).1.1)
        (hp'2 := Finset.mem_insert_self _ _) (hpiv2 := canon_piv_mem_insert (by omega) _)
        hr_pair hr_p' hdot rfl
  have hdet_prod : Du_inv.det * (A - B * ⅟D * C).det * M_inv.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hprod_id, Matrix.det_one]
  have hschur_det : (A - B * ⅟D * C).det ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hdet_prod; cases hdet_prod
  exact mul_ne_zero hD_det hschur_det

/-! ### 2. Characteristic-Zero Lifting and Main Algebraic Independence Theorems -/

private lemma algebraicIndependent_of_cert {K : ℕ} (c : CertData)
    (hmeta : checkCertMeta K c = true) (hN_le : c.N ≤ 256)
    (hcert : verifyCertSlice c c.PTree 0 = true)
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    AlgebraicIndependent R (effectiveChannelPoly R K (canonicalInterfSet K)) := by
  have hm := checkCertMeta_spec hmeta
  have hcK : c.K = K := hm.hcK
  subst hcK
  obtain ⟨rows, cols, hdet_mod⟩ := cert_jacobi_submatrix_det_ne_zero c.K c hmeta hN_le hcert
  have hdet_int_ne : ((TauCeti.jacobiMatrixAt
      (effectiveChannelPoly ℤ c.K (canonicalInterfSet c.K))
      (certVarInt c)).submatrix rows cols).det ≠ 0 := by
    intro h0
    apply hdet_mod
    have hmap : ((TauCeti.jacobiMatrixAt
        (effectiveChannelPoly (ZMod 241) c.K (canonicalInterfSet c.K))
        (certVarFn c)).submatrix rows cols).det =
        (Int.castRingHom (ZMod 241))
          (((TauCeti.jacobiMatrixAt (effectiveChannelPoly ℤ c.K (canonicalInterfSet c.K))
            (certVarInt c)).submatrix rows cols).det) := by
      rw [certVarFn_eq_intCast c,
        jacobiMatrixAt_map_effectiveChannelPoly (Int.castRingHom (ZMod 241)) c.K
          (canonicalInterfSet c.K) (certVarInt c),
        Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [hmap, h0, map_zero]
  let F := FractionRing R
  have hR_F : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hcharF : CharZero F :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := R)
      (hR_F (by rw [← map_natCast (algebraMap R F), ← map_natCast (algebraMap R F)] at hab
                exact hab))⟩
  let φ : ℤ →+* F := Int.castRingHom F
  have hφ_inj : Function.Injective φ := Int.cast_injective
  have hdet_F : ((TauCeti.jacobiMatrixAt
      (effectiveChannelPoly F c.K (canonicalInterfSet c.K))
      (φ ∘ certVarInt c)).submatrix rows cols).det ≠ 0 := by
    rw [jacobiMatrixAt_map_effectiveChannelPoly φ c.K (canonicalInterfSet c.K) (certVarInt c),
      Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff φ hφ_inj).mpr hdet_int_ne
  have hsurj_F := mulVec_surjective_of_submatrix_det_ne_zero rows cols hdet_F
  have hind_F : AlgebraicIndependent F (effectiveChannelPoly F c.K (canonicalInterfSet c.K)) :=
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hsurj_F
  refine algebraicIndependent_of_map_injective (algebraMap R F) hR_F ?_
  simpa only [Function.comp_def, map_effectiveChannelPoly (algebraMap R F)] using hind_F

private lemma checkCertMeta_of_even_mem {K : ℕ} {c : CertData}
    (hmem : (K, c) ∈ [(6, cert6), (8, cert8), (10, cert10), (12, cert12), (14, cert14)]) :
    checkCertMeta K c = true :=
  (List.all_eq_true.mp certs_even_meta) (K, c) hmem

private lemma checkCertMeta_of_odd_mem {K : ℕ} {c : CertData}
    (hmem : (K, c) ∈ [(7, cert7), (9, cert9), (11, cert11), (13, cert13), (15, cert15)]) :
    checkCertMeta K c = true :=
  (List.all_eq_true.mp certs_odd_meta) (K, c) hmem

/-- Algebraic independence of the post-ZF effective channel polynomials over any
characteristic-zero integral domain `R` for all $5 \le \mathsf{K} \le 15$ and every
interference set $\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$. -/
theorem algebraicIndependent_effectiveChannelPoly_over (R : Type*) [CommRing R] [IsDomain R]
    [CharZero R] {K : ℕ} (hK5 : 5 ≤ K) (hK15 : K ≤ 15) {L : Finset (Fin K)}
    (hL : L ∈ rSubsets K (interfCard K)) :
    AlgebraicIndependent R (effectiveChannelPoly R K L) := by
  have h_even {K' : ℕ} {c : CertData}
      (hmem : (K', c) ∈ [(6, cert6), (8, cert8), (10, cert10), (12, cert12), (14, cert14)])
      (hN : c.N ≤ 256) (hok : verifyCertSlice c c.PTree 0 = true) (hK5' : 5 ≤ K')
      {L' : Finset (Fin K')} (hL' : L' ∈ rSubsets K' (interfCard K')) :
      AlgebraicIndependent R (effectiveChannelPoly R K' L') :=
    algebraicIndependent_effectiveChannelPoly_of_canonical hK5'
      (algebraicIndependent_of_cert c (checkCertMeta_of_even_mem hmem) hN hok R) hL'
  have h_odd {K' : ℕ} {c : CertData}
      (hmem : (K', c) ∈ [(7, cert7), (9, cert9), (11, cert11), (13, cert13), (15, cert15)])
      (hN : c.N ≤ 256) (hok : verifyCertSlice c c.PTree 0 = true) (hK5' : 5 ≤ K')
      {L' : Finset (Fin K')} (hL' : L' ∈ rSubsets K' (interfCard K')) :
      AlgebraicIndependent R (effectiveChannelPoly R K' L') :=
    algebraicIndependent_effectiveChannelPoly_of_canonical hK5'
      (algebraicIndependent_of_cert c (checkCertMeta_of_odd_mem hmem) hN hok R) hL'
  interval_cases K
  · exact algebraicIndependent_effectiveChannelPoly_K5 R hL
  · exact h_even (by simp) (by decide) cert6_ok (by decide) hL
  · exact h_odd (by simp) (by decide) cert7_ok (by decide) hL
  · exact h_even (by simp) (by decide) cert8_ok (by decide) hL
  · exact h_odd (by simp) (by decide) cert9_ok (by decide) hL
  · exact h_even (by simp) (by decide) cert10_ok (by decide) hL
  · exact h_odd (by simp) (by decide) cert11_ok (by decide) hL
  · exact h_even (by simp) (by decide) cert12_ok (by decide) hL
  · exact h_odd (by simp) (by decide) cert13_ok (by decide) hL
  · exact h_even (by simp) (by decide) cert14_ok (by decide) hL
  · exact h_odd (by simp) (by decide) cert15_ok (by decide) hL

/-- Algebraic independence of the complex post-ZF effective channel polynomials for all
$5 \le \mathsf{K} \le 15$ and every interference set
$\mathcal{L} \in [[\mathsf{K}]]^{\mathsf{K} - 2\mathsf{r}}$ (Section IV-B). -/
theorem algebraicIndependent_effectiveChannelPoly {K : ℕ} (hK5 : 5 ≤ K) (hK15 : K ≤ 15)
    {L : Finset (Fin K)} (hL : L ∈ rSubsets K (interfCard K)) :
    AlgebraicIndependent ℂ (effectiveChannelPoly ℂ K L) :=
  algebraicIndependent_effectiveChannelPoly_over ℂ hK5 hK15 hL

end Papers.arxiv_2601_11844
