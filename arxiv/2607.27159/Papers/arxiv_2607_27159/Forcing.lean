module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.ForcingCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing Lemma Complexity and Main Theorem (`lem:forcing`, `main.tex:230-254`)

This module completes the formalization of `Lemma lem:forcing` (`main.tex:230-254`):

* Multi-tape TM complexity certificates for `queryForcingFromHits` and `queryForcing`
  (building on `computableInO_lookupForcingHits` from `ForcingCore.lean`).
* Exact rational-threshold equivalence `isEtaGood_iff_paletteCount_le_rat` for `η ∈ (0, 1/2)`.
* **`lemma_forcing`**: full statement of `Lemma lem:forcing` (`main.tex:230-254`), giving both:
  - the `O*(2 ^ (H(1 / 2 - η) * n))` multi-tape TM preprocessing bound,
  - the literal `O*(2 ^ (n - |A|))` multi-tape TM query bound in the Word-RAM / hash-table
    lookup model (`ramLookupHits` + `queryForcingFromHits`) for every `A ⊆ V(G)`, and
  - the standalone multi-tape TM query bound `O*(2 ^ (n - |A|) + |H| + |enc H|)` (and literal
    `O*(2 ^ (n - |A|))` whenever `|A| ≤ (1 - H(1 / 2 - η)) * n`, while `queryForcingFromHits x []`
    runs in literal `O*(2 ^ (n - |A|))` without `H` whenever `|R| ≤ 2`).
* **`lemma_forcing_real`**: arbitrary real `η > 0` extension of `lem:forcing` with arbitrary
  entropy slack `δ > 0`.
* **`forcing_eta_ge_half_degenerate`**: compiling boundary witness for `## Formalization Notes`
  explaining why `η < 1 / 2` is necessary for the `H(1 / 2 - η)` bound.

## Main results

* `Papers.arxiv_2607_27159.computableInO_queryForcingFromHits`,
  `Papers.arxiv_2607_27159.computableInO_queryForcing`: multi-tape TM query complexity bounds.
* `Papers.arxiv_2607_27159.lemma_forcing`: full statement of `Lemma lem:forcing`.
* `Papers.arxiv_2607_27159.lemma_forcing_real`: arbitrary real `η > 0` extension of `lem:forcing`
  with arbitrarily small entropy slack `δ > 0`.
* `Papers.arxiv_2607_27159.forcing_eta_ge_half_degenerate`: boundary witness at `η > 1 / 2`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-time projections and induced subgraph certificate -/

private theorem computableInPolyTime_induceAdjGraph :
    ComputableInPolyTime (fun p : AdjGraph × List ℕ => induceAdjGraph p.1 p.2)
      (encPair AdjGraph.encAdjGraph (encList encUnary)) AdjGraph.encAdjGraph := by
  let encP := encPair AdjGraph.encAdjGraph (encList encUnary)
  have hG : ComputableInPolyTime (fun p : AdjGraph × List ℕ => p.1) encP AdjGraph.encAdjGraph :=
    fst _ _
  have hvs : ComputableInPolyTime (fun p : AdjGraph × List ℕ => p.2) encP (encList encUnary) :=
    snd _ _
  have hinst : ComputableInPolyTime (fun p : AdjGraph × List ℕ => (⟨p.1, []⟩ : ListColorInstance))
      encP encListColorInstance :=
    (hG.prod (const ([] : List (List Bool)))).of_enc_eq fun p => by
      rw [encListColorInstance_apply]
  have hind := computableInPolyTime_induceListColor.comp (hinst.prod hvs)
  exact ((fst AdjGraph.encAdjGraph (encList encBits)).comp
    (hind.of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      rw [encListColorInstance_apply])).of_enc_eq fun p => by
        dsimp only [Function.comp_apply]
        rw [induceListColor_G]

private theorem computableInPolyTime_query_counts (k : ℕ) :
    ComputableInPolyTime (fun x : ForcingQueryInput k => profileCountsList x.p)
      (encForcingQueryInput k) (encList encUnary) := by
  have h1 : ComputableInPolyTime (fun x : ForcingQueryInput k => (⟨x.G, x.p⟩ : ProfileInput k))
      (encForcingQueryInput k) (encProfileInput k) :=
    (fst _ _).comp (ComputableInPolyTime.of_eq fun x => (encForcingQueryInput_apply x).symm)
  exact (snd AdjGraph.encAdjGraph (encList encUnary)).comp
    (h1.of_enc_eq fun x => by rw [encProfileInput_apply])

/-! ### Query complexity certificates -/

/-- Auxiliary: the `Rᶜ`-complement family `F_Rc_compl` inside `queryForcingFromHits` depends only
on `x : ForcingQueryInput k` and is computable in `O((2 ^ (n - |A|) + 1) * (n + 1) ^ d)`. -/
private def queryFRcCompl (k : ℕ) (x : ForcingQueryInput k) : List (List Bool) :=
  let A_mask := bitsOfFinset x.A
  let R_bits := paletteBits k x.R
  let verts := complVerts x.G.n A_mask
  let m := verts.length
  let H_ind := induceAdjGraph x.G verts
  let counts := profileCountsList x.p
  let Rc_bits := (List.range k).map fun c => !R_bits.getD c false
  let F_Rc_tab := paletteRealTable k H_ind counts Rc_bits m
  F_Rc_tab.flatMap fun row =>
    if row.2 then [(List.range m).map fun j => !row.1.getD j false] else []

private theorem queryFRcCompl_bounds (k : ℕ) (x : ForcingQueryInput k) :
    (queryFRcCompl k x).length ≤ 2 ^ (x.G.n - x.A.card) ∧
    ∀ bs ∈ queryFRcCompl k x, bs.length = x.G.n - x.A.card := by
  dsimp only [queryFRcCompl]
  set verts := complVerts x.G.n (bitsOfFinset x.A)
  set m := verts.length
  have hm_eq : m = x.G.n - x.A.card := by
    dsimp only [m, verts]; rw [length_complVerts, setOfBits_bitsOfFinset]
  set H_ind := induceAdjGraph x.G verts
  have hHn : H_ind.n = m := induceAdjGraph_n x.G verts
  rw [paletteBits_compl x.R]
  obtain ⟨b, hb, _⟩ := paletteRealTable_correct H_ind x.p x.Rᶜ m
  rw [hb]
  have hgen : ∀ l : List (List Bool),
      ((l.map fun w => (w, b w)).flatMap fun row =>
        if row.2 then [(List.range m).map fun j => !row.1.getD j false] else []).length ≤
        l.length ∧
      ∀ bs ∈ ((l.map fun w => (w, b w)).flatMap fun row =>
        if row.2 then [(List.range m).map fun j => !row.1.getD j false] else []),
        bs.length = m := by
    intro l; induction l with
    | nil => simp
    | cons w l ih =>
      rw [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      cases b w
      · exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega,
          fun bs hbs => ih.2 bs (by simpa using hbs)⟩
      · refine ⟨by simp only [↓reduceIte, List.length_singleton]; omega, fun bs hbs => ?_⟩
        rcases List.mem_append.mp hbs with h | h
        · rw [List.mem_singleton.mp h]; simp
        · exact ih.2 bs h
  have hres := hgen (lexBounded H_ind.n m)
  rw [length_lexBounded, hHn, Nat.sum_range_choose] at hres
  rw [hHn]
  exact ⟨hm_eq ▸ hres.1, fun bs hbs => (hres.2 bs hbs).trans hm_eq⟩

private theorem computableInO_queryFRcCompl (k : ℕ) :
    ∃ d, ComputableInO (queryFRcCompl k) (encForcingQueryInput k) (encList encBits)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d) := by
  let encX := encForcingQueryInput k
  have hG := computableInPolyTime_query_G k
  have hC := computableInPolyTime_query_counts k
  have hA := computableInPolyTime_query_A k
  have hR := computableInPolyTime_query_R k
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hverts := computableInPolyTime_complVerts.comp (hn.prod hA)
  have hm : ComputableInPolyTime
      (fun x : ForcingQueryInput k => (complVerts x.G.n (bitsOfFinset x.A)).length)
      encX encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp hverts
  have hHind := computableInPolyTime_induceAdjGraph.comp (hG.prod hverts)
  have hRc : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        (List.range k).map fun c => !(paletteBits k x.R).getD c false) encX encBits :=
    mapToBitsWithInput (const (List.range k))
      ((bool_not.comp (bitsGetDWithInput (hR.comp (fst _ _)) (snd _ _) false)).of_enc_eq
        fun _ => rfl)
  obtain ⟨d_tab, htab⟩ := computableInO_paletteRealTable k hHind hC hRc hm
  obtain ⟨d_m, _, hm_deg⟩ := hm.exists_degree
  have hcb : ComputableInPolyTime
      (fun q : ℕ × BoolKey =>
        if q.2.2 then [(List.range q.1).map fun j => !q.2.1.getD j false] else [])
      (encPair encUnary encBoolKey) (encList encBits) := by
    let encQ := encPair encUnary encBoolKey
    have hmq : ComputableInPolyTime (fun q : ℕ × BoolKey => q.1) encQ encUnary := fst _ _
    have hbsq : ComputableInPolyTime (fun q : ℕ × BoolKey => q.2.1) encQ encBits :=
      (fst _ _).comp (snd _ _)
    have hb2q : ComputableInPolyTime (fun q : ℕ × BoolKey => q.2.2) encQ encBool :=
      (snd _ _).comp (snd _ _)
    have hnot : ComputableInPolyTime
        (fun q : ℕ × BoolKey => (List.range q.1).map fun j => !q.2.1.getD j false)
        encQ encBits :=
      mapToBitsWithInput (unary_range' hmq)
        ((bool_not.comp (bitsGetDWithInput (hbsq.comp (fst _ _)) (snd _ _) false)).of_enc_eq
          fun _ => rfl)
    exact (hb2q.ite' (hnot.cons' (const [])) (const [])).of_enc_eq fun _ => rfl
  obtain ⟨d_f, hf⟩ := computableInO_streamFlatMap hcb
  have hraw := (hf.comp (hm_deg.inO.prod htab)).of_enc_eq fun _ => rfl
  let d := max (2 * d_tab + 2) (max (2 * d_m + 2) (d_f + 2))
  let K := (5 * k + 32) ^ (d_tab + d_m + 2) * 16 ^ (d_f + 2) * 32 + 64
  refine ⟨d, hraw.mono K (fun x => ?_) (fun x => ?_)⟩
  all_goals
    set m := (complVerts x.G.n (bitsOfFinset x.A)).length
    have hm_eq : m = x.G.n - x.A.card := by
      dsimp only [m]; rw [length_complVerts, setOfBits_bitsOfFinset]
    have hm_le : m ≤ x.G.n := by omega
    set H_ind := induceAdjGraph x.G (complVerts x.G.n (bitsOfFinset x.A))
    have hHn : H_ind.n = m := induceAdjGraph_n _ _
    have hsum_eq : ∑ i ∈ Finset.range (m + 1), H_ind.n.choose i = 2 ^ (x.G.n - x.A.card) := by
      rw [hHn, Nat.sum_range_choose, hm_eq]
    set L := (encX x).length + 1
    set B := (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d
    have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
    have hL_p : ∀ q, L ^ q ≤ (5 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) := fun q => by
      calc L ^ q ≤ ((5 * k + 32) * (x.G.n + 1) ^ 2) ^ q :=
            Nat.pow_le_pow_left (length_encForcingQueryInput_poly k x) q
        _ = (5 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
    obtain ⟨bx, hbx, _⟩ := paletteRealTable_correct H_ind x.p x.Rᶜ m
    set tab := paletteRealTable k H_ind (profileCountsList x.p)
      ((List.range k).map fun c => !(paletteBits k x.R).getD c false) m
    have htab_eq : tab = (lexBounded H_ind.n m).map fun w => (w, bx w) := by
      dsimp only [tab]; rw [paletteBits_compl x.R, hbx]
    have htab_len : tab.length = 2 ^ (x.G.n - x.A.card) := by
      rw [htab_eq, List.length_map, length_lexBounded, hsum_eq]
    have htab_row : ∀ row ∈ tab, (encBoolKey row).length ≤ 2 * x.G.n + 4 := by
      intro row hr
      rw [htab_eq, List.mem_map] at hr; rcases hr with ⟨w, hw, rfl⟩
      rw [length_encBoolKey]; dsimp only
      rw [(mem_lexBounded_iff.mp hw).1, hHn]; omega
    have htab_lm : listMax (fun row => (encBoolKey row).length) tab ≤ 2 * x.G.n + 4 :=
      listMax_le htab_row
    have htab_enc : (encList encBoolKey tab).length ≤ 2 ^ (x.G.n - x.A.card) * (4 * x.G.n + 9) := by
      have h1 := length_encList_le encBoolKey tab htab_row
      rw [htab_len] at h1
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    have hlen_bd : (encX x).length ≤ (5 * k + 32) * B := by
      have h1 : (encX x).length ≤ (5 * k + 32) * (x.G.n + 1) ^ d :=
        (Nat.le_succ _).trans ((length_encForcingQueryInput_poly k x).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega))))
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    have hm_bd : L ^ d_m ≤ (5 * k + 32) ^ d_m * B := by
      have hp : (x.G.n + 1) ^ (2 * d_m) ≤ (x.G.n + 1) ^ d := Nat.pow_le_pow_right hn1 (by omega)
      exact ((hL_p d_m).trans (Nat.mul_le_mul_left _ hp)).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    have htab_bd : (2 ^ (x.G.n - x.A.card) + 1) * L ^ d_tab ≤ (5 * k + 32) ^ d_tab * B := by
      have hp : (x.G.n + 1) ^ (2 * d_tab) ≤ (x.G.n + 1) ^ d := Nat.pow_le_pow_right hn1 (by omega)
      calc _ ≤ (2 ^ (x.G.n - x.A.card) + 1) * ((5 * k + 32) ^ d_tab * (x.G.n + 1) ^ d) :=
            Nat.mul_le_mul_left _ ((hL_p d_tab).trans (Nat.mul_le_mul_left _ hp))
        _ = (5 * k + 32) ^ d_tab * B := by dsimp only [B]; ring
    have hpair_enc : (encPair encUnary (encList encBoolKey) (m, tab)).length ≤ 13 * B := by
      rw [length_encPair]; dsimp only
      rw [encUnary_apply, List.length_replicate]
      have h1 : 4 * x.G.n + 9 ≤ 9 * (x.G.n + 1) ^ d := by
        have : x.G.n + 1 ≤ (x.G.n + 1) ^ d := Nat.le_self_pow (by omega) _
        omega
      have h2 : (encList encBoolKey tab).length ≤ 9 * B := by
        calc _ ≤ 2 ^ (x.G.n - x.A.card) * (4 * x.G.n + 9) := htab_enc
          _ ≤ (2 ^ (x.G.n - x.A.card) + 1) * (9 * (x.G.n + 1) ^ d) :=
              Nat.mul_le_mul (Nat.le_succ _) h1
          _ = 9 * B := by dsimp only [B]; ring
      have h3 : 2 * m + 2 ≤ 4 * B := by
        have : x.G.n + 1 ≤ (x.G.n + 1) ^ d := Nat.le_self_pow (by omega) _
        have : (x.G.n + 1) ^ d ≤ B := Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
    have hsf_bd : (tab.length + 1) *
        ((encUnary m).length + listMax (fun row => (encBoolKey row).length) tab + 1) ^ d_f ≤
        16 ^ d_f * B := by
      rw [htab_len, encUnary_apply, List.length_replicate]
      have harg : m + listMax (fun row => (encBoolKey row).length) tab + 1 ≤ 16 * (x.G.n + 1) := by
        omega
      have hp : (m + listMax (fun row => (encBoolKey row).length) tab + 1) ^ d_f ≤
          16 ^ d_f * (x.G.n + 1) ^ d := by
        calc _ ≤ (16 * (x.G.n + 1)) ^ d_f := Nat.pow_le_pow_left harg d_f
          _ = 16 ^ d_f * (x.G.n + 1) ^ d_f := Nat.mul_pow _ _ _
          _ ≤ 16 ^ d_f * (x.G.n + 1) ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega))
      calc (2 ^ (x.G.n - x.A.card) + 1) * _
          ≤ (2 ^ (x.G.n - x.A.card) + 1) * (16 ^ d_f * (x.G.n + 1) ^ d) :=
            Nat.mul_le_mul_left _ hp
        _ = 16 ^ d_f * B := by dsimp only [B]; ring
    have hK_ge : 2 * (5 * k + 32) + (5 * k + 32) ^ d_m + (5 * k + 32) ^ d_tab + 16 ^ d_f + 16 ≤
        K := by
      have h1 : 5 * k + 32 ≤ (5 * k + 32) ^ (d_tab + d_m + 2) := Nat.le_self_pow (by omega) _
      have h2 : (5 * k + 32) ^ d_m ≤ (5 * k + 32) ^ (d_tab + d_m + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (5 * k + 32) ^ d_tab ≤ (5 * k + 32) ^ (d_tab + d_m + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 16 ^ d_f ≤ 16 ^ (d_f + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hP1 : 1 ≤ (5 * k + 32) ^ (d_tab + d_m + 2) := Nat.one_le_pow _ _ (by omega)
      have hP2 : 1 ≤ 16 ^ (d_f + 2) := Nat.one_le_pow _ _ (by omega)
      dsimp only [K]; nlinarith
    have hM : (2 * (5 * k + 32) + (5 * k + 32) ^ d_m + (5 * k + 32) ^ d_tab + 16 ^ d_f + 16) * B ≤
        K * (B + 1) :=
      (Nat.mul_le_mul_right B hK_ge).trans (Nat.mul_le_mul_left K (Nat.le_succ B))
    have hM_exp :
        (2 * (5 * k + 32) + (5 * k + 32) ^ d_m + (5 * k + 32) ^ d_tab + 16 ^ d_f + 16) * B =
        2 * ((5 * k + 32) * B) + (5 * k + 32) ^ d_m * B + (5 * k + 32) ^ d_tab * B +
        16 ^ d_f * B + 16 * B := by ring
    dsimp only [Function.comp_apply, encX, L] at hlen_bd hm_bd htab_bd hpair_enc hsf_bd ⊢
    dsimp only [m, tab, H_ind] at hpair_enc hsf_bd hsum_eq ⊢
    rw [hsum_eq]
    omega

/-- Auxiliary: the `|R| ≤ 2` branch `F_R'` inside `queryForcingFromHits` depends only on
`x : ForcingQueryInput k` and is computable in `O((2 ^ (n - |A|) + 1) * (n + 1) ^ d)`. -/
private def queryFRLe2 (k : ℕ) (x : ForcingQueryInput k) : List (List Bool) :=
  let A_mask := bitsOfFinset x.A
  let R_bits := paletteBits k x.R
  let m := (complVerts x.G.n A_mask).length
  let counts := profileCountsList x.p
  let active := (List.range k).filter fun c => R_bits.getD c false
  if decide (active.length = 0) then
    if decide (bitWeight A_mask = 0) then [List.replicate m false] else []
  else if decide (active.length = 1) then
    let c0 := active.getD 0 0
    (lexBounded m m).flatMap fun bs =>
      if decide (bitWeight bs + bitWeight A_mask = counts.getD c0 0) &&
          isIndepMask x.G (embedMask x.G.n A_mask bs) then [bs] else []
  else if decide (active.length = 2) then
    let c0 := active.getD 0 0
    let c1 := active.getD 1 0
    (lexBounded m m).flatMap fun bs =>
      if twoColorableExactSizes x.G (embedMask x.G.n A_mask bs)
          (counts.getD c0 0) (counts.getD c1 0) then [bs] else []
  else []

private theorem queryFRLe2_bounds (k : ℕ) (x : ForcingQueryInput k) :
    (queryFRLe2 k x).length ≤ 2 ^ (x.G.n - x.A.card) ∧
    ∀ bs ∈ queryFRLe2 k x, bs.length = x.G.n - x.A.card := by
  dsimp only [queryFRLe2]
  set m := (complVerts x.G.n (bitsOfFinset x.A)).length
  have hm_eq : m = x.G.n - x.A.card := by
    dsimp only [m]; rw [length_complVerts, setOfBits_bitsOfFinset]
  have hflt_bd : ∀ (P : List Bool → Bool),
      ((lexBounded m m).flatMap fun bs => if P bs then [bs] else []).length ≤
        2 ^ (x.G.n - x.A.card) ∧
      ∀ bs ∈ (lexBounded m m).flatMap (fun bs => if P bs then [bs] else []),
        bs.length = x.G.n - x.A.card := by
    intro P
    have hgen : ∀ l : List (List Bool), (∀ bs ∈ l, bs.length = m) →
        (l.flatMap fun bs => if P bs then [bs] else []).length ≤ l.length ∧
        ∀ bs ∈ l.flatMap (fun bs => if P bs then [bs] else []), bs.length = m := by
      intro l hl; induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hih := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
        cases P a
        · exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega,
            fun b hb => hih.2 b (by simpa using hb)⟩
        · refine ⟨by simp only [↓reduceIte, List.length_singleton]; omega, fun b hb => ?_⟩
          rcases List.mem_append.mp hb with h | h
          · rw [List.mem_singleton.mp h]; exact hl a (List.mem_cons_self ..)
          · exact hih.2 b h
    have h := hgen (lexBounded m m) fun bs hbs => (mem_lexBounded_iff.mp hbs).1
    rw [length_lexBounded, Nat.sum_range_choose] at h
    exact ⟨hm_eq ▸ h.1, fun bs hbs => (h.2 bs hbs).trans hm_eq⟩
  split_ifs
  · refine ⟨by simp only [List.length_singleton]; exact Nat.one_le_two_pow, fun bs hbs => ?_⟩
    rw [List.mem_singleton.mp hbs, List.length_replicate, hm_eq]
  · exact ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  · exact hflt_bd _
  · exact hflt_bd _
  · exact ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩

private theorem computableInO_queryFRLe2 (k : ℕ) :
    ∃ d, ComputableInO (queryFRLe2 k) (encForcingQueryInput k) (encList encBits)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d) := by
  let encX := encForcingQueryInput k
  have hG := computableInPolyTime_query_G k
  have hC := computableInPolyTime_query_counts k
  have hA := computableInPolyTime_query_A k
  have hR := computableInPolyTime_query_R k
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hm : ComputableInPolyTime
      (fun x : ForcingQueryInput k => (complVerts x.G.n (bitsOfFinset x.A)).length)
      encX encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp
      (computableInPolyTime_complVerts.comp (hn.prod hA))
  have hact : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        (List.range k).filter fun c => (paletteBits k x.R).getD c false)
      encX (encList encUnary) :=
    filterWithInput (const (List.range k))
      ((bitsGetDWithInput (hR.comp (fst _ _)) (snd _ _) false).of_enc_eq fun _ => rfl)
  have hact_len : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length)
      encX encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp hact
  have h0 : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        decide (((List.range k).filter fun c => (paletteBits k x.R).getD c false).length = 0))
      encX encBool :=
    (unary_beq hact_len (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have h1 : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        decide (((List.range k).filter fun c => (paletteBits k x.R).getD c false).length = 1))
      encX encBool :=
    (unary_beq hact_len (const 1)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have h2 : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        decide (((List.range k).filter fun c => (paletteBits k x.R).getD c false).length = 2))
      encX encBool :=
    (unary_beq hact_len (const 2)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have hbr0 : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        if decide (bitWeight (bitsOfFinset x.A) = 0) then
          [List.replicate (complVerts x.G.n (bitsOfFinset x.A)).length false]
        else []) encX (encList encBits) :=
    ((unary_beq (computableInPolyTime_bitWeight.comp hA) (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))).ite'
      (((bitsReplicate false).comp hm).cons' (const [])) (const [])
  obtain ⟨d_lex, hlex⟩ := computableInO_lexBounded
  obtain ⟨d_mm, _, hmm_deg⟩ := (hm.prod hm).exists_degree
  have hlex_x := hlex.comp hmm_deg.inO
  -- Branch 1 callback
  have hcb1 : ComputableInPolyTime
      (fun q : ForcingQueryInput k × List Bool =>
        let active := (List.range k).filter fun c => (paletteBits k q.1.R).getD c false
        let c0 := active.getD 0 0
        if decide (bitWeight q.2 + bitWeight (bitsOfFinset q.1.A) =
            (profileCountsList q.1.p).getD c0 0) &&
            isIndepMask q.1.G (embedMask q.1.G.n (bitsOfFinset q.1.A) q.2) then [q.2] else [])
      (encPair encX encBits) (encList encBits) := by
    let encQ := encPair encX encBits
    have hxq : ComputableInPolyTime (fun q : ForcingQueryInput k × List Bool => q.1) encQ encX :=
      fst _ _
    have hbsq : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool => q.2) encQ encBits :=
      snd _ _
    have hGq := hG.comp hxq
    have hnq := hn.comp hxq
    have hAq := hA.comp hxq
    have hCq := hC.comp hxq
    have hc0 : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool =>
          ((List.range k).filter fun c => (paletteBits k q.1.R).getD c false).getD 0 0)
        encQ encUnary :=
      (listGetD (encA := encUnary) 0).comp ((hact.comp hxq).prod (const 0))
    have hcnt0 : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool =>
          (profileCountsList q.1.p).getD
            (((List.range k).filter fun c => (paletteBits k q.1.R).getD c false).getD 0 0) 0)
        encQ encUnary :=
      (listGetD (encA := encUnary) 0).comp (hCq.prod hc0)
    have hsum_eq : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool =>
          decide (bitWeight q.2 + bitWeight (bitsOfFinset q.1.A) =
            (profileCountsList q.1.p).getD
              (((List.range k).filter fun c => (paletteBits k q.1.R).getD c false).getD 0 0) 0))
        encQ encBool :=
      (unary_beq (unary_add' (computableInPolyTime_bitWeight.comp hbsq)
        (computableInPolyTime_bitWeight.comp hAq)) hcnt0).of_enc_eq fun _ =>
          congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
    have hemb := computableInPolyTime_embedMask.comp ((hnq.prod hAq).prod hbsq)
    have hind := computableInPolyTime_isIndepMask.comp (hGq.prod hemb)
    exact ((bool_and' hsum_eq hind).ite' (hbsq.cons' (const [])) (const [])).of_enc_eq fun _ => rfl
  -- Branch 2 callback
  have hcb2 : ComputableInPolyTime
      (fun q : ForcingQueryInput k × List Bool =>
        let active := (List.range k).filter fun c => (paletteBits k q.1.R).getD c false
        let c0 := active.getD 0 0
        let c1 := active.getD 1 0
        if twoColorableExactSizes q.1.G (embedMask q.1.G.n (bitsOfFinset q.1.A) q.2)
            ((profileCountsList q.1.p).getD c0 0) ((profileCountsList q.1.p).getD c1 0) then [q.2]
        else [])
      (encPair encX encBits) (encList encBits) := by
    let encQ := encPair encX encBits
    have hxq : ComputableInPolyTime (fun q : ForcingQueryInput k × List Bool => q.1) encQ encX :=
      fst _ _
    have hbsq : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool => q.2) encQ encBits :=
      snd _ _
    have hGq := hG.comp hxq
    have hnq := hn.comp hxq
    have hAq := hA.comp hxq
    have hCq := hC.comp hxq
    have hc0 : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool =>
          ((List.range k).filter fun c => (paletteBits k q.1.R).getD c false).getD 0 0)
        encQ encUnary :=
      (listGetD (encA := encUnary) 0).comp ((hact.comp hxq).prod (const 0))
    have hc1 : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool =>
          ((List.range k).filter fun c => (paletteBits k q.1.R).getD c false).getD 1 0)
        encQ encUnary :=
      (listGetD (encA := encUnary) 0).comp ((hact.comp hxq).prod (const 1))
    have hcnt0 : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool =>
          (profileCountsList q.1.p).getD
            (((List.range k).filter fun c => (paletteBits k q.1.R).getD c false).getD 0 0) 0)
        encQ encUnary := (listGetD (encA := encUnary) 0).comp (hCq.prod hc0)
    have hcnt1 : ComputableInPolyTime
        (fun q : ForcingQueryInput k × List Bool =>
          (profileCountsList q.1.p).getD
            (((List.range k).filter fun c => (paletteBits k q.1.R).getD c false).getD 1 0) 0)
        encQ encUnary := (listGetD (encA := encUnary) 0).comp (hCq.prod hc1)
    have hemb := computableInPolyTime_embedMask.comp ((hnq.prod hAq).prod hbsq)
    have h2c := computableInPolyTime_twoColorableExactSizes.comp
      ((hGq.prod hemb).prod (hcnt0.prod hcnt1))
    exact (h2c.ite' (hbsq.cons' (const [])) (const [])).of_enc_eq fun _ => rfl
  obtain ⟨d_f1, hf1⟩ := computableInO_streamFlatMap hcb1
  obtain ⟨d_f2, hf2⟩ := computableInO_streamFlatMap hcb2
  have hbr1_raw := hf1.comp ((ComputableInO.id' (encMid := encX)).prod hlex_x)
  have hbr2_raw := hf2.comp ((ComputableInO.id' (encMid := encX)).prod hlex_x)
  obtain ⟨d_0, _, h0_deg⟩ := h0.exists_degree
  obtain ⟨d_1, _, h1_deg⟩ := h1.exists_degree
  obtain ⟨d_2, _, h2_deg⟩ := h2.exists_degree
  obtain ⟨d_b0, _, hb0_deg⟩ := hbr0.exists_degree
  let d := max 4 (max (max (2 * d_0 + 2) (2 * d_1 + 2))
    (max (max (2 * d_2 + 2) (2 * d_b0 + 2))
      (max (2 * d_mm + 2) (max (d_lex + 2) (max (2 * d_f1 + 2) (2 * d_f2 + 2))))))
  let K_b := (5 * k + 36) ^ (d_mm + d_lex + d_f1 + d_f2 + 2) * 32 + 64
  have hbranch_mono : ∀ (df : ℕ) (h_le : 2 * df + 2 ≤ d) (h_df : df ≤ d_f1 + d_f2),
      ∀ x : ForcingQueryInput k,
        let m := (complVerts x.G.n (bitsOfFinset x.A)).length
        let B := (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d
        (encX x).length + (((encX x).length + 1) ^ d_mm +
          (∑ i ∈ Finset.range (m + 1), m.choose i) * (m + m + 1) ^ d_lex) +
        ((encPair encX (encList encBits) (x, lexBounded m m)).length +
          ((lexBounded m m).length + 1) *
            ((encX x).length + listMax (fun bs => (encBits bs).length) (lexBounded m m) + 1) ^ df) ≤
        K_b * (B + 1) := by
    intro df h_le h_df x m B
    have hm_eq : m = x.G.n - x.A.card := by
      dsimp only [m]; rw [length_complVerts, setOfBits_bitsOfFinset]
    have hm_le : m ≤ x.G.n := by omega
    have hsum : ∑ i ∈ Finset.range (m + 1), m.choose i = 2 ^ (x.G.n - x.A.card) := by
      rw [Nat.sum_range_choose, hm_eq]
    have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
    have hLx := length_encForcingQueryInput_poly k x
    have hL_p : ∀ q, ((encX x).length + 1) ^ q ≤ (5 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) :=
      fun q => by
        calc _ ≤ ((5 * k + 32) * (x.G.n + 1) ^ 2) ^ q := Nat.pow_le_pow_left hLx q
          _ = (5 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
    have hlen_bd : (encX x).length ≤ (5 * k + 32) * B :=
      (Nat.le_succ _).trans (hLx.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hn1 (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega)))))
    have hmm_bd : ((encX x).length + 1) ^ d_mm ≤ (5 * k + 32) ^ d_mm * B :=
      ((hL_p d_mm).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega)))).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    have hlex_bd : 2 ^ (x.G.n - x.A.card) * (m + m + 1) ^ d_lex ≤ 2 ^ d_lex * B := by
      have hp : (m + m + 1) ^ d_lex ≤ 2 ^ d_lex * (x.G.n + 1) ^ d := by
        calc _ ≤ (2 * (x.G.n + 1)) ^ d_lex := Nat.pow_le_pow_left (by omega) d_lex
          _ = 2 ^ d_lex * (x.G.n + 1) ^ d_lex := Nat.mul_pow _ _ _
          _ ≤ 2 ^ d_lex * (x.G.n + 1) ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega))
      calc _ ≤ (2 ^ (x.G.n - x.A.card) + 1) * (2 ^ d_lex * (x.G.n + 1) ^ d) :=
            Nat.mul_le_mul (Nat.le_succ _) hp
        _ = 2 ^ d_lex * B := by dsimp only [B]; ring
    have hlex_enc : (encList encBits (lexBounded m m)).length ≤ 3 * B := by
      have h1 := length_encList_le encBits (lexBounded m m) (b := m) fun bs hbs => by
        rw [encBits_apply, (mem_lexBounded_iff.mp hbs).1]
      rw [length_lexBounded, hsum] at h1
      have h2 : 2 * m + 1 ≤ 3 * (x.G.n + 1) ^ d := by
        have : x.G.n + 1 ≤ (x.G.n + 1) ^ d := Nat.le_self_pow (by omega) _
        omega
      calc _ ≤ 2 ^ (x.G.n - x.A.card) * (2 * m + 1) := h1
        _ ≤ (2 ^ (x.G.n - x.A.card) + 1) * (3 * (x.G.n + 1) ^ d) :=
            Nat.mul_le_mul (Nat.le_succ _) h2
        _ = 3 * B := by dsimp only [B]; ring
    have hpair_bd : (encPair encX (encList encBits) (x, lexBounded m m)).length ≤
        (10 * k + 68) * B := by
      rw [length_encPair]; dsimp only
      have hdist : (10 * k + 68) * B = 2 * ((5 * k + 32) * B) + 4 * B := by ring
      omega
    have hlm : listMax (fun bs => (encBits bs).length) (lexBounded m m) ≤ m :=
      listMax_le fun bs hbs => by rw [encBits_apply, (mem_lexBounded_iff.mp hbs).1]
    have harg : (encX x).length + listMax (fun bs => (encBits bs).length) (lexBounded m m) + 1 ≤
        (5 * k + 36) * (x.G.n + 1) ^ 2 := by
      have hsq : x.G.n + 1 ≤ (x.G.n + 1) ^ 2 := Nat.le_self_pow (by decide) _
      have hdist : (5 * k + 36) * (x.G.n + 1) ^ 2 =
          (5 * k + 32) * (x.G.n + 1) ^ 2 + 4 * (x.G.n + 1) ^ 2 := by ring
      dsimp only [encX]; omega
    have hsf_bd : ((lexBounded m m).length + 1) *
        ((encX x).length + listMax (fun bs => (encBits bs).length) (lexBounded m m) + 1) ^ df ≤
        (5 * k + 36) ^ df * B := by
      rw [length_lexBounded, hsum]
      have hp : ((encX x).length + listMax (fun bs => (encBits bs).length) (lexBounded m m) + 1) ^
          df ≤ (5 * k + 36) ^ df * (x.G.n + 1) ^ d := by
        calc _ ≤ ((5 * k + 36) * (x.G.n + 1) ^ 2) ^ df := Nat.pow_le_pow_left harg df
          _ = (5 * k + 36) ^ df * (x.G.n + 1) ^ (2 * df) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (5 * k + 36) ^ df * (x.G.n + 1) ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega))
      calc _ ≤ (2 ^ (x.G.n - x.A.card) + 1) * ((5 * k + 36) ^ df * (x.G.n + 1) ^ d) :=
            Nat.mul_le_mul_left _ hp
        _ = (5 * k + 36) ^ df * B := by dsimp only [B]; ring
    have hP : (5 * k + 32) + (5 * k + 32) ^ d_mm + 2 ^ d_lex + (10 * k + 68) +
        (5 * k + 36) ^ df ≤ K_b := by
      have h1 : 5 * k + 32 ≤ (5 * k + 36) ^ (d_mm + d_lex + d_f1 + d_f2 + 2) :=
        (by omega : 5 * k + 32 ≤ 5 * k + 36).trans (Nat.le_self_pow (by omega) _)
      have h2 : (5 * k + 32) ^ d_mm ≤ (5 * k + 36) ^ (d_mm + d_lex + d_f1 + d_f2 + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : 2 ^ d_lex ≤ (5 * k + 36) ^ (d_mm + d_lex + d_f1 + d_f2 + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h4 : (5 * k + 36) ^ df ≤ (5 * k + 36) ^ (d_mm + d_lex + d_f1 + d_f2 + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : 10 * k + 68 ≤ 2 * (5 * k + 36) ^ (d_mm + d_lex + d_f1 + d_f2 + 2) := by
        have := Nat.le_self_pow (by omega : d_mm + d_lex + d_f1 + d_f2 + 2 ≠ 0) (5 * k + 36)
        omega
      dsimp only [K_b]; omega
    have hM : ((5 * k + 32) + (5 * k + 32) ^ d_mm + 2 ^ d_lex + (10 * k + 68) +
        (5 * k + 36) ^ df) * B ≤ K_b * (B + 1) :=
      (Nat.mul_le_mul_right B hP).trans (Nat.mul_le_mul_left K_b (Nat.le_succ B))
    have hM_exp : ((5 * k + 32) + (5 * k + 32) ^ d_mm + 2 ^ d_lex + (10 * k + 68) +
        (5 * k + 36) ^ df) * B =
        (5 * k + 32) * B + (5 * k + 32) ^ d_mm * B + 2 ^ d_lex * B +
        (10 * k + 68) * B + (5 * k + 36) ^ df * B := by ring
    rw [hsum]; omega
  have hbr1_m : ComputableInO _ encX (encList encBits)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d) :=
    hbr1_raw.mono K_b
      (fun x => by
        dsimp only [Function.comp_apply]; exact hbranch_mono d_f1 (by omega) (by omega) x)
      (fun x => by
        dsimp only [Function.comp_apply]; exact hbranch_mono d_f1 (by omega) (by omega) x)
  have hbr2_m : ComputableInO _ encX (encList encBits)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d) :=
    hbr2_raw.mono K_b
      (fun x => by
        dsimp only [Function.comp_apply]; exact hbranch_mono d_f2 (by omega) (by omega) x)
      (fun x => by
        dsimp only [Function.comp_apply]; exact hbranch_mono d_f2 (by omega) (by omega) x)
  have hnil := ComputableInO.const (α := ForcingQueryInput k) (encIn := encX)
    (encMid := encList encBits) ([] : List (List Bool))
  have hite2 := ComputableInO.ite h2_deg.inO hbr2_m hnil
  have hite1 := ComputableInO.ite h1_deg.inO hbr1_m hite2
  have hite0 := (ComputableInO.ite h0_deg.inO hb0_deg.inO hite1).of_enc_eq fun x =>
    congrArg (encList encBits) (by dsimp only [queryFRLe2, Function.comp_apply])
  let K_tot := (5 * k + 32) ^ (d_0 + d_1 + d_2 + d_b0 + 2) * 8 + 32
  have hfin_bd : ∀ x : ForcingQueryInput k,
      let B := (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d
      ((encX x).length + 1) ^ d_0 +
        (if decide (((List.range k).filter fun c =>
            (paletteBits k x.R).getD c false).length = 0) = true then
          ((encX x).length + 1) ^ d_b0
        else
          ((encX x).length + 1) ^ d_1 +
            if decide (((List.range k).filter fun c =>
                (paletteBits k x.R).getD c false).length = 1) = true then B
            else
              ((encX x).length + 1) ^ d_2 +
                if decide (((List.range k).filter fun c =>
                    (paletteBits k x.R).getD c false).length = 2) = true then B
                else (encX x).length) ≤ K_tot * (B + 1) := by
    intro x B
    have h2p : 1 ≤ 2 ^ (x.G.n - x.A.card) := Nat.one_le_two_pow
    have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
    have hLx := length_encForcingQueryInput_poly k x
    have hdeg : ∀ q, 2 * q + 2 ≤ d → q ≤ d_0 + d_1 + d_2 + d_b0 + 2 →
        ((encX x).length + 1) ^ q ≤ (5 * k + 32) ^ (d_0 + d_1 + d_2 + d_b0 + 2) * B := by
      intro q hqd hqs
      have h1 : ((encX x).length + 1) ^ q ≤ (5 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) := by
        calc _ ≤ ((5 * k + 32) * (x.G.n + 1) ^ 2) ^ q := Nat.pow_le_pow_left hLx q
          _ = (5 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
      exact (h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hqs)
        (Nat.pow_le_pow_right hn1 (by omega)))).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    have ha0 := hdeg d_0 (by omega) (by omega)
    have ha1 := hdeg d_1 (by omega) (by omega)
    have ha2 := hdeg d_2 (by omega) (by omega)
    have hab0 := hdeg d_b0 (by omega) (by omega)
    have hxe : (encX x).length ≤ (5 * k + 32) ^ (d_0 + d_1 + d_2 + d_b0 + 2) * B := by
      have h1 := hdeg 1 (by omega) (by omega)
      rw [pow_one] at h1; omega
    have hK : 4 * ((5 * k + 32) ^ (d_0 + d_1 + d_2 + d_b0 + 2) * B) + 4 * B ≤ K_tot * (B + 1) := by
      have h1 : 4 * (5 * k + 32) ^ (d_0 + d_1 + d_2 + d_b0 + 2) + 4 ≤ K_tot := by
        dsimp only [K_tot]; omega
      calc _ = (4 * (5 * k + 32) ^ (d_0 + d_1 + d_2 + d_b0 + 2) + 4) * B := by ring
        _ ≤ K_tot * B := Nat.mul_le_mul_right B h1
        _ ≤ K_tot * (B + 1) := Nat.mul_le_mul_left K_tot (Nat.le_succ B)
    split_ifs <;> omega
  exact ⟨d, hite0.mono K_tot hfin_bd hfin_bd⟩

private theorem if_le2_branch_eq {α : Type*} (n : ℕ) (a b c d e : α) :
    (if decide (n ≤ 2) = true then
      if decide (n = 0) = true then a
      else if decide (n = 1) = true then b
      else if decide (n = 2) = true then c else d
    else e) =
    (if decide (n = 0) = true then a
    else if decide (n = 1) = true then b
    else if decide (n = 2) = true then c else e) := by
  rcases n with _ | _ | _ | n <;> simp

/-- Multi-tape TM complexity of `queryForcingFromHits`: given `(x, hits)`, decides constrained
profile colorability in time and space
`O((2 ^ (n - |A|) + |hits| + 1) * (n + maxLen(hits) + 1) ^ d)`.
In particular, when `|hits| ≤ 2 ^ (n - |A|)` and every entry of `hits` has width `≤ n` (as for
`ramLookupHits` or `[]`), this is literal `O*(2 ^ (n - |A|))`. -/
theorem computableInO_queryForcingFromHits (k : ℕ) :
    ∃ d, ComputableInO
      (fun p : ForcingQueryInput k × List (List Bool) => queryForcingFromHits k p.1 p.2)
      (encPair (encForcingQueryInput k) (encList encBits)) encBool
      (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) *
        (p.1.G.n + listMax List.length p.2 + 1) ^ d)
      (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) *
        (p.1.G.n + listMax List.length p.2 + 1) ^ d) := by
  let encX := encForcingQueryInput k
  let encP := encPair encX (encList encBits)
  have hG := computableInPolyTime_query_G k
  have hA := computableInPolyTime_query_A k
  have hR := computableInPolyTime_query_R k
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hm : ComputableInPolyTime
      (fun x : ForcingQueryInput k => (complVerts x.G.n (bitsOfFinset x.A)).length)
      encX encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp
      (computableInPolyTime_complVerts.comp (hn.prod hA))
  have hle2_x : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        decide (((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≤ 2))
      encX encBool :=
    unary_le' ((ComputableInPolyTime.length (enc := encUnary)).comp
      (filterWithInput (const (List.range k))
        ((bitsGetDWithInput (hR.comp (fst _ _)) (snd _ _) false).of_enc_eq fun _ => rfl)))
      (const 2)
  obtain ⟨d_rc, hrc⟩ := computableInO_queryFRcCompl k
  obtain ⟨d_le2, hle2⟩ := computableInO_queryFRLe2 k
  obtain ⟨d_c, _, hc_deg⟩ := hle2_x.exists_degree
  obtain ⟨d_m, _, hm_deg⟩ := hm.exists_degree
  obtain ⟨d_mm, _, hmm_deg⟩ := (hm.prod hm).exists_degree
  obtain ⟨d_al, hal⟩ := computableInO_alignFamilies
  have hflt_cb : ComputableInPolyTime
      (fun q : ℕ × List Bool => if decide (q.2.length = q.1) then [q.2] else [])
      (encPair encUnary encBits) (encList encBits) :=
    ((unary_beq ((ComputableInPolyTime.length (enc := encBool)).comp
      (bitsToList.comp (snd encUnary encBits))) (fst encUnary encBits)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))).ite'
      ((snd encUnary encBits).cons' (const [])) (const [])
  obtain ⟨d_flt, hflt⟩ := computableInO_streamFlatMap hflt_cb
  have hcond_p := hc_deg.inO.comp (ComputableInO.fst encX (encList encBits))
  have hFRle2_p := hle2.comp (ComputableInO.fst encX (encList encBits))
  have hhits_flt := hflt.comp ((hm_deg.inO.comp (ComputableInO.fst encX (encList encBits))).prod
    (ComputableInO.snd encX (encList encBits)))
  have hFR'_p := ComputableInO.ite hcond_p hFRle2_p hhits_flt
  have hFRc_p := hrc.comp (ComputableInO.fst encX (encList encBits))
  have hmm_p := hmm_deg.inO.comp (ComputableInO.fst encX (encList encBits))
  have halign_p := hal.comp (hmm_p.prod (hFR'_p.prod hFRc_p))
  have hmap_cb : ComputableInPolyTime
      (fun q : Unit × TaggedKey => q.2.2.1 && q.2.2.2)
      (encPair encUnit encTaggedKey) encBool :=
    (bool_and' ((fst _ _).comp ((snd _ _).comp (snd _ _)))
      ((snd _ _).comp ((snd _ _).comp (snd _ _)))).of_enc_eq fun _ => rfl
  obtain ⟨d_mp, hmp⟩ := computableInO_streamMap hmap_cb
  have hmapped := hmp.comp ((ComputableInO.const (encIn := encP) (encMid := encUnit) ()).prod
    halign_p)
  have hfinal : ComputableInO
      (fun p : ForcingQueryInput k × List (List Bool) => queryForcingFromHits k p.1 p.2)
      encP encBool _ _ :=
    (computableInO_listBoolAny.comp hmapped).of_enc_eq fun p => congrArg encBool (by
      dsimp only [Function.comp_apply]
      rw [queryForcingFromHits_eq]
      dsimp only [queryFRcCompl, queryFRLe2]
      rw [if_le2_branch_eq])
  let d := max (max (2 * d_c + 2) (max (2 * d_m + 2) (2 * d_mm + 2)))
    (max (max d_rc d_le2) (max (d_flt + 2) (max (d_al + 2) (d_mp + 2))))
  let K := (5 * k + 40) ^ (d_c + d_m + d_mm + d_flt + d_al + d_mp + 2) * 128 + 256
  have hbd_both : ∀ p : ForcingQueryInput k × List (List Bool),
      let m := (complVerts p.1.G.n (bitsOfFinset p.1.A)).length
      let S := 2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1
      let W := p.1.G.n + listMax List.length p.2 + 1
      let B := S * W ^ d
      let F_R' := if decide (((List.range k).filter fun c =>
            (paletteBits k p.1.R).getD c false).length ≤ 2) = true
          then queryFRLe2 k p.1
          else p.2.flatMap fun bs => if decide (bs.length = m) then [bs] else []
      let F_Rc := queryFRcCompl k p.1
      let aligned := alignFamilies m m F_R' F_Rc
      (encP p).length ≤ (10 * k + 72) * B ∧
      ((encX p.1).length + 1) ^ d_c ≤ (5 * k + 32) ^ d_c * B ∧
      ((encX p.1).length + 1) ^ d_m ≤ (5 * k + 32) ^ d_m * B ∧
      ((encX p.1).length + 1) ^ d_mm ≤ (5 * k + 32) ^ d_mm * B ∧
      (encPair encUnary (encList encBits) (m, p.2)).length ≤ 6 * B ∧
      (p.2.length + 1) *
        ((encUnary m).length + listMax (fun bs => (encBits bs).length) p.2 + 1) ^ d_flt ≤
        2 ^ d_flt * B ∧
      (2 ^ (p.1.G.n - p.1.A.card) + 1) * (p.1.G.n + 1) ^ d_le2 ≤ B ∧
      (2 ^ (p.1.G.n - p.1.A.card) + 1) * (p.1.G.n + 1) ^ d_rc ≤ B ∧
      (encPair (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits))
        ((m, m), (F_R', F_Rc))).length ≤ 20 * B ∧
      ((∑ i ∈ Finset.range (m + 1), m.choose i) + F_R'.length + F_Rc.length + 1) *
        (m + m + listMax List.length F_R' + listMax List.length F_Rc + 1) ^ d_al ≤
        3 * 5 ^ d_al * B ∧
      (encPair encUnit (encList encTaggedKey) ((), aligned)).length ≤ 16 * B ∧
      (aligned.length + 1) *
        ((encUnit ()).length + listMax (fun r => (encTaggedKey r).length) aligned + 1) ^ d_mp ≤
        6 ^ d_mp * B ∧
      (encList encBool (aligned.map fun r => r.2.1 && r.2.2)).length ≤ 4 * B := by
    intro p m S W B F_R' F_Rc aligned
    have hm_eq : m = p.1.G.n - p.1.A.card := by
      dsimp only [m]; rw [length_complVerts, setOfBits_bitsOfFinset]
    have hm_le : m ≤ p.1.G.n := by omega
    have h2p : 1 ≤ 2 ^ (p.1.G.n - p.1.A.card) := Nat.one_le_two_pow
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hW1 : 1 ≤ W := by dsimp only [W]; omega
    have h1B : 1 ≤ B := Nat.mul_pos hS1 (Nat.one_le_pow _ _ hW1)
    have hLx := length_encForcingQueryInput_poly k p.1
    have hL_p : ∀ q, ((encX p.1).length + 1) ^ q ≤ (5 * k + 32) ^ q * W ^ (2 * q) := fun q => by
      have h1 : (encX p.1).length + 1 ≤ (5 * k + 32) * W ^ 2 :=
        hLx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [W]; omega) 2))
      calc _ ≤ ((5 * k + 32) * W ^ 2) ^ q := Nat.pow_le_pow_left h1 q
        _ = (5 * k + 32) ^ q * W ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
    have hx_bd : (encX p.1).length ≤ (5 * k + 32) * B :=
      (Nat.le_succ _).trans (hLx.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) 2).trans
          ((Nat.pow_le_pow_right hW1 (by omega)).trans (Nat.le_mul_of_pos_left _ hS1)))))
    have hp2_enc : (encList encBits p.2).length ≤ 3 * B := by
      have h1 := length_encList_le encBits p.2 (b := listMax List.length p.2) fun bs hbs => by
        rw [encBits_apply]; exact le_listMax hbs
      have h2 : 2 * listMax List.length p.2 + 1 ≤ 3 * W ^ d := by
        have : W ≤ W ^ d := Nat.le_self_pow (by omega) W
        dsimp only [W] at this ⊢; omega
      calc _ ≤ p.2.length * (2 * listMax List.length p.2 + 1) := h1
        _ ≤ S * (3 * W ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) h2
        _ = 3 * B := by dsimp only [B]; ring
    have hP_bd : (encP p).length ≤ (10 * k + 72) * B := by
      dsimp only [encP]; rw [length_encPair]
      have hdist : (10 * k + 72) * B = 2 * ((5 * k + 32) * B) + 8 * B := by ring
      omega
    have hmB : m ≤ B :=
      (by dsimp only [W]; omega : m ≤ W).trans
        ((Nat.le_self_pow (by omega) W).trans (Nat.le_mul_of_pos_left _ hS1))
    have hmp2_enc : (encPair encUnary (encList encBits) (m, p.2)).length ≤ 6 * B := by
      rw [length_encPair]; dsimp only
      rw [encUnary_apply, List.length_replicate]
      omega
    have hflt_bd : (p.2.length + 1) *
        ((encUnary m).length + listMax (fun bs => (encBits bs).length) p.2 + 1) ^ d_flt ≤
        2 ^ d_flt * B := by
      rw [encUnary_apply, List.length_replicate]
      have hlm_eq : listMax (fun bs => (encBits bs).length) p.2 = listMax List.length p.2 :=
        congrArg (fun f => listMax f p.2) (funext fun bs => by rw [encBits_apply])
      rw [hlm_eq]
      have harg : m + listMax List.length p.2 + 1 ≤ 2 * W := by dsimp only [W]; omega
      have hp : (m + listMax List.length p.2 + 1) ^ d_flt ≤ 2 ^ d_flt * W ^ d := by
        calc _ ≤ (2 * W) ^ d_flt := Nat.pow_le_pow_left harg d_flt
          _ = 2 ^ d_flt * W ^ d_flt := Nat.mul_pow _ _ _
          _ ≤ 2 ^ d_flt * W ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      calc _ ≤ S * (2 ^ d_flt * W ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) hp
        _ = 2 ^ d_flt * B := by dsimp only [B]; ring
    have hflt_props : ∀ l : List (List Bool),
        (l.flatMap fun bs => if decide (bs.length = m) then [bs] else []).length ≤ l.length ∧
        ∀ bs ∈ l.flatMap (fun bs => if decide (bs.length = m) then [bs] else []),
          bs.length = m := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        split_ifs with hlen
        · refine ⟨by simp only [List.length_singleton]; omega, fun bs hbs => ?_⟩
          rcases List.mem_append.mp hbs with h | h
          · rw [List.mem_singleton.mp h]; exact decide_eq_true_eq.mp hlen
          · exact ih.2 bs h
        · exact ⟨by simp only [List.length_nil]; omega, fun bs hbs => ih.2 bs (by simpa using hbs)⟩
    obtain ⟨hFRc_len, hFRc_w⟩ := queryFRcCompl_bounds k p.1
    obtain ⟨hFLe2_len, hFLe2_w⟩ := queryFRLe2_bounds k p.1
    obtain ⟨hflt_len, hflt_w⟩ := hflt_props p.2
    have hFR'_len : F_R'.length ≤ S := by
      dsimp only [F_R', S]; split_ifs <;> omega
    have hFR'_w : ∀ bs ∈ F_R', bs.length = m := by
      intro bs hbs; dsimp only [F_R'] at hbs; split_ifs at hbs
      · rw [hFLe2_w bs hbs, hm_eq]
      · exact hflt_w bs hbs
    have hFR'_lm : listMax List.length F_R' ≤ W :=
      listMax_le fun bs hbs => by rw [hFR'_w bs hbs]; dsimp only [W]; omega
    have hFRc_lm : listMax List.length F_Rc ≤ W :=
      listMax_le fun bs hbs => by rw [hFRc_w bs hbs]; dsimp only [W]; omega
    have hFR'_enc : (encList encBits F_R').length ≤ 3 * B := by
      have h1 := length_encList_le encBits F_R' (b := W) fun bs hbs => by
        rw [encBits_apply]; exact (le_listMax hbs).trans hFR'_lm
      have h2 : 2 * W + 1 ≤ 3 * W ^ d := by
        have : W ≤ W ^ d := Nat.le_self_pow (by omega) W; omega
      calc _ ≤ F_R'.length * (2 * W + 1) := h1
        _ ≤ S * (3 * W ^ d) := Nat.mul_le_mul hFR'_len h2
        _ = 3 * B := by dsimp only [B]; ring
    have hFRc_enc : (encList encBits F_Rc).length ≤ 3 * B := by
      have h1 := length_encList_le encBits F_Rc (b := W) fun bs hbs => by
        rw [encBits_apply]; exact (le_listMax hbs).trans hFRc_lm
      have h2 : 2 * W + 1 ≤ 3 * W ^ d := by
        have : W ≤ W ^ d := Nat.le_self_pow (by omega) W; omega
      calc _ ≤ F_Rc.length * (2 * W + 1) := h1
        _ ≤ S * (3 * W ^ d) := Nat.mul_le_mul (by dsimp only [S, F_Rc]; omega) h2
        _ = 3 * B := by dsimp only [B]; ring
    have hpair_al :
        (encPair (encPair encUnary encUnary) (encPair (encList encBits) (encList encBits))
          ((m, m), (F_R', F_Rc))).length ≤ 20 * B := by
      rw [length_encPair, length_encPair, length_encPair]; dsimp only
      rw [encUnary_apply, List.length_replicate]
      omega
    have hal_bd : ((∑ i ∈ Finset.range (m + 1), m.choose i) + F_R'.length + F_Rc.length + 1) *
        (m + m + listMax List.length F_R' + listMax List.length F_Rc + 1) ^ d_al ≤
        3 * 5 ^ d_al * B := by
      rw [Nat.sum_range_choose]
      have hS3 : 2 ^ m + F_R'.length + F_Rc.length + 1 ≤ 3 * S := by
        rw [hm_eq]; dsimp only [S, F_Rc]; omega
      have hW5 : m + m + listMax List.length F_R' + listMax List.length F_Rc + 1 ≤ 5 * W := by
        dsimp only [W] at hFR'_lm hFRc_lm ⊢; omega
      have hp : (m + m + listMax List.length F_R' + listMax List.length F_Rc + 1) ^ d_al ≤
          5 ^ d_al * W ^ d := by
        calc _ ≤ (5 * W) ^ d_al := Nat.pow_le_pow_left hW5 d_al
          _ = 5 ^ d_al * W ^ d_al := Nat.mul_pow _ _ _
          _ ≤ 5 ^ d_al * W ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      calc _ ≤ (3 * S) * (5 ^ d_al * W ^ d) := Nat.mul_le_mul hS3 hp
        _ = 3 * 5 ^ d_al * B := by dsimp only [B]; ring
    have hbw_le : ∀ bs : List Bool, bitWeight bs ≤ bs.length := fun bs => by
      rw [bitWeight_eq_card_setOfBits rfl]
      simpa using (Finset.card_le_univ (setOfBits bs.length bs))
    have hal_eq : aligned = (lexBounded m m).map fun bs =>
        (bs, (decide (bs ∈ F_R'), decide (bs ∈ F_Rc))) :=
      alignFamilies_eq
        (fun bs hbs => ⟨hFR'_w bs hbs, hFR'_w bs hbs ▸ hbw_le bs⟩)
        (fun bs hbs => ⟨(hFRc_w bs hbs).trans hm_eq.symm,
          ((hFRc_w bs hbs).trans hm_eq.symm) ▸ hbw_le bs⟩)
    have hal_len : aligned.length = 2 ^ (p.1.G.n - p.1.A.card) := by
      rw [hal_eq, List.length_map, length_lexBounded, Nat.sum_range_choose, hm_eq]
    have hal_row : ∀ r ∈ aligned, (encTaggedKey r).length ≤ 2 * m + 5 := by
      intro r hr; rw [hal_eq, List.mem_map] at hr
      rcases hr with ⟨w, hw, rfl⟩
      rw [length_encTaggedKey]; dsimp only
      rw [(mem_lexBounded_iff.mp hw).1]
    have hal_lm : listMax (fun r => (encTaggedKey r).length) aligned ≤ 2 * m + 5 :=
      listMax_le hal_row
    have hal_enc : (encPair encUnit (encList encTaggedKey) ((), aligned)).length ≤ 16 * B := by
      rw [length_encPair]; dsimp only
      rw [encUnit_apply, List.length_nil]
      have h1 := length_encList_le encTaggedKey aligned hal_row
      rw [hal_len] at h1
      have h2 : 2 * (2 * m + 5) + 1 ≤ 15 * W ^ d := by
        have hWd : W ≤ W ^ d := Nat.le_self_pow (by omega) W
        have hmW : m + 1 ≤ W := by dsimp only [W]; omega
        omega
      have h3 : (encList encTaggedKey aligned).length ≤ 15 * B := by
        calc _ ≤ 2 ^ (p.1.G.n - p.1.A.card) * (2 * (2 * m + 5) + 1) := h1
          _ ≤ S * (15 * W ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) h2
          _ = 15 * B := by dsimp only [B]; ring
      omega
    have hmp_bd : (aligned.length + 1) *
        ((encUnit ()).length + listMax (fun r => (encTaggedKey r).length) aligned + 1) ^ d_mp ≤
        6 ^ d_mp * B := by
      rw [hal_len, encUnit_apply, List.length_nil, zero_add]
      have harg : listMax (fun r => (encTaggedKey r).length) aligned + 1 ≤ 6 * W := by
        have : 2 * m + 6 ≤ 6 * W := by dsimp only [W]; omega
        omega
      have hp : (listMax (fun r => (encTaggedKey r).length) aligned + 1) ^ d_mp ≤
          6 ^ d_mp * W ^ d := by
        calc _ ≤ (6 * W) ^ d_mp := Nat.pow_le_pow_left harg d_mp
          _ = 6 ^ d_mp * W ^ d_mp := Nat.mul_pow _ _ _
          _ ≤ 6 ^ d_mp * W ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      calc _ ≤ S * (6 ^ d_mp * W ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) hp
        _ = 6 ^ d_mp * B := by dsimp only [B]; ring
    have hmap_enc : (encList encBool (aligned.map fun r => r.2.1 && r.2.2)).length ≤ 4 * B := by
      have h1 := length_encList_le encBool (aligned.map fun r => r.2.1 && r.2.2) (b := 1)
        fun b _ => by rw [encBool_apply, List.length_singleton]
      rw [List.length_map, hal_len] at h1
      have hSW : 2 ^ (p.1.G.n - p.1.A.card) ≤ B :=
        (by dsimp only [S]; omega : 2 ^ (p.1.G.n - p.1.A.card) ≤ S).trans
          (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hW1))
      omega
    refine ⟨hP_bd,
      ((hL_p d_c).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega)))).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS1)),
      ((hL_p d_m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega)))).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS1)),
      ((hL_p d_mm).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega)))).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS1)),
      hmp2_enc, hflt_bd,
      Nat.mul_le_mul (by dsimp only [S]; omega)
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) d_le2).trans
          (Nat.pow_le_pow_right hW1 (by omega))),
      Nat.mul_le_mul (by dsimp only [S]; omega)
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) d_rc).trans
          (Nat.pow_le_pow_right hW1 (by omega))),
      hpair_al, hal_bd, hal_enc, hmp_bd, hmap_enc⟩
  refine ⟨d, hfinal.mono K (fun p => ?_) (fun p => ?_)⟩
  all_goals
    obtain ⟨hP, hc, hm_b, hmm, hmp2, hflt_b, hle2_b, hrc_b, hpal, hal_b, hale, hmp_b, hme⟩ :=
      hbd_both p
    set B := (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) *
      (p.1.G.n + listMax List.length p.2 + 1) ^ d
    have h2p : 1 ≤ 2 ^ (p.1.G.n - p.1.A.card) := Nat.one_le_two_pow
    have hW1 : 1 ≤ p.1.G.n + listMax List.length p.2 + 1 := by omega
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hW1)
    set Q := (5 * k + 40) ^ (d_c + d_m + d_mm + d_flt + d_al + d_mp + 2)
    have hQ1 : 5 * k + 40 ≤ Q := Nat.le_self_pow (by omega) _
    have hQc : (5 * k + 32) ^ d_c ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hQm1 : (5 * k + 32) ^ d_m ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hQm : (5 * k + 32) ^ d_mm ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hQf : 2 ^ d_flt ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hQa : 5 ^ d_al ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hQp : 6 ^ d_mp ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hP' : (encP p).length ≤ 2 * (Q * B) := by
      have : 10 * k + 72 ≤ 2 * Q := by omega
      exact hP.trans ((Nat.mul_le_mul_right B this).trans_eq (by ring))
    have hc' : ((encX p.1).length + 1) ^ d_c ≤ Q * B :=
      hc.trans (Nat.mul_le_mul_right B hQc)
    have hm' : ((encX p.1).length + 1) ^ d_m ≤ Q * B :=
      hm_b.trans (Nat.mul_le_mul_right B hQm1)
    have hmm' : ((encX p.1).length + 1) ^ d_mm ≤ Q * B :=
      hmm.trans (Nat.mul_le_mul_right B hQm)
    have hflt' := hflt_b.trans (Nat.mul_le_mul_right B hQf)
    have hal' := hal_b.trans
      ((Nat.mul_le_mul_right B (Nat.mul_le_mul_left 3 hQa)).trans_eq (Nat.mul_assoc 3 Q B))
    have hmp' := hmp_b.trans (Nat.mul_le_mul_right B hQp)
    have hK_sum : 32 * (Q * B) + 128 * B ≤ K * (B + 1) := by
      have hK_ge : 32 * Q + 128 ≤ K := by dsimp only [K, Q]; omega
      calc _ = (32 * Q + 128) * B := by ring
        _ ≤ K * B := Nat.mul_le_mul_right B hK_ge
        _ ≤ K * (B + 1) := Nat.mul_le_mul_left K (Nat.le_succ B)
    dsimp only [Function.comp_apply, encP, encX] at *
    split_ifs with hif
    · simp only [hif, ↓reduceIte] at hpal hal' hale hmp' hme; omega
    · simp only [hif, Bool.false_eq_true, ↓reduceIte] at hpal hal' hale hmp' hme; omega

/-- Multi-tape TM complexity of standalone `queryForcing`: runs in time and space
`O((2 ^ (n - |A|) + (if |R| ≤ 2 then 0 else |H|) + 1) * (n + maxWidth(H) + 1) ^ d + |enc H|)`
(never scanning `H` when `|R| ≤ 2`). -/
theorem computableInO_queryForcing (k : ℕ) :
    ∃ d, ComputableInO
      (fun p : ForcingTable × ForcingQueryInput k => queryForcing k p.1 p.2)
      (encPair encForcingTable (encForcingQueryInput k)) encBool
      (fun p =>
        (2 ^ (p.2.G.n - p.2.A.card) +
          (if p.2.R.card ≤ 2 then 0 else p.1.length) + 1) *
        (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d +
        (encForcingTable p.1).length)
      (fun p =>
        (2 ^ (p.2.G.n - p.2.A.card) +
          (if p.2.R.card ≤ 2 then 0 else p.1.length) + 1) *
        (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d +
        (encForcingTable p.1).length) := by
  let encIn := encPair encForcingTable (encForcingQueryInput k)
  have hR := computableInPolyTime_query_R k
  have hle2_x : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        decide (((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≤ 2))
      (encForcingQueryInput k) encBool :=
    unary_le' ((ComputableInPolyTime.length (enc := encUnary)).comp
      (filterWithInput (const (List.range k))
        ((bitsGetDWithInput (hR.comp (fst _ _)) (snd _ _) false).of_enc_eq fun _ => rfl)))
      (const 2)
  obtain ⟨d_c, _, hc_deg⟩ := hle2_x.exists_degree
  obtain ⟨d_lk, hlk⟩ := computableInO_lookupForcingHits k
  obtain ⟨d_qf, hqf⟩ := computableInO_queryForcingFromHits k
  have hcond_in := hc_deg.inO.comp (ComputableInO.snd encForcingTable (encForcingQueryInput k))
  have hnil := ComputableInO.const (α := ForcingTable × ForcingQueryInput k) (encIn := encIn)
    (encMid := encList encBits) ([] : List (List Bool))
  have hhits := ComputableInO.ite hcond_in hnil hlk
  have hpair := (ComputableInO.snd encForcingTable (encForcingQueryInput k)).prod hhits
  have hraw : ComputableInO
      (fun p : ForcingTable × ForcingQueryInput k => queryForcing k p.1 p.2)
      encIn encBool _ _ :=
    (hqf.comp hpair).of_enc_eq fun p => congrArg encBool (by
      dsimp only [Function.comp_apply]
      rw [queryForcing_eq])
  let d := max (2 * d_c + 2) (max d_lk (d_qf + 2))
  let K := (5 * k + 36) ^ (d_c + d_qf + 2) * 32 + 64
  refine ⟨d, hraw.mono K (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set W := p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1
    set S := 2 ^ (p.2.G.n - p.2.A.card) + (if p.2.R.card ≤ 2 then 0 else p.1.length) + 1
    set B := S * W ^ d
    have h2p : 1 ≤ 2 ^ (p.2.G.n - p.2.A.card) := Nat.one_le_two_pow
    have hS1 : 1 ≤ S := by dsimp only [S]; split_ifs <;> omega
    have hW1 : 1 ≤ W := by omega
    have h1B : 1 ≤ B := Nat.mul_pos hS1 (Nat.one_le_pow _ _ hW1)
    obtain ⟨hact_len, _, _⟩ := active_colors_spec p.2.R
    have hLx := length_encForcingQueryInput_poly k p.2
    have hx_bd : (encForcingQueryInput k p.2).length ≤ (5 * k + 32) * B :=
      (Nat.le_succ _).trans (hLx.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by dsimp only [W]; omega) 2).trans
          ((Nat.pow_le_pow_right hW1 (by omega)).trans (Nat.le_mul_of_pos_left _ hS1)))))
    have hc_bd : ((encForcingQueryInput k p.2).length + 1) ^ d_c ≤ (5 * k + 32) ^ d_c * B := by
      have h1 : (encForcingQueryInput k p.2).length + 1 ≤ (5 * k + 32) * W ^ 2 :=
        hLx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [W]; omega) 2))
      calc _ ≤ ((5 * k + 32) * W ^ 2) ^ d_c := Nat.pow_le_pow_left h1 d_c
        _ = (5 * k + 32) ^ d_c * W ^ (2 * d_c) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (5 * k + 32) ^ d_c * W ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
        _ ≤ (5 * k + 32) ^ d_c * B := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hS1)
    have hin_bd : (encIn p).length ≤ 2 * (encForcingTable p.1).length + (5 * k + 33) * B := by
      dsimp only [encIn]; rw [length_encPair]
      have hdist : (5 * k + 33) * B = (5 * k + 32) * B + B := by ring
      omega
    set hits := if decide (((List.range k).filter fun c =>
        (paletteBits k p.2.R).getD c false).length ≤ 2) = true
      then [] else lookupForcingHits k p.1 p.2
    obtain ⟨hlk_len, hlk_w⟩ := lookupForcingHits_bounds k p.1 p.2
    have hhits_len : hits.length ≤ if p.2.R.card ≤ 2 then 0 else p.1.length := by
      dsimp only [hits]; rw [hact_len]
      by_cases hle : p.2.R.card ≤ 2 <;> simp [hle, hlk_len]
    have hhits_lm : listMax List.length hits ≤ p.2.G.n := by
      dsimp only [hits]; split_ifs
      · simp [listMax]
      · exact listMax_le fun bs hbs => by rw [hlk_w bs hbs]; omega
    have hhits_enc : (encList encBits hits).length ≤ 3 * B := by
      have h1 := length_encList_le encBits hits (b := p.2.G.n) fun bs hbs => by
        rw [encBits_apply]; exact (le_listMax hbs).trans hhits_lm
      have h2 : 2 * p.2.G.n + 1 ≤ 3 * W ^ d := by
        have : W ≤ W ^ d := Nat.le_self_pow (by omega) W
        dsimp only [W] at this ⊢; omega
      calc _ ≤ hits.length * (2 * p.2.G.n + 1) := h1
        _ ≤ S * (3 * W ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) h2
        _ = 3 * B := by dsimp only [B]; ring
    have hpair_bd : (encPair (encForcingQueryInput k) (encList encBits) (p.2, hits)).length ≤
        (10 * k + 68) * B := by
      rw [length_encPair]; dsimp only
      have hdist : (10 * k + 68) * B = 2 * ((5 * k + 32) * B) + 4 * B := by ring
      omega
    have hqf_bd : (2 ^ (p.2.G.n - p.2.A.card) + hits.length + 1) *
        (p.2.G.n + listMax List.length hits + 1) ^ d_qf ≤ 2 ^ d_qf * B := by
      have harg : p.2.G.n + listMax List.length hits + 1 ≤ 2 * W := by dsimp only [W]; omega
      have hp : (p.2.G.n + listMax List.length hits + 1) ^ d_qf ≤ 2 ^ d_qf * W ^ d := by
        calc _ ≤ (2 * W) ^ d_qf := Nat.pow_le_pow_left harg d_qf
          _ = 2 ^ d_qf * W ^ d_qf := Nat.mul_pow _ _ _
          _ ≤ 2 ^ d_qf * W ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      calc _ ≤ S * (2 ^ d_qf * W ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) hp
        _ = 2 ^ d_qf * B := by dsimp only [B]; ring
    set Q := (5 * k + 36) ^ (d_c + d_qf + 2)
    have hQ1 : 5 * k + 36 ≤ Q := Nat.le_self_pow (by omega) _
    have hQc : (5 * k + 32) ^ d_c ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hQ2 : 2 ^ d_qf ≤ Q :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hc' : ((encForcingQueryInput k p.2).length + 1) ^ d_c ≤ Q * B :=
      hc_bd.trans (Nat.mul_le_mul_right B hQc)
    have hqf' : (2 ^ (p.2.G.n - p.2.A.card) + hits.length + 1) *
        (p.2.G.n + listMax List.length hits + 1) ^ d_qf ≤ Q * B :=
      hqf_bd.trans (Nat.mul_le_mul_right B hQ2)
    have hpair' : (encPair (encForcingQueryInput k) (encList encBits) (p.2, hits)).length ≤
        2 * (Q * B) := by
      have : 10 * k + 68 ≤ 2 * Q := by omega
      exact hpair_bd.trans ((Nat.mul_le_mul_right B this).trans_eq (by ring))
    have hin' : (encIn p).length ≤ 2 * (encForcingTable p.1).length + Q * B := by
      have : 5 * k + 33 ≤ Q := by omega
      have := Nat.mul_le_mul_right B this
      omega
    have hK_sum : 8 * (Q * B) + 8 * B + 8 * (encForcingTable p.1).length ≤
        K * (B + (encForcingTable p.1).length + 1) := by
      have hK1 : 8 * Q + 8 ≤ K := by dsimp only [K, Q]; omega
      have hK2 : 8 ≤ K := by dsimp only [K]; omega
      have h1 : (8 * Q + 8) * B ≤ K * B := Nat.mul_le_mul_right B hK1
      have h2 : 8 * (encForcingTable p.1).length ≤ K * (encForcingTable p.1).length :=
        Nat.mul_le_mul_right _ hK2
      have h3 : K * (B + (encForcingTable p.1).length + 1) =
          K * B + K * (encForcingTable p.1).length + K := by ring
      have h4 : (8 * Q + 8) * B = 8 * (Q * B) + 8 * B := by ring
      omega
    dsimp only [Function.comp_apply, encIn] at hin' ⊢
    split_ifs with hif
    · have hheq : hits = [] := by dsimp only [hits]; simp only [hif, ↓reduceIte]
      rw [hheq] at hqf' hpair'
      omega
    · have hgt : ¬ p.2.R.card ≤ 2 := fun h => hif (decide_eq_true (hact_len.symm ▸ h))
      have hheq : hits = lookupForcingHits k p.1 p.2 := by
        dsimp only [hits]; simp only [hif, Bool.false_eq_true, ↓reduceIte]
      rw [hheq] at hqf' hpair'
      have hlk_bd : (p.1.length + 1) * W ^ d_lk ≤ B :=
        Nat.mul_le_mul (by dsimp only [S]; simp only [hgt, ↓reduceIte]; omega)
          (Nat.pow_le_pow_right hW1 (by omega))
      omega

/-! ### Rational threshold equivalence and `Lemma lem:forcing` -/

/-- Exact equivalence between `p.IsEtaGood (η : ℝ) R` and integer floor comparison
`p.paletteCount R ≤ ((1 / 2 - η).num.toNat * n) / (1 / 2 - η).den` for any rational
`η < 1 / 2` and any `n : ℕ` (including `n = 0`). -/
theorem isEtaGood_iff_paletteCount_le_rat {k n : ℕ} (p : Profile k n) (R : Finset (Fin k))
    {η : ℚ} (hη1 : η < 1 / 2) :
    let q : ℚ := 1 / 2 - η
    p.IsEtaGood (η : ℝ) R ↔ p.paletteCount R ≤ (q.num.toNat * n) / q.den := by
  intro q
  have hq_pos : (0 : ℚ) < q := sub_pos.mpr hη1
  have hq_num_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
  have hq_cast : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hq_num_pos.le
    exact_mod_cast h1.symm
  have h12_eq : (1 / 2 : ℝ) - (η : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
    rw [← hq_cast]; dsimp only [q]; push_cast; ring
  have hden_pos : 0 < q.den := q.den_pos
  have hden_rpos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hden_pos
  rw [Profile.isEtaGood_iff, h12_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : p.paletteCount R = 0 := by
      have hle : p.paletteCount R ≤ ∑ i : Fin k, p.counts i := by
        rw [Profile.paletteCount_eq]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [p.sum_counts] at hle; omega
    rw [Profile.paletteMass_eq_div, h0, Nat.cast_zero, zero_div]
    simp only [Nat.mul_zero, Nat.zero_div, le_refl, iff_true]
    exact div_nonneg (Nat.cast_nonneg _) hden_rpos.le
  · have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    rw [Profile.paletteMass_eq_div, div_le_div_iff₀ hn_rpos hden_rpos,
      Nat.le_div_iff_mul_le hden_pos]
    exact_mod_cast Iff.rfl

/-- **Forcing Lemma (`lem:forcing`, `main.tex:230-254`)**:
Fix `k : ℕ` and a rational threshold `η : ℚ` with `0 < η < 1 / 2`.
There exist:
1. A deterministic preprocessing algorithm `prep : ProfileInput k → ForcingTable` running in
   multi-tape TM time and space `O((2 ^ (H(1 / 2 - η) * n) + 1) * (n + 1) ^ d_p)`, with table
   size `|prep (G, p)| ≤ 2 ^ k * 2 ^ (H(1 / 2 - η) * n)` and entry widths `(k, n)`;
2. A deterministic query algorithm `queryFromHits : ForcingQueryInput k → List (List Bool) → Bool`
   and hash-table lookup map `ramHits : ForcingTable → ForcingQueryInput k → List (List Bool)`
   performing at most `2 ^ (n - |A|)` lookups (so `queryFromHits x (ramHits (prep ⟨G, p⟩) x)`
   runs in literal multi-tape TM time `O((2 ^ (n - |A|) + 1) * (n + 1) ^ d_q)`); and
3. A standalone multi-tape TM query algorithm `query : ForcingTable → ForcingQueryInput k → Bool`
   agreeing identically with `queryFromHits x (ramHits H x)` on `H = prep ⟨G, p⟩`, running in time
   `O((2 ^ (n - |A|) + (if |R| ≤ 2 then 0 else |H|) + 1) * (n + maxWidth H + 1) ^ d_s + |enc H|)`
   (literal `O*(2 ^ (n - |A|))` whenever `|A| ≤ (1 - H(1 / 2 - η)) * n`, while `queryFromHits x []`
   solves `|R| ≤ 2` without `H` in literal `O((2 ^ (n - |A|) + 1) * (n + 1) ^ d_q)`),
such that for every query `x = (G, p, A, R)`:
* **Soundness**: if `query (prep ⟨G, p⟩) x = true`, then
  `HasConstrainedProfileColoring G.toSimpleGraph p A R`;
* **Completeness**: if `p.IsEtaGood (η : ℝ) R ∨ R.card ≤ 2`, then
  `query (prep ⟨G, p⟩) x = true ↔ HasConstrainedProfileColoring G.toSimpleGraph p A R`. -/
theorem lemma_forcing (k : ℕ) {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let q : ℚ := 1 / 2 - η
    let num := q.num.toNat
    let den := q.den
    ∃ (d_p d_q d_s : ℕ),
      ComputableInO (preprocessForcing k num den) (encProfileInput k) encForcingTable
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p)
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p) ∧
      (∀ x : ProfileInput k,
        ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (binEntropyBits (1 / 2 - (η : ℝ)) * x.G.n)) ∧
      (∀ x : ProfileInput k,
        ((preprocessForcing k num den x).length : ℝ) ≤
          (2 : ℝ) ^ k * (2 : ℝ) ^ (binEntropyBits (1 / 2 - (η : ℝ)) * x.G.n)) ∧
      ComputableInO
        (fun p : ForcingQueryInput k × List (List Bool) => queryForcingFromHits k p.1 p.2)
        (encPair (encForcingQueryInput k) (encList encBits)) encBool
        (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) *
          (p.1.G.n + listMax List.length p.2 + 1) ^ d_q)
        (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) *
          (p.1.G.n + listMax List.length p.2 + 1) ^ d_q) ∧
      (∀ (H : ForcingTable) (x : ForcingQueryInput k),
        (ramLookupHits k H x).length ≤ 2 ^ (x.G.n - x.A.card) ∧
        ∀ bs ∈ ramLookupHits k H x, bs.length = x.G.n - x.A.card) ∧
      ComputableInO
        (fun p : ForcingTable × ForcingQueryInput k => queryForcing k p.1 p.2)
        (encPair encForcingTable (encForcingQueryInput k)) encBool
        (fun p =>
          (2 ^ (p.2.G.n - p.2.A.card) +
            (if p.2.R.card ≤ 2 then 0 else p.1.length) + 1) *
          (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_s +
          (encForcingTable p.1).length)
        (fun p =>
          (2 ^ (p.2.G.n - p.2.A.card) +
            (if p.2.R.card ≤ 2 then 0 else p.1.length) + 1) *
          (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_s +
          (encForcingTable p.1).length) ∧
      (∀ x : ForcingQueryInput k,
        queryForcingFromHits k x
          (ramLookupHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x) =
        queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x) ∧
      (∀ x : ForcingQueryInput k,
        queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true →
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R) ∧
      (∀ x : ForcingQueryInput k,
        (x.p.IsEtaGood (η : ℝ) x.R ∨ x.R.card ≤ 2) →
        (queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true ↔
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R)) := by
  intro q num den
  obtain ⟨d_p, hprep⟩ := computableInO_preprocessForcing k num den
  obtain ⟨d_q, hqf⟩ := computableInO_queryForcingFromHits k
  obtain ⟨d_s, hqs⟩ := computableInO_queryForcing k
  have hη0_r : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
  have hη1_r : (η : ℝ) < 1 / 2 := by
    have h : (η : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hη1
    norm_num at h; exact h
  have hq_pos : (0 : ℚ) < q := sub_pos.mpr hη1
  have hq_num_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
  have h12_eq : (1 / 2 : ℝ) - (η : ℝ) = (num : ℝ) / (den : ℝ) := by
    have hq_cast : (q : ℝ) = (num : ℝ) / (den : ℝ) := by
      rw [Rat.cast_def]; congr 1
      have h1 : (num : ℤ) = q.num := Int.toNat_of_nonneg hq_num_pos.le
      exact_mod_cast h1.symm
    rw [← hq_cast]; dsimp only [q]; push_cast; ring
  have htail : ∀ x : ProfileInput k,
      ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (binEntropyBits (1 / 2 - (η : ℝ)) * x.G.n) := by
    intro x
    apply sum_choose_le_two_rpow_binEntropyBits_of_le hη0_r hη1_r
    rw [h12_eq]
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast q.den_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    exact_mod_cast Nat.div_mul_le_self (num * x.G.n) den
  refine ⟨d_p, d_q, d_s, hprep, htail, fun x => ?_, hqf, fun H x => ramLookupHits_bounds k H x,
    hqs, fun x => queryForcingFromHits_ramLookupHits_eq x,
    fun x => queryForcing_sound x, fun x hdom => ?_⟩
  · have hlen := (preprocessForcing_bounds k num den x).1
    have hcast : ((preprocessForcing k num den x).length : ℝ) ≤
        (2 : ℝ) ^ k * ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i : ℕ) : ℝ) := by
      exact_mod_cast hlen
    exact hcast.trans (mul_le_mul_of_nonneg_left (htail x) (by positivity))
  · apply queryForcing_correct
    rcases hdom with hgood | hle2
    · exact Or.inl ((isEtaGood_iff_paletteCount_le_rat x.p x.R hη1).mp hgood)
    · exact Or.inr hle2

/-- Arbitrary-real `η > 0` extension of `Lemma lem:forcing` (`main.tex:230-254`):
for every `k : ℕ`, arbitrary real `η > 0`, and arbitrary entropy slack `δ > 0`, there exist
rational threshold parameters `(num, den)` such that `preprocessForcing k num den`,
`queryForcingFromHits`, `ramLookupHits`, and `queryForcing` satisfy all soundness,
completeness (on `p.IsEtaGood η R ∨ R.card ≤ 2`), and query-complexity conclusions of
`lemma_forcing`, with preprocessing runtime and table size bounded using
`binEntropyBits (max 0 (1 / 2 - η)) + δ`. -/
theorem lemma_forcing_real (k : ℕ) {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (num den d_p d_q d_s : ℕ),
      0 < den ∧
      ComputableInO (preprocessForcing k num den) (encProfileInput k) encForcingTable
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p)
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p) ∧
      (∀ x : ProfileInput k,
        ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((binEntropyBits (max 0 (1 / 2 - η)) + δ) * x.G.n)) ∧
      (∀ x : ProfileInput k,
        ((preprocessForcing k num den x).length : ℝ) ≤
          (2 : ℝ) ^ k * (2 : ℝ) ^ ((binEntropyBits (max 0 (1 / 2 - η)) + δ) * x.G.n)) ∧
      ComputableInO
        (fun p : ForcingQueryInput k × List (List Bool) => queryForcingFromHits k p.1 p.2)
        (encPair (encForcingQueryInput k) (encList encBits)) encBool
        (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) *
          (p.1.G.n + listMax List.length p.2 + 1) ^ d_q)
        (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) *
          (p.1.G.n + listMax List.length p.2 + 1) ^ d_q) ∧
      (∀ (H : ForcingTable) (x : ForcingQueryInput k),
        (ramLookupHits k H x).length ≤ 2 ^ (x.G.n - x.A.card) ∧
        ∀ bs ∈ ramLookupHits k H x, bs.length = x.G.n - x.A.card) ∧
      ComputableInO
        (fun p : ForcingTable × ForcingQueryInput k => queryForcing k p.1 p.2)
        (encPair encForcingTable (encForcingQueryInput k)) encBool
        (fun p =>
          (2 ^ (p.2.G.n - p.2.A.card) +
            (if p.2.R.card ≤ 2 then 0 else p.1.length) + 1) *
          (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_s +
          (encForcingTable p.1).length)
        (fun p =>
          (2 ^ (p.2.G.n - p.2.A.card) +
            (if p.2.R.card ≤ 2 then 0 else p.1.length) + 1) *
          (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d_s +
          (encForcingTable p.1).length) ∧
      (∀ x : ForcingQueryInput k,
        queryForcingFromHits k x
          (ramLookupHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x) =
        queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x) ∧
      (∀ x : ForcingQueryInput k,
        queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true →
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R) ∧
      (∀ x : ForcingQueryInput k,
        (x.p.IsEtaGood η x.R ∨ x.R.card ≤ 2) →
        (queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true ↔
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R)) := by
  let x₀ : ℝ := max 0 (1 / 2 - η)
  have hx₀_nonneg : 0 ≤ x₀ := le_max_left _ _
  have hx₀_lt : x₀ < 1 / 2 := max_lt (by norm_num) (by linarith)
  have hcont : ContinuousAt binEntropyBits x₀ :=
    continuous_binEntropyBits.continuousAt
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min hx₀_lt (lt_add_of_pos_right x₀ hε_pos))
  have hq_lt_half : (q : ℝ) < 1 / 2 := lt_of_lt_of_le hq_lt (min_le_left _ _)
  have hq_lt_eps : (q : ℝ) < x₀ + ε := lt_of_lt_of_le hq_lt (min_le_right _ _)
  let ηq : ℚ := 1 / 2 - q
  have hηq0 : 0 < ηq := by
    dsimp only [ηq]
    have hq_lt_half_q : q < (1 / 2 : ℚ) :=
      (Rat.cast_lt (K := ℝ)).mp (by simpa using hq_lt_half)
    exact sub_pos.mpr hq_lt_half_q
  have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt hx₀_nonneg hq_gt
  have hηq1 : ηq < 1 / 2 := by
    dsimp only [ηq]
    have hq_qpos : (0 : ℚ) < q := (Rat.cast_lt (K := ℝ)).mp (by simpa using hq_pos)
    linarith
  have hηq_lt_η : (ηq : ℝ) < η := by
    have h12_le : 1 / 2 - η ≤ x₀ := le_max_right _ _
    have hq_cast : (ηq : ℝ) = 1 / 2 - (q : ℝ) := by dsimp only [ηq]; push_cast; ring
    linarith
  have hent_le : binEntropyBits (1 / 2 - (ηq : ℝ)) ≤ binEntropyBits x₀ + δ := by
    have h12_eq : 1 / 2 - (ηq : ℝ) = (q : ℝ) := by dsimp only [ηq]; push_cast; ring
    rw [h12_eq]
    have hdist : dist (q : ℝ) x₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
      linarith
    have hmem := hε hdist
    rw [Real.dist_eq] at hmem
    linarith [(abs_lt.mp hmem).2]
  obtain ⟨d_p, d_q, d_s, hprep, htail, hlen, hqf, hram, hqs, heq, hsound, hcomp⟩ :=
    lemma_forcing k hηq0 hηq1
  have hq_eq : (1 / 2 - ηq : ℚ) = q := by dsimp only [ηq]; ring
  refine ⟨q.num.toNat, q.den, d_p, d_q, d_s, q.den_pos, ?_, ?_, ?_,
    hqf, hram, hqs, ?_, ?_, ?_⟩
  · simpa only [hq_eq] using hprep
  · intro x
    have h1 := (by simpa only [hq_eq] using htail x)
    have h2 : (2 : ℝ) ^ (binEntropyBits (1 / 2 - (ηq : ℝ)) * (x.G.n : ℝ)) ≤
        (2 : ℝ) ^ ((binEntropyBits x₀ + δ) * (x.G.n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hent_le (Nat.cast_nonneg _))
    exact h1.trans h2
  · intro x
    have h1 := (by simpa only [hq_eq] using hlen x)
    have h2 : (2 : ℝ) ^ (binEntropyBits (1 / 2 - (ηq : ℝ)) * (x.G.n : ℝ)) ≤
        (2 : ℝ) ^ ((binEntropyBits x₀ + δ) * (x.G.n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hent_le (Nat.cast_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · simpa only [hq_eq] using heq
  · simpa only [hq_eq] using hsound
  · intro x hdom
    have hdom_q : x.p.IsEtaGood (ηq : ℝ) x.R ∨ x.R.card ≤ 2 := by
      rcases hdom with hgood | hle2
      · refine Or.inl ?_
        rw [Profile.isEtaGood_iff] at hgood ⊢
        linarith
      · exact Or.inr hle2
    simpa only [hq_eq] using hcomp x hdom_q

/-- Boundary witness for `## Formalization Notes` on `lem:forcing` (`main.tex:231`):
when `η > 1 / 2`, `1 / 2 - η < 0` lies outside the domain `[0, 1]` of binary entropy and NO palette
`R ⊆ [k]` is `η`-good for any profile `p : Profile k n` (when `n > 0` or even `n = 0`). -/
theorem forcing_eta_ge_half_degenerate {k n : ℕ} (p : Profile k n) {η : ℝ} (hη : 1 / 2 < η)
    (R : Finset (Fin k)) : ¬ p.IsEtaGood η R := by
  rw [Profile.isEtaGood_iff, Profile.paletteMass_eq_div]
  have hnn : (0 : ℝ) ≤ (p.paletteCount R : ℝ) / (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

end Papers.arxiv_2607_27159
