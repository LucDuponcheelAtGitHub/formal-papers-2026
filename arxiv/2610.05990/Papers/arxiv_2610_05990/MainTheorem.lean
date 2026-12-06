module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Goldbring, "Computable presentations
   of reduced group C*-algebras of groups with the rapid decay property", arXiv:2610.05990,
   https://arxiv.org/abs/2610.05990v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import PaperLib.GroupTheory.Geometric.RapidDecay.Basic
public import PaperLib.GroupTheory.Geometric.RapidDecay.HaagerupSphere
public import Papers.arxiv_2610_05990.Certificate
public import Papers.arxiv_2610_05990.Defs
public import Papers.arxiv_2610_05990.LowerBound
public import Papers.arxiv_2610_05990.SobolevAlg

import TauCeti.Computability.RE

/-!
# Main Computability Theorem for Reduced Group C*-Algebras with Property RD

Complete proof of the main computability results for reduced group $C^*$-algebras $C^*_r(G)$ of
finitely generated groups with Jolissaint's rapid decay property (`RD.tex`, `arXiv:2610.05990v1`,
lines 149, 162–164 & 228–282):

1. **Computable enumerability of strict upper bounds**:
   `rePred_norm_reducedGroupCStar_lt_rat_of_hasRapidDecayFor` and right-computability
   `isRightComputableReal_norm_reducedGroupCStar_of_hasRapidDecayFor`.
2. **Uniform partial recursive norm algorithm**: `uniformReducedNormApprox` depending only on the
   generator count $k$, a `Nat.Partrec.Code` deciding the word problem, and natural rapid-decay
   constants $(C, s)$ (`partrec_uniformReducedNormApprox`, `uniformReducedNormApprox_spec`).
3. **Main theorems and joint intended-domain non-vacuity**:
   `hasComputableReducedNormOn_of_hasRapidDecayFor`, `hasComputableReducedNorm_of_hasPropertyRD`,
   `hasComputableReducedNorm_iff_hasSolvableWordProblem`, `hasSolvableWordProblem_freeGroup`,
   `hasComputableReducedNorm_freeGroup_fin_two`, and `nonvacuity_freeGroup_fin_two`.

## Main declarations

- `Papers.arxiv_2610_05990.rePred_norm_reducedGroupCStar_lt_rat_of_hasRapidDecayFor`,
  `Papers.arxiv_2610_05990.isRightComputableReal_norm_reducedGroupCStar_of_hasRapidDecayFor`.
- `Papers.arxiv_2610_05990.uniformReducedNormApprox`,
  `partrec_uniformReducedNormApprox`, `uniformReducedNormApprox_spec`.
- `Papers.arxiv_2610_05990.hasComputableReducedNormOn_of_hasRapidDecayFor`,
  `hasComputableReducedNorm_of_hasPropertyRD`,
  `hasComputableReducedNorm_iff_hasSolvableWordProblem`.
- `Papers.arxiv_2610_05990.hasSolvableWordProblem_freeGroup`,
  `hasComputableReducedNorm_freeGroup_fin_two`, `nonvacuity_freeGroup_fin_two`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, lines 149, 162–164 & 228–282,
  `\eqref{eq:cert}`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal GroupStarAlgebra InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2610_05990

open Computability PaperLib
open scoped Papers.arxiv_2610_05990

/-! ### 1. Upper-Bound `REPred` and Right-Computability -/

section UpperBoundREPred

/-- Computable enumerability (`REPred`) of strict rational upper bounds `‖x‖_r < q` on
`FormalComb S × ℚ` whenever `val : S → G` is a finite symmetric generating valuation with solvable
word problem and `Group.HasRapidDecayFor (Set.range val)` (`RD.tex` lines 236–282). -/
theorem rePred_norm_reducedGroupCStar_lt_rat_of_hasRapidDecayFor {S G : Type*} [Group G]
    [Finite S] [Primcodable S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    (hwp : HasSolvableWordProblemOn val)
    (hRD : Group.HasRapidDecayFor (Set.range val)) :
    REPred fun xq : FormalComb S × ℚ ↦
      ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val xq.1)‖ < (xq.2 : ℝ) := by
  obtain ⟨k, val', wp, mapComb, hrange, hS', hwp_eq, hdec, hmap_comp, hmap_eval⟩ :=
    exists_fin_wordProblem_bridge hS hwp
  obtain ⟨C, s, hRD_pair⟩ := (Group.hasRapidDecayFor_iff_nat (Set.range val')).mp (hrange ▸ hRD)
  have hsob := computable_sobolevNormSqByWP hdec
  have hcert_comp := computable_certResidual (computable_of_finite (invLetterByWP k wp))
  let P := (FormalComb S × ℚ) × (ℚ × FormalComb (Fin k))
  have hq : Computable (fun p : P ↦ p.1.2) := Computable.snd.comp Computable.fst
  have ht : Computable (fun p : P ↦ p.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun p : P ↦ p.2.2) := Computable.snd.comp Computable.snd
  have hx' : Computable (fun p : P ↦ mapComb p.1.1) :=
    hmap_comp.comp (Computable.fst.comp Computable.fst)
  have hpos_q : ComputablePred fun p : P ↦ 0 < p.1.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair hq, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have hpos_t : ComputablePred fun p : P ↦ 0 < p.2.1 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair ht, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have ht_lt_q : ComputablePred fun p : P ↦ p.2.1 < p.1.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, ht.pair hq, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have hsob_res : Computable fun p : P ↦
      sobolevNormSqByWP k wp (certResidual (invLetterByWP k wp) p.2.1 (mapComb p.1.1) p.2.2) s :=
    hsob.comp ((hcert_comp.comp (ht.pair (hx'.pair hw))).pair (Computable.const s))
  have hrhs : Computable fun p : P ↦ (p.1.2 ^ 2 - p.2.1 ^ 2) ^ 2 :=
    computable_rat_pow.comp
      (computable_rat_sub.comp (computable_rat_pow.comp hq (Computable.const 2))
        (computable_rat_pow.comp ht (Computable.const 2)))
      (Computable.const 2)
  have hineq : ComputablePred fun p : P ↦
      (C : ℚ) ^ 2 * sobolevNormSqByWP k wp
        (certResidual (invLetterByWP k wp) p.2.1 (mapComb p.1.1) p.2.2) s <
      (p.1.2 ^ 2 - p.2.1 ^ 2) ^ 2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_mul.comp (Computable.const ((C : ℚ) ^ 2)) hsob_res).pair hrhs,
        fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  refine (REPred.exists_primcodable
    (((hpos_q.and hpos_t).and ht_lt_q).and hineq).to_re).of_eq fun xq ↦ ?_
  rw [← hmap_eval xq.1]
  by_cases hq_pos : 0 < xq.2
  · rw [norm_reducedGroupCStar_lt_rat_iff_exists_cert hS' hwp_eq hRD_pair (mapComb xq.1) hq_pos]
    exact ⟨fun ⟨⟨t, w⟩, ⟨⟨_, ht1⟩, ht2⟩, hc⟩ ↦ ⟨t, w, ht1, ht2, hc⟩,
      fun ⟨t, w, ht1, ht2, hc⟩ ↦ ⟨(t, w), ⟨⟨hq_pos, ht1⟩, ht2⟩, hc⟩⟩
  · have hq_le : (xq.2 : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (not_lt.mp hq_pos)
    have hnot_lt : ¬ ‖PaperLib.groupAlgebraToReducedGroupCStar G
        (evalFormalComb val' (mapComb xq.1))‖ < (xq.2 : ℝ) :=
      not_lt.mpr (hq_le.trans (norm_nonneg _))
    exact ⟨fun ⟨_, ⟨⟨hq0, _⟩, _⟩, _⟩ ↦ (hq_pos hq0).elim, fun h ↦ (hnot_lt h).elim⟩

/-- Right-computability of `‖groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖` when
`val : S → G` is a finite symmetric generating valuation with solvable word problem and rapid decay.
-/
theorem isRightComputableReal_norm_reducedGroupCStar_of_hasRapidDecayFor {S G : Type*} [Group G]
    [Finite S] [Primcodable S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    (hwp : HasSolvableWordProblemOn val)
    (hRD : Group.HasRapidDecayFor (Set.range val)) (x : FormalComb S) :
    IsRightComputableReal
      ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ := by
  rw [isRightComputableReal_iff_rePred_lt]
  exact (REPred.preimage (α := ℚ) (β := FormalComb S × ℚ)
    ((Computable.const x).pair Computable.id)
    (rePred_norm_reducedGroupCStar_lt_rat_of_hasRapidDecayFor hS hwp hRD)).of_eq
    fun _ ↦ Iff.rfl

end UpperBoundREPred

/-! ### 2. Uniform Partial Recursive Norm-Approximation Algorithm (`RD.tex` line 229) -/

section UniformNormAlgorithm

private lemma computable_list_any_local {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {p : α → β → Bool} (hL : Computable L) (hp : Computable₂ p) :
    Computable fun a ↦ (L a).any (p a) :=
  ((Computable.list_foldr (Primrec.or.to_comp.comp Computable.fst Computable.snd).to₂ false).comp
    (Computable.list_map hL hp)).of_eq fun a ↦ by induction L a <;> simp [*]

private lemma computable_list_find?_local {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {p : α → β → Bool} (hL : Computable L) (hp : Computable₂ p) :
    Computable fun a ↦ (L a).find? (p a) := by
  have hop : Computable₂ fun (q : α × β) (acc : Option β) ↦
      bif p q.1 q.2 then some q.2 else acc :=
    Computable.to₂ <| Computable.cond
      (hp.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      (Computable.option_some.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hpair : Computable fun a ↦ (L a).map fun b ↦ (a, b) :=
    Computable.list_map hL (Computable.fst.pair Computable.snd).to₂
  refine ((Computable.list_foldr hop none).comp hpair).of_eq fun a ↦ ?_
  induction L a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons, List.find?_cons, ih]
    cases p a b <;> rfl

private def letterPairs (k : ℕ) : List (List (Fin k)) :=
  (List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦ [i, j]

private lemma mem_letterPairs {k : ℕ} (i j : Fin k) : [i, j] ∈ letterPairs k :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

private def pairsReady (k fuel : ℕ) (c : Nat.Partrec.Code) : Bool :=
  (letterPairs k).all fun w ↦ (Nat.Partrec.Code.evaln fuel c (Encodable.encode w)).isSome

private def wpAtFuel (k fuel : ℕ) (c : Nat.Partrec.Code) (w : List (Fin k)) : Bool :=
  match Nat.Partrec.Code.evaln fuel c (Encodable.encode w) with
  | some n => decide (n = Encodable.encode true)
  | none => false

private def invTableByCode (k : ℕ) (c : Nat.Partrec.Code) : Part (List (Fin k)) :=
  Nat.rfindOpt fun fuel ↦
    if pairsReady k fuel c then
      some ((List.finRange k).map (invLetterByWP k (wpAtFuel k fuel c)))
    else none

private def invFromTable {k : ℕ} (tbl : List (Fin k)) (i : Fin k) : Fin k :=
  (tbl[i.1]?).getD i

private lemma invFromTable_map_finRange {k : ℕ} (f : Fin k → Fin k) (i : Fin k) :
    invFromTable ((List.finRange k).map f) i = f i := by
  simp [invFromTable, i.isLt]

private lemma partrec_invTableByCode (k : ℕ) : Partrec (invTableByCode k) := by
  have hevaln : Computable fun q : (ℕ × Nat.Partrec.Code) × List (Fin k) ↦
      Nat.Partrec.Code.evaln q.1.1 q.1.2 (Encodable.encode q.2) :=
    (Nat.Partrec.Code.primrec_evaln.to_comp.comp
      (Computable.fst.pair (Computable.encode.comp Computable.snd))).of_eq fun _ ↦ rfl
  have hready : Computable₂ fun (c : Nat.Partrec.Code) (fuel : ℕ) ↦ pairsReady k fuel c := by
    have hnot := computable_list_any_local (Computable.const (letterPairs k))
      (Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp (hevaln.comp
        (((Computable.snd.comp Computable.fst).pair
          (Computable.fst.comp Computable.fst)).pair Computable.snd)))).to₂
    exact Computable₂.mk <| (Primrec.not.to_comp.comp hnot).of_eq fun q ↦ by
      simp [pairsReady, List.all_eq_not_any_not]
  have hwp : Computable₂ fun (fc : ℕ × Nat.Partrec.Code) (w : List (Fin k)) ↦
      wpAtFuel k fc.1 fc.2 w :=
    Computable₂.mk <| (Computable.option_casesOn hevaln (Computable.const false)
      (Primrec.eq.decide.to_comp.comp Computable.snd
        (Computable.const (Encodable.encode true))).to₂).of_eq fun ⟨fc, w⟩ ↦ by
      dsimp only [wpAtFuel]; cases Nat.Partrec.Code.evaln fc.1 fc.2 (Encodable.encode w) <;> rfl
  have hinv_letter : Computable₂ fun (fc : ℕ × Nat.Partrec.Code) (i : Fin k) ↦
      invLetterByWP k (wpAtFuel k fc.1 fc.2) i :=
    Computable₂.mk <| (Computable.option_getD
      (computable_list_find?_local (Computable.const (List.finRange k))
        (hwp.comp (Computable.fst.comp Computable.fst)
          (Computable.list_cons.comp (Computable.snd.comp Computable.fst)
            (Computable.list_cons.comp Computable.snd (Computable.const [])))).to₂)
      Computable.snd).of_eq fun _ ↦ by dsimp only; rw [invLetterByWP_def]
  have htbl : Computable fun q : Nat.Partrec.Code × ℕ ↦
      (List.finRange k).map (invLetterByWP k (wpAtFuel k q.2 q.1)) :=
    Computable.list_map (Computable.const (List.finRange k))
      (hinv_letter.comp ((Computable.snd.comp Computable.fst).pair
        (Computable.fst.comp Computable.fst)) Computable.snd).to₂
  have hopt : Computable₂ fun (c : Nat.Partrec.Code) (fuel : ℕ) ↦
      if pairsReady k fuel c then
        some ((List.finRange k).map (invLetterByWP k (wpAtFuel k fuel c)))
      else none :=
    Computable₂.mk <| (Computable.cond hready (Computable.option_some.comp htbl)
      (Computable.const none)).of_eq fun q ↦ by
      dsimp only; cases pairsReady k q.2 q.1 <;> rfl
  exact Partrec.rfindOpt hopt

private lemma invTableByCode_eq_some {k : ℕ} {c : Nat.Partrec.Code} {wp : List (Fin k) → Bool}
    (hc : ∀ w : List (Fin k), Encodable.encode (wp w) ∈ c.eval (Encodable.encode w)) :
    invTableByCode k c = Part.some ((List.finRange k).map (invLetterByWP k wp)) := by
  have hagree : ∀ fuel, pairsReady k fuel c = true →
      (List.finRange k).map (invLetterByWP k (wpAtFuel k fuel c)) =
        (List.finRange k).map (invLetterByWP k wp) := fun fuel hready ↦ by
    refine List.map_congr_left fun i _ ↦ ?_
    have hp : (fun j : Fin k ↦ wpAtFuel k fuel c [i, j]) = fun j ↦ wp [i, j] := funext fun j ↦ by
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
        (List.all_eq_true.mp hready [i, j] (mem_letterPairs i j))
      have hneq : n = Encodable.encode (wp [i, j]) :=
        Part.mem_unique (Nat.Partrec.Code.evaln_sound hn) (hc [i, j])
      rw [wpAtFuel, hn, hneq]
      cases wp [i, j]
      · exact decide_eq_false (Encodable.encode_injective.ne (by decide))
      · exact decide_eq_true rfl
    rw [invLetterByWP_def, invLetterByWP_def, hp]
  have hword : ∀ w : List (Fin k), ∃ fw,
      (Nat.Partrec.Code.evaln fw c (Encodable.encode w)).isSome = true := fun w ↦ by
    obtain ⟨fw, hfw⟩ := Nat.Partrec.Code.evaln_complete.mp (hc w)
    exact ⟨fw, by simp [Option.mem_def.mp hfw]⟩
  choose fw hfw using hword
  let F : ℕ := (letterPairs k).foldr (fun w acc ↦ max (fw w) acc) 0
  have hle_F : ∀ L : List (List (Fin k)),
      ∀ w ∈ L, fw w ≤ L.foldr (fun v acc ↦ max (fw v) acc) 0 := fun L ↦ by
    induction L with
    | nil => intro _ hw; cases hw
    | cons a l ih =>
      intro w hw
      exact (List.mem_cons.mp hw).elim (fun h ↦ h ▸ le_max_left _ _)
        (fun hw' ↦ (ih w hw').trans (le_max_right _ _))
  have hF : pairsReady k F c = true := List.all_eq_true.mpr fun w hw ↦ by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hfw w)
    dsimp only [F]
    simp [Option.mem_def.mp
      (Nat.Partrec.Code.evaln_mono (hle_F (letterPairs k) w hw) (Option.mem_def.mpr hn))]
  refine Part.eq_some_iff.mpr ((Nat.rfindOpt_mono ?_).mpr ⟨F, by simp [hF, hagree F hF]⟩)
  intro tbl m n hmn htm
  split_ifs at htm with hm
  · obtain rfl := Option.some.inj htm
    have hfn : pairsReady k n c = true := List.all_eq_true.mpr fun w hw ↦ by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hm w hw)
      simp [Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hmn (Option.mem_def.mpr hv))]
    simp [hfn, hagree m hm, hagree n hfn]
  · cases htm

private abbrev NormCand (k : ℕ) : Type :=
  (ℚ × ℚ) × FormalComb (Fin k) × ℚ × FormalComb (Fin k)

private def decodeNormCand (k n : ℕ) : NormCand k :=
  (@Encodable.decode (NormCand k) Primcodable.toEncodable n).getD ((0, 0), [], 0, [])

private def testNormBounds (C : ℕ) (ε p q t su sxu sr : ℚ) : Bool :=
  decide (p ≤ q ∧ q - p < ε ∧ 0 < q ∧
    (p < 0 ∨ (0 < su ∧ p ^ 2 * su < sxu)) ∧
    0 < t ∧ t < q ∧ (C : ℚ) ^ 2 * sr < (q ^ 2 - t ^ 2) ^ 2)

private abbrev NormInp (k : ℕ) : Type :=
  Nat.Partrec.Code × (ℕ × ℕ) × FormalComb (Fin k) × ℚ

private abbrev NormSt (k : ℕ) : Type := (NormInp k × List (Fin k)) × ℕ

private def normTestStep (k : ℕ) (it : NormInp k × List (Fin k)) (n : ℕ) : Part Bool :=
  let cand := decodeNormCand k n
  (sobolevNormSqByCode k (it.1.1, cand.2.1, 0)).bind fun su ↦
    (sobolevNormSqByCode k (it.1.1, mulFormalComb it.1.2.2.1 cand.2.1, 0)).bind fun sxu ↦
      (sobolevNormSqByCode k
        (it.1.1, certResidual (invFromTable it.2) cand.2.2.1 it.1.2.2.1 cand.2.2.2,
          it.1.2.1.2)).map fun sr ↦
        testNormBounds it.1.2.1.1 it.1.2.2.2 cand.1.1 cand.1.2 cand.2.2.1 su sxu sr

/-- Uniform partial recursive norm-approximation algorithm on $C^*_r(G)$ over `Fin k` generators,
depending only on `k : ℕ`, a `Nat.Partrec.Code` solving the word problem on `List (Fin k)`, natural
rapid-decay constants `(C, s) : ℕ × ℕ`, `x : FormalComb (Fin k)`, and accuracy `ε : ℚ`
(`RD.tex` line 229). -/
def uniformReducedNormApprox (k : ℕ)
    (inp : Nat.Partrec.Code × (ℕ × ℕ) × FormalComb (Fin k) × ℚ) : Part (ℚ × ℚ) :=
  (invTableByCode k inp.1).bind fun tbl ↦
    (Nat.rfind (normTestStep k (inp, tbl))).map fun n ↦ (decodeNormCand k n).1

private lemma uniformReducedNormApprox_def (k : ℕ)
    (inp : Nat.Partrec.Code × (ℕ × ℕ) × FormalComb (Fin k) × ℚ) :
    uniformReducedNormApprox k inp =
      (invTableByCode k inp.1).bind fun tbl ↦
        (Nat.rfind (normTestStep k (inp, tbl))).map fun n ↦ (decodeNormCand k n).1 := by
  rw [uniformReducedNormApprox]

private lemma computable_decodeNormCand (k : ℕ) : Computable (decodeNormCand k) :=
  Computable.option_getD
    (Computable.decode (α := NormCand k)) (Computable.const ((0, 0), [], 0, []))

private lemma computable_invFromTable (k : ℕ) : Computable₂ (@invFromTable k) := by
  have hval : Computable (Fin.val : Fin k → ℕ) := computable_of_finite Fin.val
  exact Computable₂.mk <| (Computable.option_getD
    (Computable.list_getElem?.comp Computable.fst (hval.comp Computable.snd))
    Computable.snd).of_eq fun _ ↦ rfl

private lemma computable_testNormBounds :
    Computable fun z : ℕ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ ↦
      testNormBounds z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.1
        z.2.2.2.2.2.2.2 := by
  let Z := ℕ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
  have hC : Computable (fun z : Z ↦ (z.1 : ℚ)) := computable_rat_ofNat.comp Computable.fst
  have hε : Computable (fun z : Z ↦ z.2.1) := Computable.fst.comp Computable.snd
  have hp : Computable (fun z : Z ↦ z.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hq : Computable (fun z : Z ↦ z.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have ht : Computable (fun z : Z ↦ z.2.2.2.2.1) :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hsu : Computable (fun z : Z ↦ z.2.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hsxu : Computable (fun z : Z ↦ z.2.2.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
  have hsr : Computable (fun z : Z ↦ z.2.2.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
  have c1 : ComputablePred (fun z : Z ↦ z.2.2.1 ≤ z.2.2.2.1) :=
    ComputablePred.computable_of_manyOneReducible ⟨_, hp.pair hq, fun _ ↦ Iff.rfl⟩
      computablePred_rat_le
  have c2 : ComputablePred (fun z : Z ↦ z.2.2.2.1 - z.2.2.1 < z.2.1) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_sub.comp hq hp).pair hε, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have c3 : ComputablePred (fun z : Z ↦ 0 < z.2.2.2.1) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair hq, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have c4a : ComputablePred (fun z : Z ↦ z.2.2.1 < 0) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, hp.pair (Computable.const (0 : ℚ)), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have c4b1 : ComputablePred (fun z : Z ↦ 0 < z.2.2.2.2.2.1) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair hsu, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have c4b2 : ComputablePred (fun z : Z ↦ z.2.2.1 ^ 2 * z.2.2.2.2.2.1 < z.2.2.2.2.2.2.1) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_mul.comp (computable_rat_pow.comp hp (Computable.const 2)) hsu).pair hsxu,
        fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have c4 : ComputablePred (fun z : Z ↦ z.2.2.1 < 0 ∨
      (0 < z.2.2.2.2.2.1 ∧ z.2.2.1 ^ 2 * z.2.2.2.2.2.1 < z.2.2.2.2.2.2.1)) :=
    Computable.computablePred <|
      (Primrec.or.to_comp.comp c4a.decide (c4b1.and c4b2).decide).of_eq fun _ ↦ by simp
  have c5 : ComputablePred (fun z : Z ↦ 0 < z.2.2.2.2.1) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (Computable.const (0 : ℚ)).pair ht, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have c6 : ComputablePred (fun z : Z ↦ z.2.2.2.2.1 < z.2.2.2.1) :=
    ComputablePred.computable_of_manyOneReducible ⟨_, ht.pair hq, fun _ ↦ Iff.rfl⟩
      computablePred_rat_lt
  have c7 : ComputablePred (fun z : Z ↦
      (z.1 : ℚ) ^ 2 * z.2.2.2.2.2.2.2 < (z.2.2.2.1 ^ 2 - z.2.2.2.2.1 ^ 2) ^ 2) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_mul.comp (computable_rat_pow.comp hC (Computable.const 2)) hsr).pair
        (computable_rat_pow.comp (computable_rat_sub.comp
          (computable_rat_pow.comp hq (Computable.const 2))
          (computable_rat_pow.comp ht (Computable.const 2))) (Computable.const 2)),
        fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have call := c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7)))))
  exact call.decide.of_eq fun _ ↦ rfl

private lemma partrec_normTestStep_su (k : ℕ) :
    Partrec fun st : NormSt k ↦ sobolevNormSqByCode k (st.1.1.1, (decodeNormCand k st.2).2.1, 0) :=
  (partrec_sobolevNormSqByCode k).comp
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.fst.comp (Computable.snd.comp ((computable_decodeNormCand k).comp
        Computable.snd))).pair (Computable.const 0)))

private lemma partrec_normTestStep_sxu (k : ℕ) :
    Partrec fun st : NormSt k ↦
      sobolevNormSqByCode k (st.1.1.1, mulFormalComb st.1.1.2.2.1 (decodeNormCand k st.2).2.1, 0) :=
  (partrec_sobolevNormSqByCode k).comp
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((computable_mulFormalComb.comp
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
            (Computable.fst.comp Computable.fst))))
          (Computable.fst.comp (Computable.snd.comp ((computable_decodeNormCand k).comp
            Computable.snd)))).pair (Computable.const 0)))

private lemma computable_normTestCert (k : ℕ) :
    Computable fun st : NormSt k ↦ certResidual (invFromTable st.1.2)
      (decodeNormCand k st.2).2.2.1 st.1.1.2.2.1 (decodeNormCand k st.2).2.2.2 := by
  have hcand : Computable fun st : NormSt k ↦ decodeNormCand k st.2 :=
    (computable_decodeNormCand k).comp Computable.snd
  have htbl : Computable fun st : NormSt k ↦ st.1.2 := Computable.snd.comp Computable.fst
  have ht : Computable fun st : NormSt k ↦ (decodeNormCand k st.2).2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hcand))
  have hx : Computable fun st : NormSt k ↦ st.1.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst)))
  have hw : Computable fun st : NormSt k ↦ (decodeNormCand k st.2).2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hcand))
  exact ((computable_certResidual_param (computable_invFromTable k)).comp
    (htbl.pair (ht.pair (hx.pair hw)))).of_eq fun _ ↦ rfl

private lemma partrec_normTestStep_sr (k : ℕ) :
    Partrec fun st : NormSt k ↦
      sobolevNormSqByCode k
        (st.1.1.1, certResidual (invFromTable st.1.2) (decodeNormCand k st.2).2.2.1
          st.1.1.2.2.1 (decodeNormCand k st.2).2.2.2, st.1.1.2.1.2) := by
  have hc : Computable fun st : NormSt k ↦ st.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hs : Computable fun st : NormSt k ↦ st.1.1.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp
      (Computable.fst.comp Computable.fst)))
  exact ((partrec_sobolevNormSqByCode k).comp
    (hc.pair ((computable_normTestCert k).pair hs))).of_eq fun _ ↦ rfl

private lemma partrec_normTestStep_inner (k : ℕ) :
    Partrec₂ fun (p : NormSt k × ℚ) (sxu : ℚ) ↦
      (sobolevNormSqByCode k
        (p.1.1.1.1, certResidual (invFromTable p.1.1.2) (decodeNormCand k p.1.2).2.2.1
          p.1.1.1.2.2.1 (decodeNormCand k p.1.2).2.2.2, p.1.1.1.2.1.2)).map fun sr ↦
        testNormBounds p.1.1.1.2.1.1 p.1.1.1.2.2.2 (decodeNormCand k p.1.2).1.1
          (decodeNormCand k p.1.2).1.2 (decodeNormCand k p.1.2).2.2.1 p.2 sxu sr := by
  let Q := (NormSt k × ℚ) × ℚ
  have hst : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hinp : Computable (fun q : Q ↦ q.1.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp hst)
  have hC0 : Computable (fun q : Q ↦ q.1.1.1.1.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp hinp))
  have hε0 : Computable (fun q : Q ↦ q.1.1.1.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hinp))
  have hcand0 : Computable (fun q : Q ↦ decodeNormCand k q.1.1.2) :=
    (computable_decodeNormCand k).comp (Computable.snd.comp hst)
  have hp0 : Computable (fun q : Q ↦ (decodeNormCand k q.1.1.2).1.1) :=
    Computable.fst.comp (Computable.fst.comp hcand0)
  have hq0 : Computable (fun q : Q ↦ (decodeNormCand k q.1.1.2).1.2) :=
    Computable.snd.comp (Computable.fst.comp hcand0)
  have ht0 : Computable (fun q : Q ↦ (decodeNormCand k q.1.1.2).2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hcand0))
  have hsu0 : Computable (fun q : Q ↦ q.1.2) := Computable.snd.comp Computable.fst
  have hsxu0 : Computable (fun q : Q ↦ q.2) := Computable.snd
  have hmap : Computable₂ fun (q : Q) (sr : ℚ) ↦
      testNormBounds q.1.1.1.1.2.1.1 q.1.1.1.1.2.2.2 (decodeNormCand k q.1.1.2).1.1
        (decodeNormCand k q.1.1.2).1.2 (decodeNormCand k q.1.1.2).2.2.1 q.1.2 q.2 sr :=
    Computable₂.mk <| (computable_testNormBounds.comp
      ((hC0.comp Computable.fst).pair ((hε0.comp Computable.fst).pair
        ((hp0.comp Computable.fst).pair ((hq0.comp Computable.fst).pair
          ((ht0.comp Computable.fst).pair ((hsu0.comp Computable.fst).pair
            ((hsxu0.comp Computable.fst).pair Computable.snd)))))))).of_eq fun _ ↦ rfl
  exact (((partrec_normTestStep_sr k).comp hst).map hmap).of_eq fun _ ↦ rfl

private lemma partrec_normTestStep (k : ℕ) : Partrec₂ (normTestStep k) :=
  (partrec_normTestStep_su k).bind
    (((partrec_normTestStep_sxu k).comp Computable.fst).bind (partrec_normTestStep_inner k))

/-- For every generator count `k : ℕ`, `uniformReducedNormApprox k` is partial recursive. -/
theorem partrec_uniformReducedNormApprox (k : ℕ) : Partrec (uniformReducedNormApprox k) := by
  have hrfind : Partrec fun it : (Nat.Partrec.Code × (ℕ × ℕ) × FormalComb (Fin k) × ℚ) ×
      List (Fin k) ↦
      (Nat.rfind (normTestStep k it)).map fun n ↦ (decodeNormCand k n).1 :=
    (Partrec.rfind (partrec_normTestStep k)).map
      ((Computable.fst.comp (computable_decodeNormCand k)).comp Computable.snd).to₂
  exact (((partrec_invTableByCode k).comp Computable.fst).bind hrfind.to₂).of_eq fun _ ↦
    (uniformReducedNormApprox_def k _).symm

/-- **Correctness of the Uniform Norm Algorithm** (`RD.tex` line 229): for any group $G$, symmetric
generating valuation `val : Fin k → G`, word-problem decision map `wp`, `Nat.Partrec.Code` `c`
computing `wp`, natural rapid-decay constants `(C, s)`, `x : FormalComb (Fin k)`, and `ε > 0`,
`uniformReducedNormApprox k (c, (C, s), x, ε)` halts and outputs a rational interval `[a, b]` of
width `< ε` containing $\|x\|_r$. -/
theorem uniformReducedNormApprox_spec {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    {c : Nat.Partrec.Code}
    (hc : ∀ w : List (Fin k), Encodable.encode (wp w) ∈ c.eval (Encodable.encode w))
    {C s : ℕ} (hRD : Group.IsRapidDecayConstantPair (Set.range val) (C : ℝ) (s : ℝ))
    (x : FormalComb (Fin k)) {ε : ℚ} (hε : 0 < ε) :
    ∃ ab ∈ uniformReducedNormApprox k (c, (C, s), x, ε),
      ab.1 ≤ ab.2 ∧ ab.2 - ab.1 < ε ∧
        ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ ∈
          Set.Icc (ab.1 : ℝ) (ab.2 : ℝ) := by
  set tbl₀ : List (Fin k) := (List.finRange k).map (invLetterByWP k wp)
  have hinv_tbl₀ : invFromTable tbl₀ = invLetterByWP k wp :=
    funext (invFromTable_map_finRange (invLetterByWP k wp))
  set N : ℝ := ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖
  have hN_nn : 0 ≤ N := norm_nonneg _
  have hε_real : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
  let b : ℕ → Bool := fun n ↦
    let cand := decodeNormCand k n
    testNormBounds C ε cand.1.1 cand.1.2 cand.2.2.1
      (sobolevNormSqByWP k wp cand.2.1 0)
      (sobolevNormSqByWP k wp (mulFormalComb x cand.2.1) 0)
      (sobolevNormSqByWP k wp (certResidual (invLetterByWP k wp) cand.2.2.1 x cand.2.2.2) s)
  obtain ⟨p, hp_gt, hp_lt⟩ := exists_rat_btwn (show N - (ε : ℝ) / 2 < N by linarith)
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show N < N + (ε : ℝ) / 2 by linarith)
  have hq_pos : 0 < q := Rat.cast_pos.mp (hN_nn.trans_lt hq_gt)
  have hp_le_q : p ≤ q := Rat.cast_le.mp (hp_lt.le.trans hq_gt.le)
  have hqp_lt_ε : q - p < ε :=
    Rat.cast_lt (K := ℝ).mp (by push_cast; linarith only [hq_lt, hp_gt])
  obtain ⟨u, hu_spec⟩ : ∃ u : FormalComb (Fin k),
      p < 0 ∨ (0 < sobolevNormSqByWP k wp u 0 ∧
        p ^ 2 * sobolevNormSqByWP k wp u 0 < sobolevNormSqByWP k wp (mulFormalComb x u) 0) := by
    rcases (rat_lt_norm_reducedGroupCStar_iff hS hwp x p).mp hp_lt with hp_neg | ⟨u, hu1, hu2⟩
    · exact ⟨[], Or.inl hp_neg⟩
    · exact ⟨u, Or.inr ⟨hu1, hu2⟩⟩
  obtain ⟨t, w, ht_pos, ht_lt_q, hcert⟩ :=
    (norm_reducedGroupCStar_lt_rat_iff_exists_cert hS hwp hRD x hq_pos).mp hq_gt
  let cand₀ : NormCand k := ((p, q), u, t, w)
  let n_wit : ℕ := @Encodable.encode (NormCand k) Primcodable.toEncodable cand₀
  have hcand_wit : decodeNormCand k n_wit = cand₀ := by
    simp [decodeNormCand, n_wit, @Encodable.encodek (NormCand k) Primcodable.toEncodable]
  have hb_wit : b n_wit = true := by
    dsimp only [b]
    rw [hcand_wit]
    exact decide_eq_true ⟨hp_le_q, hqp_lt_ε, hq_pos, hu_spec, ht_pos, ht_lt_q, hcert⟩
  have hex_b : ∃ n, b n = true := ⟨n_wit, hb_wit⟩
  let n₀ := Nat.find hex_b
  have hn₀_true : b n₀ = true := Nat.find_spec hex_b
  have hn₀_min : ∀ m < n₀, b m = false :=
    fun m hm ↦ Bool.eq_false_iff.mpr (Nat.find_min hex_b hm)
  have hstep_eq : normTestStep k ((c, (C, s), x, ε), tbl₀) =
      (fun n ↦ Part.some (b n) : ℕ →. Bool) := funext fun n ↦ by
    dsimp only [normTestStep, b]
    rw [hinv_tbl₀, sobolevNormSqByCode_eq_some hc, sobolevNormSqByCode_eq_some hc,
      sobolevNormSqByCode_eq_some hc]
    simp
  have hrfind_mem : n₀ ∈ Nat.rfind (fun n ↦ Part.some (b n) : ℕ →. Bool) :=
    (Nat.mem_rfind (p := (fun n ↦ Part.some (b n) : ℕ →. Bool))).mpr
      ⟨by simp [hn₀_true], fun {m} hm ↦ by simp [hn₀_min m hm]⟩
  have hout_mem : (decodeNormCand k n₀).1 ∈ uniformReducedNormApprox k (c, (C, s), x, ε) := by
    rw [uniformReducedNormApprox_def, invTableByCode_eq_some hc, Part.bind_some, hstep_eq]
    exact (Part.mem_map_iff _).mpr ⟨n₀, hrfind_mem, rfl⟩
  obtain ⟨h_le, h_len, h_qpos, h_low, h_tpos, h_tlt, h_up⟩ := of_decide_eq_true hn₀_true
  have hlo : ((decodeNormCand k n₀).1.1 : ℝ) < N :=
    (rat_lt_norm_reducedGroupCStar_iff hS hwp x (decodeNormCand k n₀).1.1).mpr
      (h_low.imp id fun ⟨h1, h2⟩ ↦ ⟨(decodeNormCand k n₀).2.1, h1, h2⟩)
  have hhi : N < ((decodeNormCand k n₀).1.2 : ℝ) :=
    (norm_reducedGroupCStar_lt_rat_iff_exists_cert hS hwp hRD x h_qpos).mpr
      ⟨(decodeNormCand k n₀).2.2.1, (decodeNormCand k n₀).2.2.2, h_tpos, h_tlt, h_up⟩
  exact ⟨(decodeNormCand k n₀).1, hout_mem, h_le, h_len, hlo.le, hhi.le⟩

end UniformNormAlgorithm

/-! ### 3. Main Theorems and Intended-Domain Non-Vacuity Witness -/

section MainTheorems

/-- For any finite `Primcodable` symmetric generating valuation `val : S → G` with solvable word
problem and rapid decay (`Group.HasRapidDecayFor (Set.range val)`), the reduced $C^*_r(G)$-norm is
computable on `val`. -/
theorem hasComputableReducedNormOn_of_hasRapidDecayFor {S G : Type*} [Group G]
    [Finite S] [Primcodable S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    (hwp : HasSolvableWordProblemOn val)
    (hRD : Group.HasRapidDecayFor (Set.range val)) :
    HasComputableReducedNormOn val := by
  obtain ⟨k, val', wp, _, hrange, hS', hwp_eq, hdec, _, _⟩ := exists_fin_wordProblem_bridge hS hwp
  rw [hasComputableReducedNormOn_iff_of_isSymmetricGeneratingSet hS hS',
    hasComputableReducedNormOn_iff_partrec]
  obtain ⟨c, hc_eval⟩ := Nat.Partrec.Code.exists_code.mp hdec
  have hc : ∀ w : List (Fin k), Encodable.encode (wp w) ∈ c.eval (Encodable.encode w) :=
    fun w ↦ by rw [hc_eval]; simp [Encodable.encodek]
  obtain ⟨C, s, hRD_pair⟩ := (Group.hasRapidDecayFor_iff_nat (Set.range val')).mp (hrange ▸ hRD)
  refine ⟨fun p ↦ uniformReducedNormApprox k (c, (C, s), p.1, p.2),
    (partrec_uniformReducedNormApprox k).comp
      ((Computable.const c).pair ((Computable.const (C, s)).pair Computable.id)),
    fun x ε hε ↦ uniformReducedNormApprox_spec hS' hwp_eq hc hRD_pair x hε⟩

/-- **Main Theorem**: if $G$ is a finitely generated group with Property RD and solvable word
problem, then the norm on $C^*_r(G)$ is computable. -/
theorem hasComputableReducedNorm_of_hasPropertyRD {G : Type*} [Group G] [Group.FG G]
    [Group.HasPropertyRD G] (hwp : HasSolvableWordProblem G) :
    HasComputableReducedNorm G := by
  rw [hasComputableReducedNorm_iff_forall]
  intro S _ _ val hS
  exact hasComputableReducedNormOn_of_hasRapidDecayFor hS
    ((hasSolvableWordProblem_iff_forall.mp hwp) val hS)
    ((Group.hasPropertyRD_iff_forall_isSymmetricGeneratingSet G).mp ‹Group.HasPropertyRD G›
      (Set.range val) (Set.finite_range val) hS)

/-- For any finitely generated group $G$ with Property RD (`RD.tex` Abstract, line 149), the norm on
$C^*_r(G)$ is computable if and only if $G$ has solvable word problem. -/
theorem hasComputableReducedNorm_iff_hasSolvableWordProblem {G : Type*} [Group G] [Group.FG G]
    [Group.HasPropertyRD G] :
    HasComputableReducedNorm G ↔ HasSolvableWordProblem G :=
  ⟨hasSolvableWordProblem_of_hasComputableReducedNorm,
    hasComputableReducedNorm_of_hasPropertyRD⟩

/-- Every finitely generated free group `FreeGroup α` over a finite `Primcodable` alphabet has
solvable word problem. -/
theorem hasSolvableWordProblem_freeGroup {α : Type*} [Finite α] [Primcodable α] :
    HasSolvableWordProblem (FreeGroup α) := by
  let val : α × Bool → FreeGroup α := fun p ↦ FreeGroup.mk [p]
  have hrange : Set.range val = Set.range (FreeGroup.of : α → FreeGroup α) ∪
      (Set.range (FreeGroup.of : α → FreeGroup α))⁻¹ := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_inv, val]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      cases b
      · exact Or.inr ⟨a, by simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]⟩
      · exact Or.inl ⟨a, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨a, hx⟩)
      · exact ⟨(a, true), rfl⟩
      · exact ⟨(a, false), by
          rw [← inv_inv x, ← hx]
          simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]⟩
  have hS : Group.IsSymmetricGeneratingSet (Set.range val) :=
    hrange ▸ FreeGroup.isSymmetricGeneratingSet_range_of_union_inv α
  have heval : ∀ w : List (α × Bool), evalWord val w = FreeGroup.mk w := fun w ↦ by
    induction w with
    | nil => rw [evalWord_nil, FreeGroup.one_eq_mk]
    | cons p w ih => rw [evalWord_cons, ih, FreeGroup.mul_mk, List.singleton_append]
  rw [hasSolvableWordProblem_iff_of_isSymmetricGeneratingSet hS, hasSolvableWordProblemOn_iff]
  have hpred : PrimrecPred fun w : List (α × Bool) ↦ FreeGroup.mk w = 1 :=
    Primrec.eq.comp FreeGroup.primrec_mk (Primrec.const 1)
  exact hpred.computablePred.of_eq fun w ↦ by rw [heval]

/-- Unconditional computability of the reduced $C^*_r(\mathbb{F}_2)$-norm on the non-abelian free
group `FreeGroup (Fin 2)`. -/
theorem hasComputableReducedNorm_freeGroup_fin_two :
    HasComputableReducedNorm (FreeGroup (Fin 2)) :=
  let _ : Group.FG (FreeGroup (Fin 2)) := Group.HasPropertyRD.fg (FreeGroup (Fin 2))
  hasComputableReducedNorm_of_hasPropertyRD hasSolvableWordProblem_freeGroup

/-- Joint intended-domain non-vacuity witness: `FreeGroup (Fin 2)` simultaneously satisfies finite
generation, Property RD, solvability of the word problem, computability of the $C^*_r$-norm, and
non-commutativity. -/
theorem nonvacuity_freeGroup_fin_two :
    Group.FG (FreeGroup (Fin 2)) ∧
    Group.HasPropertyRD (FreeGroup (Fin 2)) ∧
    HasSolvableWordProblem (FreeGroup (Fin 2)) ∧
    HasComputableReducedNorm (FreeGroup (Fin 2)) ∧
    ¬ ∀ x y : FreeGroup (Fin 2), x * y = y * x := by
  refine ⟨Group.HasPropertyRD.fg (FreeGroup (Fin 2)), inferInstance,
    hasSolvableWordProblem_freeGroup, hasComputableReducedNorm_freeGroup_fin_two, ?_⟩
  intro hcomm
  have h := congrArg FreeGroup.toWord
    (hcomm (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)))
  simp [FreeGroup.toWord_mul, FreeGroup.toWord_of] at h

end MainTheorems

end Papers.arxiv_2610_05990

end
