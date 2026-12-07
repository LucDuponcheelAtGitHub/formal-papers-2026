module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_26337.ProofTheory.Defs
import «Papers».arxiv_2609_26337.Completeness
import «Papers».arxiv_2609_26337.KleeneEvaluation
import «Papers».arxiv_2609_26337.SearchTree
import «Papers».arxiv_2609_26337.Soundness
import «Papers».arxiv_2609_26337.WellFoundedSemantics

/-!
# Cut-Elimination and Cut-Restriction for $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$

This module formalizes Section 7 (`cut-elimination.tex`) of the paper, proving elementary-cut
completeness and cut-restriction for stratified definitions (`thm_ec_completeness`,
`thm_cut_restriction`) as well as cut-free completeness and full cut-elimination for positive
definitions (`thm_cut_free_completeness`, `thm_cut_elimination`).

## Main declarations

- `Papers.arxiv_2609_26337.FOIDDef.IsPositive.not_isElementaryCutFormula`,
  `Papers.arxiv_2609_26337.InfDerivation.isECDerivation_iff_isCutFree_of_isPositive`,
  `Papers.arxiv_2609_26337.FOIDSequent.isECInfProvable_iff_isCutFreeInfProvable_of_isPositive`:
  Equivalence of elementary-cut derivations/provability and cut-free derivations/provability
  for positive $\mathrm{FO(ID)}$-definitions.
- `Papers.arxiv_2609_26337.thm_ec_completeness`: Elementary-cut completeness of
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ for sequents with stratified definitions.
- `Papers.arxiv_2609_26337.thm_cut_restriction`: Cut-restriction of
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ to elementary cuts for stratified definitions.
- `Papers.arxiv_2609_26337.thm_cut_free_completeness`: Cut-free completeness of
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ for sequents with positive definitions.
- `Papers.arxiv_2609_26337.thm_cut_elimination`: Cut-elimination for
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ on sequents with positive definitions.

## Source correspondence

- `cut-elimination.tex`: Section 7, Theorems 7.1, 7.2, 7.4, and 7.5, Definition 7.3, and
  lines 45–49, 64–65.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Section 1: Positive Definitions and Cut-Free / Elementary-Cut Equivalence -/

/-- A positive $\mathrm{FO(ID)}$-definition admits no elementary cut formulas, since no predicate
symbol occurs negatively in the body of any rule (`cut-elimination.tex` lines 64–65). -/
theorem FOIDDef.IsPositive.not_isElementaryCutFormula {Φ : FOIDDef} (hpos : Φ.IsPositive)
    (φ : FOFormula) : ¬ Φ.IsElementaryCutFormula φ := by
  rintro ⟨Q, hQ, _, _⟩
  rcases FOIDDef.mem_negBodyPreds.mp hQ with ⟨r, hr, hQneg⟩
  have hrb := (FOIDDef.isPositive_iff Φ).mp hpos r hr
  rw [FOFormula.negPreds_eq_empty_of_isPositiveBody hrb] at hQneg
  exact Finset.notMem_empty Q hQneg

/-- Over a positive definition $\Phi$, an $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivation is an
elementary-cut derivation if and only if it is cut-free (`cut-elimination.tex` lines 64–65). -/
theorem InfDerivation.isECDerivation_iff_isCutFree_of_isPositive {Node : Type*}
    {D : InfDerivation Node} {Φ : FOIDDef} (hpos : Φ.IsPositive) :
    D.IsECDerivation Φ ↔ D.IsCutFree := by
  refine ⟨fun hec n hcut ↦ ?_, fun hcf ↦ hcf.isECDerivation Φ⟩
  dsimp only [InfDerivation.rule] at hcut
  rcases Option.map_eq_some_iff.mp hcut with ⟨app, happ, hrule⟩
  cases app with
  | cut Φ' Γ Δ φ => exact hpos.not_isElementaryCutFormula φ (hec n Φ' Γ Δ φ happ)
  | _ => cases hrule

/-- For any $\mathrm{FO(ID)}$-sequent with a positive definition, EC-provability in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$ is equivalent to cut-free provability
(`cut-elimination.tex` lines 64–65). -/
theorem FOIDSequent.isECInfProvable_iff_isCutFreeInfProvable_of_isPositive {S : FOIDSequent}
    (hpos : S.defn.IsPositive) :
    S.IsECInfProvable ↔ S.IsCutFreeInfProvable := by
  refine ⟨fun ⟨Node, D, hproof, hec⟩ ↦ ?_, fun ⟨Node, D, hproof, hcf⟩ ↦ ?_⟩
  · exact ⟨Node, D, hproof, (D.isECDerivation_iff_isCutFree_of_isPositive hpos).mp hec⟩
  · exact ⟨Node, D, hproof, hcf.isECDerivation S.defn⟩

/-! ### Section 2: Term Congruence and Quotient Context Along an Infinite EC-Branch -/

section ECBranchTheory

private theorem fresh_sup_add_not_mem (B : Finset ObjSym) {k : ℕ} (hk : 1 ≤ k) :
    B.sup id + k ∉ B := fun hmem ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) (Finset.le_sup (f := id) hmem))

private def isQFForm : FOFormula → Prop
  | .top | .bot | .eq _ _ | .atom _ _ => True
  | .neg φ => isQFForm φ
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => isQFForm φ ∧ isQFForm ψ
  | .all _ _ | .ex _ _ => False

private theorem isQFForm.to_isQuantifierFree {φ : FOFormula} (h : isQFForm φ) :
    φ.IsQuantifierFree := by
  induction φ with
  | top => exact FOFormula.isQuantifierFree_top
  | bot => exact FOFormula.isQuantifierFree_bot
  | eq t s => exact FOFormula.isQuantifierFree_eq t s
  | atom P args => exact FOFormula.isQuantifierFree_atom P args
  | neg ψ ih => exact (FOFormula.isQuantifierFree_neg ψ).mpr (ih h)
  | conj ψ χ ih₁ ih₂ => exact (FOFormula.isQuantifierFree_conj ψ χ).mpr ⟨ih₁ h.1, ih₂ h.2⟩
  | disj ψ χ ih₁ ih₂ => exact (FOFormula.isQuantifierFree_disj ψ χ).mpr ⟨ih₁ h.1, ih₂ h.2⟩
  | imp ψ χ ih₁ ih₂ => exact (FOFormula.isQuantifierFree_imp ψ χ).mpr ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ _ | ex _ _ => exact False.elim h

private theorem isQFForm_subst {φ : FOFormula} (hqf : isQFForm φ) (x : ObjSym) (t : FOTerm) :
    isQFForm (φ.subst x t) := by
  induction φ with
  | top | bot | eq _ _ | atom _ _ => exact trivial
  | neg ψ ih => exact ih hqf
  | conj ψ χ ih₁ ih₂ => exact ⟨ih₁ hqf.1, ih₂ hqf.2⟩
  | disj ψ χ ih₁ ih₂ => exact ⟨ih₁ hqf.1, ih₂ hqf.2⟩
  | imp ψ χ ih₁ ih₂ => exact ⟨ih₁ hqf.1, ih₂ hqf.2⟩
  | all _ _ | ex _ _ => exact False.elim hqf

private inductive ECTermSim {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched) :
    FOTerm → FOTerm → Prop
  | base {t s : FOTerm} (h : FOFormula.eq t s ∈ limitLhs π) : ECTermSim π t s
  | refl (t : FOTerm) : ECTermSim π t t
  | symm {t s : FOTerm} (h : ECTermSim π t s) : ECTermSim π s t
  | trans {t s u : FOTerm} (h₁ : ECTermSim π t s) (h₂ : ECTermSim π s u) : ECTermSim π t u
  | cong (f : FuncSym) {ts ss : Fin f.arity → FOTerm}
      (h : ∀ i, ECTermSim π (ts i) (ss i)) : ECTermSim π (.app f ts) (.app f ss)

private theorem substPair_of_single {φ : FOFormula}
    {x y : ObjSym} (hy : y ∉ φ.freeObjs) (u v : FOTerm) :
    φ.substPair x u y v = φ.subst x u := by
  rw [FOFormula.substPair_def, FOFormula.subst]
  refine FOFormula.simulSubst_congr_freeObjs fun z hz ↦ ?_
  by_cases hzx : z = x
  · subst hzx; simp [substPairMap]
  · have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
    simp [substPairMap, hzx, hzy]

private theorem subst_substPair_fresh {φ : FOFormula} (hqf : isQFForm φ)
    {x y : ObjSym} (hxy : x ≠ y) (hy : y ∉ φ.freeObjs) (u v : FOTerm) :
    (φ.subst x (.var y)).substPair x u y v = φ.subst x v := by
  rw [FOFormula.substPair_def, FOFormula.subst, FOFormula.subst,
    FOFormula.simulSubst_simulSubst_of_isQuantifierFree hqf.to_isQuantifierFree]
  refine FOFormula.simulSubst_congr_freeObjs fun z hz ↦ ?_
  by_cases hzx : z = x
  · subst hzx; simp [substPairMap, hxy.symm]
  · have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
    simp [substPairMap, hzx, hzy]

private def ecTupleInterp {k : ℕ} (ts ss : Fin k → FOTerm) (m : ℕ) (i : Fin k) : FOTerm :=
  if i.1 < m then ss i else ts i

private theorem ecTupleInterp_zero {k : ℕ} (ts ss : Fin k → FOTerm) :
    ecTupleInterp ts ss 0 = ts := by
  funext i; simp [ecTupleInterp]

private theorem ecTupleInterp_full {k : ℕ} (ts ss : Fin k → FOTerm) :
    ecTupleInterp ts ss k = ss := by
  funext i; simp [ecTupleInterp, i.2]

private def ecTupleTemplate {k : ℕ} (ts ss : Fin k → FOTerm) (m : ℕ) (z : ObjSym)
    (i : Fin k) : FOTerm :=
  if i.1 = m then .var z else ecTupleInterp ts ss m i

private theorem subst_subst_tupleTemplate {φ : FOFormula} (hqf : isQFForm φ)
    {x z : ObjSym} (hzφ : z ∉ φ.freeObjs)
    {f : FuncSym} (hf : f.arity ≠ 0) {ts ss : Fin f.arity → FOTerm}
    (hzts : ∀ i, z ∉ (ts i).freeObjs) (hzss : ∀ i, z ∉ (ss i).freeObjs)
    {m : ℕ} (hm : m < f.arity) :
    ((φ.subst x (.app f (ecTupleTemplate ts ss m z))).subst z (ts ⟨m, hm⟩) =
        φ.subst x (.app f (ecTupleInterp ts ss m))) ∧
    ((φ.subst x (.app f (ecTupleTemplate ts ss m z))).subst z (ss ⟨m, hm⟩) =
        φ.subst x (.app f (ecTupleInterp ts ss (m + 1)))) := by
  have hkeep : ∀ i u, (ecTupleInterp ts ss m i).subst z u = ecTupleInterp ts ss m i := by
    intro i u
    dsimp only [ecTupleInterp]
    split_ifs
    · exact FOTerm.subst_of_not_mem_freeObjs (hzss i) u
    · exact FOTerm.subst_of_not_mem_freeObjs (hzts i) u
  have hsub1 : (fun i ↦ (ecTupleTemplate ts ss m z i).subst z (ts ⟨m, hm⟩)) =
      ecTupleInterp ts ss m := by
    funext i; dsimp only [ecTupleTemplate]
    by_cases him : i.1 = m
    · have hieq : i = ⟨m, hm⟩ := Fin.ext him
      subst hieq; simp [ecTupleInterp]
    · simp [him, hkeep]
  have hsub2 : (fun i ↦ (ecTupleTemplate ts ss m z i).subst z (ss ⟨m, hm⟩)) =
      ecTupleInterp ts ss (m + 1) := by
    funext i; dsimp only [ecTupleTemplate]
    by_cases him : i.1 = m
    · have hieq : i = ⟨m, hm⟩ := Fin.ext him
      subst hieq; simp [ecTupleInterp]
    · have hlt_iff : i.1 < m ↔ i.1 < m + 1 := by omega
      rw [ite_eq_right him, hkeep]; dsimp only [ecTupleInterp]
      exact ite_congr (propext hlt_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  constructor <;>
  · rw [FOFormula.subst, FOFormula.subst, FOFormula.subst,
      FOFormula.simulSubst_simulSubst_of_isQuantifierFree hqf.to_isQuantifierFree]
    refine FOFormula.simulSubst_congr_freeObjs fun w hw ↦ ?_
    by_cases hwx : w = x
    · subst hwx
      simp only [Function.update_self, FOTerm.simulSubst_app_of_arity_ne_zero hf]
      change FOTerm.app f (fun i ↦ (ecTupleTemplate ts ss m z i).subst z _) = _
      first | rw [hsub1] | rw [hsub2]
    · have hwz : w ≠ z := fun h ↦ hzφ (h ▸ hw)
      simp [hwx, hwz]

private theorem ecTermSim_subst_iff_of_isQFForm {S : FOIDSequent}
    {AllowCut : FOFormula → Prop} {sched : ℕ → ScheduleElem S.defn AllowCut}
    {π : ℕ → SearchNode S AllowCut sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {u v : FOTerm} (hsim : ECTermSim π u v) :
    ∀ (φ : FOFormula), isQFForm φ → ∀ (x : ObjSym),
      (φ.subst x u ∈ limitLhs π ↔ φ.subst x v ∈ limitLhs π) ∧
      (φ.subst x u ∈ limitRhs π ↔ φ.subst x v ∈ limitRhs π) := by
  induction hsim with
  | base heq =>
    rename_i t s
    intro φ hqf x
    let y : ObjSym := (insert x φ.freeObjs).sup id + 1
    have hyx : y ≠ x := Nat.ne_of_gt (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_insert_self x φ.freeObjs)))
    have hyφ : y ∉ φ.freeObjs := fun h ↦ fresh_sup_add_not_mem (insert x φ.freeObjs) le_rfl
      (Finset.mem_insert_of_mem h)
    have h1L : φ.substPair x t y s = φ.subst x t := substPair_of_single hyφ t s
    have h2L : φ.substPair x s y t = φ.subst x s := substPair_of_single hyφ s t
    have h3L : (φ.subst x (.var y)).substPair x t y s = φ.subst x s :=
      subst_substPair_fresh hqf hyx.symm hyφ t s
    have h4L : (φ.subst x (.var y)).substPair x s y t = φ.subst x t :=
      subst_substPair_fresh hqf hyx.symm hyφ s t
    have hqf' := (isQFForm_subst hqf x (.var y)).to_isQuantifierFree
    refine ⟨⟨fun hL ↦ ?_, fun hL ↦ ?_⟩, ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩⟩
    · rw [← h2L]
      exact limitLhs_eqL_of_isQuantifierFree hfair hbr hyx.symm hqf.to_isQuantifierFree heq
        (h1L ▸ hL)
    · rw [← h4L]
      exact limitLhs_eqL_of_isQuantifierFree hfair hbr hyx.symm hqf' heq (h3L ▸ hL)
    · rw [← h2L]
      exact limitRhs_eqL_of_isQuantifierFree hfair hbr hyx.symm hqf.to_isQuantifierFree heq
        (h1L ▸ hR)
    · rw [← h4L]
      exact limitRhs_eqL_of_isQuantifierFree hfair hbr hyx.symm hqf' heq (h3L ▸ hR)
  | refl _ => intro φ _ x; exact ⟨Iff.rfl, Iff.rfl⟩
  | symm _ ih =>
    intro φ hqf x
    exact ⟨(ih φ hqf x).1.symm, (ih φ hqf x).2.symm⟩
  | trans _ _ ih₁ ih₂ =>
    intro φ hqf x
    exact ⟨(ih₁ φ hqf x).1.trans (ih₂ φ hqf x).1, (ih₁ φ hqf x).2.trans (ih₂ φ hqf x).2⟩
  | cong f hargs ih =>
    rename_i ts ss
    intro φ hqf x
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf ts, FOTerm.eq_var_of_arity_eq_zero hf ss]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · suffices ∀ m ≤ f.arity,
          (φ.subst x (.app f ts) ∈ limitLhs π ↔
            φ.subst x (.app f (ecTupleInterp ts ss m)) ∈ limitLhs π) ∧
          (φ.subst x (.app f ts) ∈ limitRhs π ↔
            φ.subst x (.app f (ecTupleInterp ts ss m)) ∈ limitRhs π) by
        simpa only [ecTupleInterp_full] using this f.arity le_rfl
      let B : Finset ObjSym := φ.freeObjs ∪
        Finset.univ.biUnion fun i : Fin f.arity ↦ (ts i).freeObjs ∪ (ss i).freeObjs
      let z : ObjSym := B.sup id + 1
      have hz_not : z ∉ B := fresh_sup_add_not_mem B le_rfl
      have hzφ : z ∉ φ.freeObjs := fun h ↦ hz_not (Finset.mem_union_left _ h)
      have hzts : ∀ i, z ∉ (ts i).freeObjs := fun i h ↦
        hz_not (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ h⟩))
      have hzss : ∀ i, z ∉ (ss i).freeObjs := fun i h ↦
        hz_not (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h⟩))
      intro m hm
      induction m with
      | zero => rw [ecTupleInterp_zero]; exact ⟨Iff.rfl, Iff.rfl⟩
      | succ m ihm =>
        have hm_lt : m < f.arity := Nat.lt_of_succ_le hm
        obtain ⟨ihL, ihR⟩ := ihm (Nat.le_of_lt hm_lt)
        let ψ := φ.subst x (.app f (ecTupleTemplate ts ss m z))
        have hψ_qf : isQFForm ψ :=
          isQFForm_subst hqf x (.app f (ecTupleTemplate ts ss m z))
        obtain ⟨hsub1, hsub2⟩ := subst_subst_tupleTemplate hqf hzφ hf hzts hzss hm_lt
        obtain ⟨hstepL, hstepR⟩ := ih ⟨m, hm_lt⟩ ψ hψ_qf z
        rw [hsub1, hsub2] at hstepL hstepR
        exact ⟨ihL.trans hstepL, ihR.trans hstepR⟩

private theorem not_ecTermSim_of_mem_limitRhs_eq {S : FOIDSequent}
    {AllowCut : FOFormula → Prop} {sched : ℕ → ScheduleElem S.defn AllowCut}
    {π : ℕ → SearchNode S AllowCut sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {u v : FOTerm}
    (hR : FOFormula.eq u v ∈ limitRhs π) : ¬ ECTermSim π u v := by
  intro hsim
  let x : ObjSym := v.freeObjs.sup id + 1
  have hx : x ∉ v.freeObjs := fresh_sup_add_not_mem v.freeObjs le_rfl
  let φ : FOFormula := .eq (.var x) v
  have h1 : φ.subst x u = .eq u v := by
    simp [φ, FOTerm.subst_of_not_mem_freeObjs hx]
  have h2 : φ.subst x v = .eq v v := by
    simp [φ, FOTerm.subst_of_not_mem_freeObjs hx]
  have hvv : FOFormula.eq v v ∈ limitRhs π := by
    rw [← h2]
    exact ((ecTermSim_subst_iff_of_isQFForm hfair hbr hsim φ trivial x).2).mp (h1 ▸ hR)
  exact eq_self_not_mem_limitRhs hbr v hvv

private theorem ecTermSim_atom_iff {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hfair : IsFairSchedule sched) (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {P : PredSym} {ts ss : Fin P.arity → FOTerm} (hargs : ∀ i, ECTermSim π (ts i) (ss i)) :
    (FOFormula.atom P ts ∈ limitLhs π ↔ FOFormula.atom P ss ∈ limitLhs π) ∧
    (FOFormula.atom P ts ∈ limitRhs π ↔ FOFormula.atom P ss ∈ limitRhs π) := by
  suffices ∀ m ≤ P.arity,
      (FOFormula.atom P ts ∈ limitLhs π ↔
        FOFormula.atom P (ecTupleInterp ts ss m) ∈ limitLhs π) ∧
      (FOFormula.atom P ts ∈ limitRhs π ↔
        FOFormula.atom P (ecTupleInterp ts ss m) ∈ limitRhs π) by
    simpa only [ecTupleInterp_full] using this P.arity le_rfl
  let B : Finset ObjSym :=
    Finset.univ.biUnion fun i : Fin P.arity ↦ (ts i).freeObjs ∪ (ss i).freeObjs
  let z : ObjSym := B.sup id + 1
  have hz_not : z ∉ B := fresh_sup_add_not_mem B le_rfl
  have hzts : ∀ i, z ∉ (ts i).freeObjs := fun i h ↦
    hz_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ h⟩)
  have hzss : ∀ i, z ∉ (ss i).freeObjs := fun i h ↦
    hz_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h⟩)
  intro m hm
  induction m with
  | zero => rw [ecTupleInterp_zero]; exact ⟨Iff.rfl, Iff.rfl⟩
  | succ m ihm =>
    have hm_lt : m < P.arity := Nat.lt_of_succ_le hm
    obtain ⟨ihL, ihR⟩ := ihm (Nat.le_of_lt hm_lt)
    let ψ : FOFormula := .atom P (ecTupleTemplate ts ss m z)
    have hsub1 : ψ.subst z (ts ⟨m, hm_lt⟩) = .atom P (ecTupleInterp ts ss m) := by
      simp only [ψ, FOFormula.subst_atom, FOFormula.atom.injEq, heq_eq_eq, true_and]
      funext i; dsimp only [ecTupleTemplate]
      by_cases him : i.1 = m
      · have hieq : i = ⟨m, hm_lt⟩ := Fin.ext him
        subst hieq; simp [ecTupleInterp]
      · simp only [him, ↓reduceIte]; dsimp only [ecTupleInterp]
        split_ifs
        · exact FOTerm.subst_of_not_mem_freeObjs (hzss i) _
        · exact FOTerm.subst_of_not_mem_freeObjs (hzts i) _
    have hsub2 : ψ.subst z (ss ⟨m, hm_lt⟩) = .atom P (ecTupleInterp ts ss (m + 1)) := by
      simp only [ψ, FOFormula.subst_atom, FOFormula.atom.injEq, heq_eq_eq, true_and]
      funext i; dsimp only [ecTupleTemplate]
      by_cases him : i.1 = m
      · have hieq : i = ⟨m, hm_lt⟩ := Fin.ext him
        subst hieq; simp [ecTupleInterp]
      · have hlt_iff : i.1 < m ↔ i.1 < m + 1 := by omega
        rw [ite_eq_right him]; dsimp only [ecTupleInterp]
        by_cases h1 : i.1 < m
        · rw [ite_eq_left h1, ite_eq_left (hlt_iff.mp h1),
            FOTerm.subst_of_not_mem_freeObjs (hzss i)]
        · rw [ite_eq_right h1, ite_eq_right (mt hlt_iff.mpr h1),
            FOTerm.subst_of_not_mem_freeObjs (hzts i)]
    obtain ⟨hstepL, hstepR⟩ := ecTermSim_subst_iff_of_isQFForm hfair hbr
      (hargs ⟨m, hm_lt⟩) ψ trivial z
    rw [hsub1, hsub2] at hstepL hstepR
    exact ⟨ihL.trans hstepL, ihR.trans hstepR⟩

private def ecTermSetoid {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched) :
    Setoid FOTerm where
  r := ECTermSim π
  iseqv := ⟨ECTermSim.refl, fun h ↦ ECTermSim.symm h, fun h₁ h₂ ↦ ECTermSim.trans h₁ h₂⟩

private abbrev ECDom {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched) : Type :=
  Quotient (ecTermSetoid π)

private noncomputable def ecContext (S : FOIDSequent) {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched) :
    TwoValStruct (ECDom π) where
  voc := Set.univ
  interpFunc f q := Quotient.mk (ecTermSetoid π) (.app f fun i ↦ Quotient.out (q i))
  interpPred P q :=
    if P ∈ S.defn.defPreds then false
    else @decide (∃ ts : Fin P.arity → FOTerm,
      (∀ i, Quotient.mk (ecTermSetoid π) (ts i) = q i) ∧ FOFormula.atom P ts ∈ limitLhs π)
      (Classical.propDecidable _)

private theorem ecContext_interpFunc_mk (S : FOIDSequent) {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched)
    (f : FuncSym) (ts : Fin f.arity → FOTerm) :
    (ecContext S π).interpFunc f (fun i ↦ Quotient.mk (ecTermSetoid π) (ts i)) =
      Quotient.mk (ecTermSetoid π) (.app f ts) := by
  dsimp only [ecContext]
  refine Quotient.sound (ECTermSim.cong f fun i ↦ ?_)
  exact @Quotient.exact _ (ecTermSetoid π) _ _ (Quotient.out_eq _)

private theorem ec_eval_term_eq_quot (S : FOIDSequent) {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched)
    (t : FOTerm) :
    t.eval (ecContext S π).interpFunc = Quotient.mk (ecTermSetoid π) t := by
  induction t with
  | app f args ih =>
    change (ecContext S π).interpFunc f (fun i ↦ (args i).eval (ecContext S π).interpFunc) = _
    simp only [ih, ecContext_interpFunc_mk]

private theorem ecContext_interpPred_mk_of_not_mem (S : FOIDSequent)
    {AllowCut : FOFormula → Prop} {sched : ℕ → ScheduleElem S.defn AllowCut}
    {π : ℕ → SearchNode S AllowCut sched} (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {R : PredSym}
    (hR : R ∉ S.defn.defPreds) (ts : Fin R.arity → FOTerm) :
    (ecContext S π).interpPred R (fun i ↦ Quotient.mk (ecTermSetoid π) (ts i)) = true ↔
      FOFormula.atom R ts ∈ limitLhs π := by
  dsimp only [ecContext]
  rw [ite_eq_right hR, @decide_eq_true_iff _ (Classical.propDecidable _)]
  refine ⟨fun ⟨ss, hss, hmem⟩ ↦ ?_, fun hmem ↦ ⟨ts, fun _ ↦ rfl, hmem⟩⟩
  exact ((ecTermSim_atom_iff hfair hbr
    (fun i ↦ @Quotient.exact _ (ecTermSetoid π) _ _ (hss i))).1).mp hmem

/-! ### Section 3: Trace Segments, Kleene/Model Helpers, and Stratified Hintikka Lemma -/

private theorem ecModelsFO_eq_iff {D : Type*} {I : TwoValStruct D} {t s : FOTerm} :
    I.ModelsFO (.eq t s) ↔ t.eval I.interpFunc = s.eval I.interpFunc := by
  rw [TwoValStruct.modelsFO_iff]
  change (@ite _ (t.eval I.interpFunc = s.eval I.interpFunc) (Classical.propDecidable _)
    ThreeVal.t ThreeVal.f) = .t ↔ _
  by_cases h : t.eval I.interpFunc = s.eval I.interpFunc <;> simp [h]

private theorem ecModelsFO_atom_iff {D : Type*} {I : TwoValStruct D} {P : PredSym}
    {args : Fin P.arity → FOTerm} :
    I.ModelsFO (.atom P args) ↔
      I.interpPred P (fun i ↦ (args i).eval I.interpFunc) = true := by
  rw [TwoValStruct.modelsFO_iff, FOFormula.eval_atom, TwoValStruct.toThreeValStruct_interpPred,
    TwoValStruct.toThreeValStruct_interpFunc]
  cases I.interpPred P fun i ↦ (args i).eval I.interpFunc <;> simp

private theorem ecModelsFO_neg_iff {D : Type*} {I : TwoValStruct D} {φ : FOFormula} :
    I.ModelsFO (.neg φ) ↔ ¬ I.ModelsFO φ := by
  have hφ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct φ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, FOFormula.eval_neg]
  cases hv : φ.eval I.toThreeValStruct
  · decide
  · exact False.elim (hφ hv)
  · decide

private theorem ecModelsFO_conj_iff {D : Type*} {I : TwoValStruct D} {φ ψ : FOFormula} :
    I.ModelsFO (.conj φ ψ) ↔ I.ModelsFO φ ∧ I.ModelsFO ψ := by
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff,
    FOFormula.eval_conj]
  cases φ.eval I.toThreeValStruct <;> cases ψ.eval I.toThreeValStruct <;> decide

private theorem ecModelsFO_disj_iff {D : Type*} {I : TwoValStruct D} {φ ψ : FOFormula} :
    I.ModelsFO (.disj φ ψ) ↔ I.ModelsFO φ ∨ I.ModelsFO ψ := by
  have hφ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct φ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  have hψ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct ψ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff,
    FOFormula.eval_disj]
  cases hv₁ : φ.eval I.toThreeValStruct <;> cases hv₂ : ψ.eval I.toThreeValStruct
  all_goals first | exact False.elim (hφ hv₁) | exact False.elim (hψ hv₂) | decide

private theorem ecModelsFO_imp_iff {D : Type*} {I : TwoValStruct D} {φ ψ : FOFormula} :
    I.ModelsFO (.imp φ ψ) ↔ (I.ModelsFO φ → I.ModelsFO ψ) := by
  have hφ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct φ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  have hψ := FOFormula.isTwoValued_eval_of_allPreds I.toThreeValStruct ψ
    fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _
  rw [TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff, TwoValStruct.modelsFO_iff,
    FOFormula.eval_imp]
  cases hv₁ : φ.eval I.toThreeValStruct <;> cases hv₂ : ψ.eval I.toThreeValStruct
  all_goals first | exact False.elim (hφ hv₁) | exact False.elim (hψ hv₂) | decide

private theorem ecModelsFO_all_iff {D : Type*} {I : TwoValStruct D} {x : ObjSym}
    {φ : FOFormula} :
    I.ModelsFO (.all x φ) ↔ ∀ a : D, (I.updateObj x a).ModelsFO φ := by
  rw [TwoValStruct.modelsFO_iff]
  change ThreeVal.infT { v | ∃ a : D, v = φ.eval (I.toThreeValStruct.updateObj x a) } = .t ↔ _
  rw [ThreeVal.infT_eq_t_iff]
  constructor
  · rintro ⟨hnf, hnu⟩ a
    rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj]
    cases hv : φ.eval (I.toThreeValStruct.updateObj x a)
    · exact False.elim (hnf ⟨a, hv.symm⟩)
    · exact False.elim (hnu ⟨a, hv.symm⟩)
    · rfl
  · intro h
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha⟩ <;>
      (have ht := h a
       rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj] at ht
       rw [ht] at ha; cases ha)

private theorem ecModelsFO_ex_iff {D : Type*} {I : TwoValStruct D} {x : ObjSym}
    {φ : FOFormula} :
    I.ModelsFO (.ex x φ) ↔ ∃ a : D, (I.updateObj x a).ModelsFO φ := by
  rw [TwoValStruct.modelsFO_iff]
  change ThreeVal.supT { v | ∃ a : D, v = φ.eval (I.toThreeValStruct.updateObj x a) } = .t ↔ _
  rw [ThreeVal.supT_eq_t_iff]
  exact exists_congr fun a ↦ by
    rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj, eq_comm]

private theorem ecModelsFO_subst_iff {D : Type*} {I : TwoValStruct D} {φ : FOFormula}
    {x : ObjSym} {t : FOTerm} :
    I.ModelsFO (φ.subst x t) ↔ (I.updateObj x (t.eval I.interpFunc)).ModelsFO φ := by
  rw [TwoValStruct.modelsFO_iff, FOFormula.eval_subst, TwoValStruct.modelsFO_iff,
    TwoValStruct.toThreeValStruct_updateObj, TwoValStruct.toThreeValStruct_interpFunc]

private theorem eval_substMapOfLists_vars_eq {D : Type*} (I : TwoValStruct D)
    {xs ys : List ObjSym} (hlen : ys.length = xs.length) (z : ObjSym) :
    (substMapOfLists xs (ys.map FOTerm.var) z).eval I.interpFunc =
      (I.toThreeValStruct.updateObjs xs
        (ys.map fun y ↦ I.interpFunc (FuncSym.ofObj y) Fin.elim0)).interpFunc
        (FuncSym.ofObj z) Fin.elim0 := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact FOTerm.eval_var I.interpFunc z | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, substMapOfLists, ThreeValStruct.updateObjs]
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte, FOTerm.eval_var, ThreeValStruct.updateObj_interpFunc_self]
      · simp only [hzx, ↓reduceIte]
        rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzx]
        exact ih hlen

private theorem modelsWfDef_of_terminalWfInduction.{u} {D : Type u} {Φ : FOIDDef}
    {O I : TwoValStruct D} {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (hterm : IsTerminalWfInduction Φ O β A) (hIeq : I.toThreeValStruct = A β) :
    I.ModelsWfDef Φ := by
  have hexpβ := hterm.1.expands β le_rfl
  have hIvoc : I.voc = (A β).voc := congrArg ThreeValStruct.voc hIeq
  have hIfunc : I.interpFunc = (A β).interpFunc := congrArg ThreeValStruct.interpFunc hIeq
  have hexp_iff : ∀ B : ThreeValStruct D, B.ExpandsContext Φ O ↔ B.ExpandsContext Φ I :=
    fun B ↦ ⟨fun ⟨hv, hf, hp⟩ ↦ ⟨hv.trans (hIvoc.trans hexpβ.1).symm,
      hf.trans (hIfunc.trans hexpβ.2.1).symm, fun P hP args ↦ by
        rw [hp P hP args, ← hexpβ.2.2 P hP args, ← hIeq, TwoValStruct.toThreeValStruct_interpPred]⟩,
      fun ⟨hv, hf, hp⟩ ↦ ⟨hv.trans (hIvoc.trans hexpβ.1),
        hf.trans (hIfunc.trans hexpβ.2.1), fun P hP args ↦ by
        rw [hp P hP args, ← TwoValStruct.toThreeValStruct_interpPred, hIeq,
          hexpβ.2.2 P hP args]⟩⟩
  have hinit_eq : initThreeValStruct Φ O = initThreeValStruct Φ I := by
    refine ThreeValStruct.ext (hIvoc.trans hexpβ.1).symm (hIfunc.trans hexpβ.2.1).symm
      (funext fun P ↦ funext fun args ↦ ?_)
    change (if P ∈ Φ.defPreds then ThreeVal.u else Bool.toThreeVal (O.interpPred P args)) =
      (if P ∈ Φ.defPreds then ThreeVal.u else Bool.toThreeVal (I.interpPred P args))
    split_ifs with hP
    · rfl
    · rw [← hexpβ.2.2 P hP args, ← hIeq, TwoValStruct.toThreeValStruct_interpPred]
  refine ⟨β, A, ⟨⟨fun i hi ↦ (hexp_iff (A i)).mp (hterm.1.expands i hi),
    hinit_eq ▸ hterm.1.init_zero, hterm.1.succ_step, fun lam hlam hlim ↦ ?_⟩, hterm.2⟩, hIeq⟩
  rcases hterm.1.limit_step lam hlam hlim with ⟨hexpL, hleL, hminL⟩
  exact ⟨(hexp_iff (A lam)).mp hexpL, hleL, fun B hB ↦ hminL B ((hexp_iff B).mpr hB)⟩

private def PolarBoundLhs (Φ : FOIDDef) (ℓ : PredSym → ℕ) (k : ℕ) (φ : FOFormula) : Prop :=
  (∀ Q ∈ φ.posPreds, Q ∉ Φ.defPreds ∨ ℓ Q < k) ∧
  (∀ Q ∈ φ.negPreds, Q ∉ Φ.defPreds ∨ ℓ Q ≤ k)

private def PolarBoundRhs (Φ : FOIDDef) (ℓ : PredSym → ℕ) (k : ℕ) (φ : FOFormula) : Prop :=
  (∀ Q ∈ φ.posPreds, Q ∉ Φ.defPreds ∨ ℓ Q ≤ k) ∧
  (∀ Q ∈ φ.negPreds, Q ∉ Φ.defPreds ∨ ℓ Q < k)

private theorem polarBoundLhs_neg {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {χ : FOFormula}
    (h : PolarBoundLhs Φ ℓ k (.neg χ)) : PolarBoundRhs Φ ℓ k χ := ⟨h.2, h.1⟩
private theorem polarBoundRhs_neg {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {χ : FOFormula}
    (h : PolarBoundRhs Φ ℓ k (.neg χ)) : PolarBoundLhs Φ ℓ k χ := ⟨h.2, h.1⟩

private theorem polarBoundLhs_conj {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {φ ψ : FOFormula}
    (h : PolarBoundLhs Φ ℓ k (.conj φ ψ)) :
    PolarBoundLhs Φ ℓ k φ ∧ PolarBoundLhs Φ ℓ k ψ :=
  ⟨⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_left _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_left _ hQ)⟩,
   ⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_right _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_right _ hQ)⟩⟩

private theorem polarBoundRhs_conj {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {φ ψ : FOFormula}
    (h : PolarBoundRhs Φ ℓ k (.conj φ ψ)) :
    PolarBoundRhs Φ ℓ k φ ∧ PolarBoundRhs Φ ℓ k ψ :=
  ⟨⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_left _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_left _ hQ)⟩,
   ⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_right _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_right _ hQ)⟩⟩

private theorem polarBoundLhs_disj {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {φ ψ : FOFormula}
    (h : PolarBoundLhs Φ ℓ k (.disj φ ψ)) :
    PolarBoundLhs Φ ℓ k φ ∧ PolarBoundLhs Φ ℓ k ψ :=
  ⟨⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_left _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_left _ hQ)⟩,
   ⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_right _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_right _ hQ)⟩⟩

private theorem polarBoundRhs_disj {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {φ ψ : FOFormula}
    (h : PolarBoundRhs Φ ℓ k (.disj φ ψ)) :
    PolarBoundRhs Φ ℓ k φ ∧ PolarBoundRhs Φ ℓ k ψ :=
  ⟨⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_left _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_left _ hQ)⟩,
   ⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_right _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_right _ hQ)⟩⟩

private theorem polarBoundLhs_imp {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {φ ψ : FOFormula}
    (h : PolarBoundLhs Φ ℓ k (.imp φ ψ)) :
    PolarBoundRhs Φ ℓ k φ ∧ PolarBoundLhs Φ ℓ k ψ :=
  ⟨⟨fun Q hQ ↦ h.2 Q (Finset.mem_union_left _ hQ), fun Q hQ ↦ h.1 Q (Finset.mem_union_left _ hQ)⟩,
   ⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_right _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_right _ hQ)⟩⟩

private theorem polarBoundRhs_imp {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ} {φ ψ : FOFormula}
    (h : PolarBoundRhs Φ ℓ k (.imp φ ψ)) :
    PolarBoundLhs Φ ℓ k φ ∧ PolarBoundRhs Φ ℓ k ψ :=
  ⟨⟨fun Q hQ ↦ h.2 Q (Finset.mem_union_left _ hQ), fun Q hQ ↦ h.1 Q (Finset.mem_union_left _ hQ)⟩,
   ⟨fun Q hQ ↦ h.1 Q (Finset.mem_union_right _ hQ), fun Q hQ ↦ h.2 Q (Finset.mem_union_right _ hQ)⟩⟩

private theorem polarBoundLhs_subst_all {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ}
    {x : ObjSym} {χ : FOFormula} {t : FOTerm} (h : PolarBoundLhs Φ ℓ k (.all x χ)) :
    PolarBoundLhs Φ ℓ k (χ.subst x t) :=
  ⟨fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.posPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.1 Q hQ,
   fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.negPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.2 Q hQ⟩

private theorem polarBoundRhs_subst_all {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ}
    {x : ObjSym} {χ : FOFormula} {t : FOTerm} (h : PolarBoundRhs Φ ℓ k (.all x χ)) :
    PolarBoundRhs Φ ℓ k (χ.subst x t) :=
  ⟨fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.posPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.1 Q hQ,
   fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.negPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.2 Q hQ⟩

private theorem polarBoundLhs_subst_ex {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ}
    {x : ObjSym} {χ : FOFormula} {t : FOTerm} (h : PolarBoundLhs Φ ℓ k (.ex x χ)) :
    PolarBoundLhs Φ ℓ k (χ.subst x t) :=
  ⟨fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.posPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.1 Q hQ,
   fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.negPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.2 Q hQ⟩

private theorem polarBoundRhs_subst_ex {Φ : FOIDDef} {ℓ : PredSym → ℕ} {k : ℕ}
    {x : ObjSym} {χ : FOFormula} {t : FOTerm} (h : PolarBoundRhs Φ ℓ k (.ex x χ)) :
    PolarBoundRhs Φ ℓ k (χ.subst x t) :=
  ⟨fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.posPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.1 Q hQ,
   fun Q hQ ↦ by simp only [FOFormula.subst, FOFormula.negPreds,
      FOFormula.predsByPolarity_simulSubst] at hQ; exact h.2 Q hQ⟩

private theorem polarBoundRhs_instBody {Φ : FOIDDef} {ℓ : PredSym → ℕ}
    (hℓ : Φ.IsStratification ℓ) {r : DefRule} (hr : r ∈ Φ) {k : ℕ} (hk : ℓ r.headPred = k)
    (ss : List FOTerm) : PolarBoundRhs Φ ℓ k (r.instBody ss) := by
  refine ⟨fun Q hQ ↦ ?_, fun Q hQ ↦ ?_⟩
  · rw [DefRule.instBody_def] at hQ
    simp only [FOFormula.posPreds, FOFormula.predsByPolarity_simulSubst] at hQ
    by_cases hQdef : Q ∈ Φ.defPreds
    · exact Or.inr (hk ▸ (hℓ r hr Q hQdef).1 (FOFormula.mem_allPreds.mpr (Or.inl hQ)))
    · exact Or.inl hQdef
  · rw [DefRule.instBody_def] at hQ
    simp only [FOFormula.negPreds, FOFormula.predsByPolarity_simulSubst] at hQ
    by_cases hQdef : Q ∈ Φ.defPreds
    · exact Or.inr (hk ▸ (hℓ r hr Q hQdef).2 hQ)
    · exact Or.inl hQdef

private def ECAtomsAgreeBelow {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched)
    (I : TwoValStruct (ECDom π)) (ℓ : PredSym → ℕ) (k : ℕ) : Prop :=
  ∀ Q : PredSym, (Q ∉ S.defn.defPreds ∨ ℓ Q < k) → ∀ vs : Fin Q.arity → FOTerm,
    (FOFormula.atom Q vs ∈ limitLhs π → I.ModelsFO (.atom Q vs)) ∧
    (FOFormula.atom Q vs ∈ limitRhs π → ¬ I.ModelsFO (.atom Q vs))

private theorem ecAtomsAgree_dirB {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hfair : IsFairSchedule sched) (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {O I : TwoValStruct (ECDom π)} {β : Ordinal.{0}} {A : Ordinal.{0} → ThreeValStruct (ECDom π)}
    (hterm : IsTerminalWfInduction S.defn O β A)
    (hIeq : I.toThreeValStruct = A β) (hOfunc : O.interpFunc = (ecContext S π).interpFunc)
    {ℓ : PredSym → ℕ} (hℓ : S.defn.IsStratification ℓ) {k : ℕ}
    (hbelow : ECAtomsAgreeBelow π I ℓ k) :
    ∀ {α : Ordinal.{0}}, α ≤ β → ∀ (P : PredSym), P ∈ S.defn.defPreds → ℓ P = k →
      ∀ us : Fin P.arity → FOTerm, FOFormula.atom P us ∈ limitRhs π →
        (A α).interpPred P (fun i ↦ Quotient.mk (ecTermSetoid π) (us i)) ≠ .t := by
  intro α
  induction α using WellFoundedLT.induction with | ind α ih_α
  intro hαβ P hP hPk us hR_atom htA
  have hAα_func : (A α).interpFunc = (ecContext S π).interpFunc :=
    ((hterm.1.expands α hαβ).2.1).trans hOfunc
  have htA' : (A α).evalAtom ⟨P, fun i ↦ Quotient.mk (ecTermSetoid π) (us i)⟩ = .t := htA
  rcases hterm.1.exists_lt_evalMergedBody_eq_t_of_evalAtom_eq_t hP hαβ htA' with
    ⟨α', hα'lt, _, _, hmerged⟩
  have hα'β : α' ≤ β := hα'lt.le.trans hαβ
  have hAα'_func : (A α').interpFunc = (ecContext S π).interpFunc :=
    ((hterm.1.expands α' hα'β).2.1).trans hOfunc
  rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff] at hmerged
  rcases hmerged with ⟨r, hr, hrP, as, has_len, hargs, hbody_eq⟩
  let ss : List FOTerm := as.map Quotient.out
  have hss_len : ss.length = r.vars.length := by simp [ss, has_len]
  have hss_map : ss.map (FOTerm.eval (A α').interpFunc) = as := by
    simp only [ss, List.map_map, hAα'_func]
    conv_lhs => arg 1; ext a; dsimp; rw [ec_eval_term_eq_quot, Quotient.out_eq]
    exact List.map_id _
  have hbody_t : (r.instBody ss).eval (A α') = .t := by
    rw [DefRule.instBody_def, FOFormula.eval_simulSubst_substMapOfLists _ _ hss_len, hss_map]
    exact hbody_eq.symm
  have hrP' : r.headPred = P := hrP
  have hhead_R : r.instHead ss ∈ limitRhs π := by
    rw [DefRule.instHead_def]
    have hargs_sim : ∀ i : Fin P.arity,
        ECTermSim π ((r.headArgs (i.cast (congrArg PredSym.arity hrP').symm)).simulSubst
          (substMapOfLists r.vars ss)) (us i) := by
      intro i
      refine @Quotient.exact _ (ecTermSetoid π) _ _ ?_
      rw [← ec_eval_term_eq_quot S π, ← ec_eval_term_eq_quot S π, ← hAα'_func]
      have hev := FOTerm.eval_simulSubst
        (r.headArgs (i.cast (congrArg PredSym.arity hrP').symm)) (substMapOfLists r.vars ss)
        (fun _ hf ↦ ((A α').updateObjs_interpFunc_of_arity_ne_zero r.vars as hf).symm)
        (fun z _ ↦ by
          have h1 := eval_substMapOfLists (A α') hss_len z
          rwa [hss_map] at h1)
      have harg_i := hargs i
      dsimp only at harg_i
      rw [hev, harg_i, hAα'_func, ec_eval_term_eq_quot]
    have hR_atom' : FOFormula.atom r.headPred (fun i ↦ us (i.cast (congrArg PredSym.arity hrP'))) ∈
        limitRhs π := by
      cases hrP'; exact hR_atom
    have hargs_sim' : ∀ i : Fin r.headPred.arity,
        ECTermSim π ((r.headArgs i).simulSubst (substMapOfLists r.vars ss))
          (us (i.cast (congrArg PredSym.arity hrP'))) := by
      intro i; simpa using hargs_sim (i.cast (congrArg PredSym.arity hrP'))
    exact ((ecTermSim_atom_iff hfair hbr hargs_sim').2).mpr hR_atom'
  have hinst_R : r.instBody ss ∈ limitRhs π := limitRhs_defR hfair hbr hr hss_len hhead_R
  have hpb : PolarBoundRhs S.defn ℓ k (r.instBody ss) :=
    polarBoundRhs_instBody hℓ hr (by rw [hrP', hPk]) ss
  suffices ∀ (c : ℕ) (ψ : FOFormula), ψ.complexity = c →
      ((ψ ∈ limitRhs π → ψ.eval (A α') = .t → PolarBoundRhs S.defn ℓ k ψ → False) ∧
       (ψ ∈ limitLhs π → ψ.eval (A α') = .f → PolarBoundLhs S.defn ℓ k ψ → False)) from
    (this (r.instBody ss).complexity (r.instBody ss) rfl).1 hinst_R hbody_t hpb
  intro c
  induction c using Nat.strong_induction_on with | ind c ih_c =>
  intro ψ hc
  have hAα'_le_I : (A α').leP I.toThreeValStruct := hIeq ▸ hterm.1.leP_of_le hα'β le_rfl
  cases ψ with
  | top =>
    exact ⟨fun hR _ _ ↦ top_not_mem_limitRhs hbr hR, fun _ hfv _ ↦ by cases hfv⟩
  | bot =>
    exact ⟨fun _ htv _ ↦ (by cases htv), fun hL _ _ ↦ bot_not_mem_limitLhs hbr hL⟩
  | eq t s =>
    refine ⟨fun hR htv _ ↦ ?_, fun hL hfv _ ↦ ?_⟩
    · change (@ite _ (t.eval (A α').interpFunc = s.eval (A α').interpFunc)
        (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .t at htv
      split_ifs at htv with heq
      rw [hAα'_func, ec_eval_term_eq_quot, ec_eval_term_eq_quot] at heq
      exact not_ecTermSim_of_mem_limitRhs_eq hfair hbr hR
        (@Quotient.exact _ (ecTermSetoid π) _ _ heq)
    · change (@ite _ (t.eval (A α').interpFunc = s.eval (A α').interpFunc)
        (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .f at hfv
      split_ifs at hfv with heq
      rw [hAα'_func, ec_eval_term_eq_quot, ec_eval_term_eq_quot] at heq
      exact heq (Quotient.sound (ECTermSim.base hL))
  | atom Q vs =>
    refine ⟨fun hR htv hpb_R ↦ ?_, fun hL hfv hpb_L ↦ ?_⟩
    · rw [FOFormula.eval_atom, hAα'_func] at htv
      simp only [ec_eval_term_eq_quot] at htv
      have hmod : I.ModelsFO (.atom Q vs) := FOFormula.eval_eq_t_of_leP hAα'_le_I (by
        rw [FOFormula.eval_atom, hAα'_func]; simp only [ec_eval_term_eq_quot]; exact htv)
      rcases hpb_R.1 Q (by simp) with hnotdef | hle
      · exact (hbelow Q (Or.inl hnotdef) vs).2 hR hmod
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact (hbelow Q (Or.inr hlt) vs).2 hR hmod
        · by_cases hQdef : Q ∈ S.defn.defPreds
          · exact ih_α α' hα'lt hα'β Q hQdef heq vs hR htv
          · exact (hbelow Q (Or.inl hQdef) vs).2 hR hmod
    · have hnotmod : ¬ I.ModelsFO (.atom Q vs) := by
        rw [TwoValStruct.modelsFO_iff, FOFormula.eval_eq_f_of_leP hAα'_le_I hfv]
        intro hc2; cases hc2
      rcases hpb_L.1 Q (by simp) with hnotdef | hlt
      · exact hnotmod ((hbelow Q (Or.inl hnotdef) vs).1 hL)
      · exact hnotmod ((hbelow Q (Or.inr hlt) vs).1 hL)
  | neg χ =>
    have hlt : χ.complexity < c := hc ▸ Nat.lt_succ_self _
    obtain ⟨ihR, ihL⟩ := ih_c _ hlt χ rfl
    refine ⟨fun hR htv hpb ↦ ?_, fun hL hfv hpb ↦ ?_⟩
    · rw [FOFormula.eval_neg] at htv
      have hχf : χ.eval (A α') = .f := by
        cases h1 : χ.eval (A α') <;>
          first | rfl | (rw [h1] at htv; cases htv)
      exact ihL (limitRhs_neg hfair hbr hR) hχf (polarBoundRhs_neg hpb)
    · rw [FOFormula.eval_neg] at hfv
      have hχt : χ.eval (A α') = .t := by
        cases h1 : χ.eval (A α') <;>
          first | rfl | (rw [h1] at hfv; cases hfv)
      exact ihR (limitLhs_neg hfair hbr hL) hχt (polarBoundLhs_neg hpb)
  | conj χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    refine ⟨fun hR htv hpb ↦ ?_, fun hL hfv hpb ↦ ?_⟩
    · rw [FOFormula.eval_conj] at htv
      have hv₁ : χ₁.eval (A α') = .t := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | rfl | (rw [h1, h2] at htv; cases htv)
      have hv₂ : χ₂.eval (A α') = .t := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | rfl | (rw [h1, h2] at htv; cases htv)
      rcases polarBoundRhs_conj hpb with ⟨hp₁, hp₂⟩
      exact (limitRhs_conj hfair hbr hR).elim
        (fun h1 ↦ (ih_c _ hlt₁ χ₁ rfl).1 h1 hv₁ hp₁)
        (fun h2 ↦ (ih_c _ hlt₂ χ₂ rfl).1 h2 hv₂ hp₂)
    · rw [FOFormula.eval_conj] at hfv
      obtain ⟨hL₁, hL₂⟩ := limitLhs_conj hfair hbr hL
      rcases polarBoundLhs_conj hpb with ⟨hp₁, hp₂⟩
      have hdisj : χ₁.eval (A α') = .f ∨ χ₂.eval (A α') = .f := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | exact Or.inl rfl | exact Or.inr rfl | (rw [h1, h2] at hfv; cases hfv)
      exact hdisj.elim
        (fun hv₁ ↦ (ih_c _ hlt₁ χ₁ rfl).2 hL₁ hv₁ hp₁)
        (fun hv₂ ↦ (ih_c _ hlt₂ χ₂ rfl).2 hL₂ hv₂ hp₂)
  | disj χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    refine ⟨fun hR htv hpb ↦ ?_, fun hL hfv hpb ↦ ?_⟩
    · rw [FOFormula.eval_disj] at htv
      obtain ⟨hR₁, hR₂⟩ := limitRhs_disj hfair hbr hR
      rcases polarBoundRhs_disj hpb with ⟨hp₁, hp₂⟩
      have hdisj : χ₁.eval (A α') = .t ∨ χ₂.eval (A α') = .t := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | exact Or.inl rfl | exact Or.inr rfl | (rw [h1, h2] at htv; cases htv)
      exact hdisj.elim
        (fun hv₁ ↦ (ih_c _ hlt₁ χ₁ rfl).1 hR₁ hv₁ hp₁)
        (fun hv₂ ↦ (ih_c _ hlt₂ χ₂ rfl).1 hR₂ hv₂ hp₂)
    · rw [FOFormula.eval_disj] at hfv
      have hv₁ : χ₁.eval (A α') = .f := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | rfl | (rw [h1, h2] at hfv; cases hfv)
      have hv₂ : χ₂.eval (A α') = .f := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | rfl | (rw [h1, h2] at hfv; cases hfv)
      rcases polarBoundLhs_disj hpb with ⟨hp₁, hp₂⟩
      exact (limitLhs_disj hfair hbr hL).elim
        (fun h1 ↦ (ih_c _ hlt₁ χ₁ rfl).2 h1 hv₁ hp₁)
        (fun h2 ↦ (ih_c _ hlt₂ χ₂ rfl).2 h2 hv₂ hp₂)
  | imp χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    refine ⟨fun hR htv hpb ↦ ?_, fun hL hfv hpb ↦ ?_⟩
    · rw [FOFormula.eval_imp] at htv
      obtain ⟨hL₁, hR₂⟩ := limitRhs_imp hfair hbr hR
      rcases polarBoundRhs_imp hpb with ⟨hp₁, hp₂⟩
      have hdisj : χ₁.eval (A α') = .f ∨ χ₂.eval (A α') = .t := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | exact Or.inl rfl | exact Or.inr rfl | (rw [h1, h2] at htv; cases htv)
      exact hdisj.elim
        (fun hv₁ ↦ (ih_c _ hlt₁ χ₁ rfl).2 hL₁ hv₁ hp₁)
        (fun hv₂ ↦ (ih_c _ hlt₂ χ₂ rfl).1 hR₂ hv₂ hp₂)
    · rw [FOFormula.eval_imp] at hfv
      have hv₁ : χ₁.eval (A α') = .t := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | rfl | (rw [h1, h2] at hfv; cases hfv)
      have hv₂ : χ₂.eval (A α') = .f := by
        cases h1 : χ₁.eval (A α') <;> cases h2 : χ₂.eval (A α')
        all_goals first | rfl | (rw [h1, h2] at hfv; cases hfv)
      rcases polarBoundLhs_imp hpb with ⟨hp₁, hp₂⟩
      exact (limitLhs_imp hfair hbr hL).elim
        (fun h1 ↦ (ih_c _ hlt₁ χ₁ rfl).1 h1 hv₁ hp₁)
        (fun h2 ↦ (ih_c _ hlt₂ χ₂ rfl).2 h2 hv₂ hp₂)
  | all x χ =>
    refine ⟨fun hR htv hpb ↦ ?_, fun hL hfv hpb ↦ ?_⟩
    · obtain ⟨z, hz⟩ := limitRhs_all hfair hbr hR
      have hlt : (χ.subst x (.var z)).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      change ThreeVal.infT { v | ∃ a : ECDom π, v = χ.eval ((A α').updateObj x a) } = .t at htv
      rcases (ThreeVal.infT_eq_t_iff _).mp htv with ⟨hnf, hnu⟩
      have hsub_t : (χ.subst x (.var z)).eval (A α') = .t := by
        rw [FOFormula.eval_subst]
        cases hv : χ.eval ((A α').updateObj x ((FOTerm.var z).eval (A α').interpFunc))
        · exact False.elim (hnf ⟨_, hv.symm⟩)
        · exact False.elim (hnu ⟨_, hv.symm⟩)
        · rfl
      exact (ih_c _ hlt (χ.subst x (.var z)) rfl).1 hz hsub_t (polarBoundRhs_subst_all hpb)
    · change ThreeVal.infT { v | ∃ a : ECDom π, v = χ.eval ((A α').updateObj x a) } = .f at hfv
      rcases (ThreeVal.infT_eq_f_iff _).mp hfv with ⟨a, ha⟩
      obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      have hlt : (χ.subst x t).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub_f : (χ.subst x t).eval (A α') = .f := by
        rw [FOFormula.eval_subst, hAα'_func, ec_eval_term_eq_quot]; exact ha.symm
      exact (ih_c _ hlt (χ.subst x t) rfl).2 (limitLhs_all hfair hbr hL t) hsub_f
        (polarBoundLhs_subst_all hpb)
  | ex x χ =>
    refine ⟨fun hR htv hpb ↦ ?_, fun hL hfv hpb ↦ ?_⟩
    · change ThreeVal.supT { v | ∃ a : ECDom π, v = χ.eval ((A α').updateObj x a) } = .t at htv
      rcases (ThreeVal.supT_eq_t_iff _).mp htv with ⟨a, ha⟩
      obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      have hlt : (χ.subst x t).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub_t : (χ.subst x t).eval (A α') = .t := by
        rw [FOFormula.eval_subst, hAα'_func, ec_eval_term_eq_quot]; exact ha.symm
      exact (ih_c _ hlt (χ.subst x t) rfl).1 (limitRhs_ex hfair hbr hR t) hsub_t
        (polarBoundRhs_subst_ex hpb)
    · obtain ⟨z, hz⟩ := limitLhs_ex hfair hbr hL
      have hlt : (χ.subst x (.var z)).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      change ThreeVal.supT { v | ∃ a : ECDom π, v = χ.eval ((A α').updateObj x a) } = .f at hfv
      rcases (ThreeVal.supT_eq_f_iff _).mp hfv with ⟨hnt, hnu⟩
      have hsub_f : (χ.subst x (.var z)).eval (A α') = .f := by
        rw [FOFormula.eval_subst]
        cases hv : χ.eval ((A α').updateObj x ((FOTerm.var z).eval (A α').interpFunc))
        · rfl
        · exact False.elim (hnu ⟨_, hv.symm⟩)
        · exact False.elim (hnt ⟨_, hv.symm⟩)
      exact (ih_c _ hlt (χ.subst x (.var z)) rfl).2 hz hsub_f (polarBoundLhs_subst_ex hpb)

private def BadECState {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (π : ℕ → SearchNode S AllowCut sched)
    (I : TwoValStruct (ECDom π)) (ℓ : PredSym → ℕ) (k : ℕ) (e : ℕ) (φ : FOFormula) : Prop :=
  (φ ∈ branchLhs π e ∧ ¬ I.ModelsFO φ ∧ PolarBoundRhs S.defn ℓ k φ) ∨
  (φ ∈ branchRhs π e ∧ I.ModelsFO φ ∧ PolarBoundLhs S.defn ℓ k φ)

private theorem badECState_progress {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hfair : IsFairSchedule sched) (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {O I : TwoValStruct (ECDom π)} {β : Ordinal.{0}} {A : Ordinal.{0} → ThreeValStruct (ECDom π)}
    (hterm : IsTerminalWfInduction S.defn O β A)
    (hIeq : I.toThreeValStruct = A β) (hOfunc : O.interpFunc = (ecContext S π).interpFunc)
    {ℓ : PredSym → ℕ} (hℓ : S.defn.IsStratification ℓ) {k : ℕ}
    (hbelow : ECAtomsAgreeBelow π I ℓ k) :
    ∀ (c : ℕ) (e : ℕ) (φ : FOFormula), φ.complexity = c →
      BadECState π I ℓ k e φ →
      (∃ e' > e, ∃ φ', BadECState π I ℓ k e' φ' ∧
        IsBranchProgSeg (searchTree S AllowCut sched) π e e' φ φ') ∨
      (∃ e₁ > e, ∃ e' > e₁, ∃ τ₁ φ', BadECState π I ℓ k e' φ' ∧
        IsBranchTraceSeg (searchTree S AllowCut sched) π e e₁ φ τ₁ ∧
        IsBranchProgSeg (searchTree S AllowCut sched) π e₁ e' τ₁ φ') := by
  have hIfunc : I.interpFunc = (ecContext S π).interpFunc := by
    have h1 : I.toThreeValStruct.interpFunc = (A β).interpFunc :=
      congrArg ThreeValStruct.interpFunc hIeq
    rw [TwoValStruct.toThreeValStruct_interpFunc, (hterm.1.expands β le_rfl).2.1, hOfunc] at h1
    exact h1
  intro c
  induction c using Nat.strong_induction_on with | ind c ih =>
  intro e φ hc hbad
  cases φ with
  | top =>
    rcases hbad with ⟨_, hnmod, _⟩ | ⟨hR, _, _⟩
    · exact False.elim (hnmod rfl)
    · exact False.elim ((branch_not_ax_or_eqR hbr e).1 (Or.inr (Or.inr hR)))
  | bot =>
    rcases hbad with ⟨hL, _, _⟩ | ⟨_, hmod, _⟩
    · exact False.elim ((branch_not_ax_or_eqR hbr e).1 (Or.inr (Or.inl hL)))
    · exact False.elim (ThreeVal.noConfusion hmod)
  | eq t s =>
    rcases hbad with ⟨hL, hnmod, _⟩ | ⟨hR, hmod, _⟩
    · exfalso; apply hnmod
      rw [ecModelsFO_eq_iff, hIfunc, ec_eval_term_eq_quot, ec_eval_term_eq_quot]
      exact Quotient.sound (ECTermSim.base ((mem_limitLhs_iff π _).mpr ⟨e, hL⟩))
    · exfalso
      rw [ecModelsFO_eq_iff, hIfunc, ec_eval_term_eq_quot, ec_eval_term_eq_quot] at hmod
      exact not_ecTermSim_of_mem_limitRhs_eq hfair hbr ((mem_limitRhs_iff π _).mpr ⟨e, hR⟩)
        (@Quotient.exact _ (ecTermSetoid π) _ _ hmod)
  | atom P vs =>
    rcases hbad with ⟨hL, hnmod, hpb⟩ | ⟨hR, hmod, hpb⟩
    · have hP : P ∈ S.defn.defPreds := by
        rcases hpb.1 P (by simp) with hnotdef | hle
        · exact False.elim (hnmod ((hbelow P (Or.inl hnotdef) vs).1
            ((mem_limitLhs_iff π _).mpr ⟨e, hL⟩)))
        · by_contra hnotdef
          exact hnmod ((hbelow P (Or.inl hnotdef) vs).1
            ((mem_limitLhs_iff π _).mpr ⟨e, hL⟩))
      have hPk : ℓ P = k := by
        rcases hpb.1 P (by simp) with hnotdef | hle
        · exact False.elim (hnotdef hP)
        · rcases lt_or_eq_of_le hle with hlt | heq
          · exact False.elim (hnmod ((hbelow P (Or.inr hlt) vs).1
              ((mem_limitLhs_iff π _).mpr ⟨e, hL⟩)))
          · exact heq
      obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.caseStep P hP vs) e
      obtain ⟨rule, hrule, hrP, ys, hys_len, haux, hbody, hpr⟩ :=
        branch_step_caseL hbr hsched (branchLhs_mono hbr hr hL)
      have hseg := branch_active_prog_seg hbr hr (Finset.mem_union_left _ hL) hpr
      have hnmod_body : ¬ I.ModelsFO (rule.instBody (ys.map FOTerm.var)) := by
        intro hmod_body
        apply hnmod
        rcases modelsWfDef_of_terminalWfInduction hterm hIeq with ⟨β', A', hterm', hIeq'⟩
        have hfix := hterm'.evalMergedBody_eq_evalAtom
          (atA := ⟨P, fun i ↦ (vs i).eval I.interpFunc⟩) hP
        rw [← hIeq'] at hfix
        rw [TwoValStruct.modelsFO_iff, FOFormula.eval_atom,
          TwoValStruct.toThreeValStruct_interpFunc, TwoValStruct.toThreeValStruct_interpPred]
        change (I.toThreeValStruct.evalAtom ⟨P, fun i ↦ (vs i).eval I.interpFunc⟩) = .t
        rw [← hfix, evalMergedBody_def, ThreeVal.supT_eq_t_iff]
        let as : List (ECDom π) := ys.map fun y ↦ I.interpFunc (FuncSym.ofObj y) Fin.elim0
        have has_len : as.length = rule.vars.length := by simp [as, hys_len]
        have hI_vars : ∀ i : Fin P.arity,
            (rule.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).eval
              (I.toThreeValStruct.updateObjs rule.vars as).interpFunc =
            (vs i).eval I.interpFunc := by
          intro i
          have hmem_aux := haux (mem_caseAuxEqs.mpr ⟨i, rfl⟩)
          have hsim_eq := ECTermSim.base ((mem_limitLhs_iff π _).mpr ⟨r + 1, hmem_aux⟩)
          have hq : (vs i).eval I.interpFunc =
              ((rule.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).simulSubst
                (substMapOfLists rule.vars (ys.map FOTerm.var))).eval I.interpFunc := by
            rw [hIfunc, ec_eval_term_eq_quot, ec_eval_term_eq_quot]
            exact Quotient.sound hsim_eq
          rw [hq]
          exact (FOTerm.eval_simulSubst _ _
            (fun _ hf ↦ (I.toThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero
              rule.vars as hf).symm)
            (fun z _ ↦ eval_substMapOfLists_vars_eq I hys_len z)).symm
        have hbody_eval : rule.body.eval (I.toThreeValStruct.updateObjs rule.vars as) = .t := by
          rw [TwoValStruct.modelsFO_iff, DefRule.instBody_def] at hmod_body
          rw [← hmod_body]
          exact (FOFormula.eval_simulSubst rule.body
            (substMapOfLists rule.vars (ys.map FOTerm.var))
            (fun _ hf ↦ (I.toThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero
              rule.vars as hf).symm)
            (fun Q _ ↦ (I.toThreeValStruct.updateObjs_interpPred rule.vars as Q).symm)
            (fun z _ ↦ eval_substMapOfLists_vars_eq I hys_len z)).symm
        exact ⟨rule, hrule, hrP, as, has_len, hI_vars, hbody_eval.symm⟩
      exact Or.inl ⟨r + 1, by omega, rule.instBody (ys.map FOTerm.var),
        Or.inl ⟨hbody, hnmod_body, polarBoundRhs_instBody hℓ hrule (by rw [hrP, hPk]) _⟩, hseg⟩
    · rcases hpb.1 P (by simp) with hnotdef | hlt
      · exact False.elim ((hbelow P (Or.inl hnotdef) vs).2
          ((mem_limitRhs_iff π _).mpr ⟨e, hR⟩) hmod)
      · exact False.elim ((hbelow P (Or.inr hlt) vs).2
          ((mem_limitRhs_iff π _).mpr ⟨e, hR⟩) hmod)
  | neg χ =>
    have hlt : χ.complexity < c := hc ▸ Nat.lt_succ_self _
    rcases hbad with ⟨hL, hnmod, hpb⟩ | ⟨hR, hmod, hpb⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.negStep χ) e
      obtain ⟨hχ, htr⟩ := branch_step_negL hbr hsched (branchLhs_mono hbr hr hL)
      have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr
      have hmχ : I.ModelsFO χ := by
        by_contra hnχ; exact hnmod (ecModelsFO_neg_iff.mpr hnχ)
      rcases ih _ hlt (r + 1) χ rfl (Or.inr ⟨hχ, hmχ, polarBoundRhs_neg hpb⟩) with
        ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
      · exact Or.inr ⟨r + 1, by omega, e', he', χ, φ', hbad'', hseg, hprog'⟩
      · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.negStep χ) e
      obtain ⟨hχ, htr⟩ := branch_step_negR hbr hsched (branchRhs_mono hbr hr hR)
      have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr
      rcases ih _ hlt (r + 1) χ rfl
          (Or.inl ⟨hχ, ecModelsFO_neg_iff.mp hmod, polarBoundLhs_neg hpb⟩) with
        ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
      · exact Or.inr ⟨r + 1, by omega, e', he', χ, φ', hbad'', hseg, hprog'⟩
      · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
  | conj χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    rcases hbad with ⟨hL, hnmod, hpb⟩ | ⟨hR, hmod, hpb⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.conjStep χ₁ χ₂) e
      obtain ⟨hχ₁, hχ₂, htr₁, htr₂⟩ := branch_step_conjL hbr hsched (branchLhs_mono hbr hr hL)
      rcases polarBoundRhs_conj hpb with ⟨hp₁, hp₂⟩
      by_cases hm₁ : I.ModelsFO χ₁
      · have hn₂ : ¬ I.ModelsFO χ₂ := fun hm₂ ↦ hnmod (ecModelsFO_conj_iff.mpr ⟨hm₁, hm₂⟩)
        have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr₂
        rcases ih _ hlt₂ (r + 1) χ₂ rfl (Or.inl ⟨hχ₂, hn₂, hp₂⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₂, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr₁
        rcases ih _ hlt₁ (r + 1) χ₁ rfl (Or.inl ⟨hχ₁, hm₁, hp₁⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₁, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.conjStep χ₁ χ₂) e
      obtain ⟨hm₁, hm₂⟩ := ecModelsFO_conj_iff.mp hmod
      rcases polarBoundLhs_conj hpb with ⟨hp₁, hp₂⟩
      rcases branch_step_conjR hbr hsched (branchRhs_mono hbr hr hR) with
        ⟨hχ₁, htr₁⟩ | ⟨hχ₂, htr₂⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr₁
        rcases ih _ hlt₁ (r + 1) χ₁ rfl (Or.inr ⟨hχ₁, hm₁, hp₁⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₁, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr₂
        rcases ih _ hlt₂ (r + 1) χ₂ rfl (Or.inr ⟨hχ₂, hm₂, hp₂⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₂, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
  | disj χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    rcases hbad with ⟨hL, hnmod, hpb⟩ | ⟨hR, hmod, hpb⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.disjStep χ₁ χ₂) e
      have hn₁ : ¬ I.ModelsFO χ₁ := fun hm₁ ↦ hnmod (ecModelsFO_disj_iff.mpr (Or.inl hm₁))
      have hn₂ : ¬ I.ModelsFO χ₂ := fun hm₂ ↦ hnmod (ecModelsFO_disj_iff.mpr (Or.inr hm₂))
      rcases polarBoundRhs_disj hpb with ⟨hp₁, hp₂⟩
      rcases branch_step_disjL hbr hsched (branchLhs_mono hbr hr hL) with
        ⟨hχ₁, htr₁⟩ | ⟨hχ₂, htr₂⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr₁
        rcases ih _ hlt₁ (r + 1) χ₁ rfl (Or.inl ⟨hχ₁, hn₁, hp₁⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₁, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr₂
        rcases ih _ hlt₂ (r + 1) χ₂ rfl (Or.inl ⟨hχ₂, hn₂, hp₂⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₂, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.disjStep χ₁ χ₂) e
      obtain ⟨hχ₁, hχ₂, htr₁, htr₂⟩ := branch_step_disjR hbr hsched (branchRhs_mono hbr hr hR)
      rcases polarBoundLhs_disj hpb with ⟨hp₁, hp₂⟩
      rcases ecModelsFO_disj_iff.mp hmod with hm₁ | hm₂
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr₁
        rcases ih _ hlt₁ (r + 1) χ₁ rfl (Or.inr ⟨hχ₁, hm₁, hp₁⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₁, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr₂
        rcases ih _ hlt₂ (r + 1) χ₂ rfl (Or.inr ⟨hχ₂, hm₂, hp₂⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₂, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
  | imp χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    rcases hbad with ⟨hL, hnmod, hpb⟩ | ⟨hR, hmod, hpb⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.impStep χ₁ χ₂) e
      have hm₁ : I.ModelsFO χ₁ := by
        by_contra hn₁; exact hnmod (ecModelsFO_imp_iff.mpr fun hm ↦ False.elim (hn₁ hm))
      have hn₂ : ¬ I.ModelsFO χ₂ := fun hm₂ ↦ hnmod (ecModelsFO_imp_iff.mpr fun _ ↦ hm₂)
      rcases polarBoundRhs_imp hpb with ⟨hp₁, hp₂⟩
      rcases branch_step_impL hbr hsched (branchLhs_mono hbr hr hL) with
        ⟨hχ₁, htr₁⟩ | ⟨hχ₂, htr₂⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr₁
        rcases ih _ hlt₁ (r + 1) χ₁ rfl (Or.inr ⟨hχ₁, hm₁, hp₁⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₁, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr₂
        rcases ih _ hlt₂ (r + 1) χ₂ rfl (Or.inl ⟨hχ₂, hn₂, hp₂⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₂, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.impStep χ₁ χ₂) e
      obtain ⟨hχ₁, hχ₂, htr₁, htr₂⟩ := branch_step_impR hbr hsched (branchRhs_mono hbr hr hR)
      rcases polarBoundLhs_imp hpb with ⟨hp₁, hp₂⟩
      by_cases hm₁ : I.ModelsFO χ₁
      · have hm₂ : I.ModelsFO χ₂ := ecModelsFO_imp_iff.mp hmod hm₁
        have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr₂
        rcases ih _ hlt₂ (r + 1) χ₂ rfl (Or.inr ⟨hχ₂, hm₂, hp₂⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₂, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
      · have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr₁
        rcases ih _ hlt₁ (r + 1) χ₁ rfl (Or.inl ⟨hχ₁, hm₁, hp₁⟩) with
          ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
        · exact Or.inr ⟨r + 1, by omega, e', he', χ₁, φ', hbad'', hseg, hprog'⟩
        · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
  | all x χ =>
    rcases hbad with ⟨hL, hnmod, hpb⟩ | ⟨hR, hmod, hpb⟩
    · have hex_not : ∃ a : ECDom π, ¬ (I.updateObj x a).ModelsFO χ := by
        by_contra hall; push Not at hall; exact hnmod (ecModelsFO_all_iff.mpr hall)
      rcases hex_not with ⟨a, hna⟩
      obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.allStep x χ t) e
      obtain ⟨hsub, htr⟩ := branch_step_allL hbr hsched (branchLhs_mono hbr hr hL)
      have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr
      have hlt : (χ.subst x t).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hnsub : ¬ I.ModelsFO (χ.subst x t) := by
        rwa [ecModelsFO_subst_iff, hIfunc, ec_eval_term_eq_quot]
      rcases ih _ hlt (r + 1) (χ.subst x t) rfl
          (Or.inl ⟨hsub, hnsub, polarBoundRhs_subst_all hpb⟩) with
        ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
      · exact Or.inr ⟨r + 1, by omega, e', he', χ.subst x t, φ', hbad'', hseg, hprog'⟩
      · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.allStep x χ (.var 0)) e
      obtain ⟨z, _, hz, htr⟩ := branch_step_allR hbr hsched (branchRhs_mono hbr hr hR)
      have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr
      have hlt : (χ.subst x (.var z)).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub : I.ModelsFO (χ.subst x (.var z)) := by
        rw [ecModelsFO_subst_iff]; exact ecModelsFO_all_iff.mp hmod _
      rcases ih _ hlt (r + 1) (χ.subst x (.var z)) rfl
          (Or.inr ⟨hz, hsub, polarBoundLhs_subst_all hpb⟩) with
        ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
      · exact Or.inr ⟨r + 1, by omega, e', he', χ.subst x (.var z), φ', hbad'', hseg, hprog'⟩
      · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
  | ex x χ =>
    rcases hbad with ⟨hL, hnmod, hpb⟩ | ⟨hR, hmod, hpb⟩
    · obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.exStep x χ (.var 0)) e
      obtain ⟨z, _, hz, htr⟩ := branch_step_exL hbr hsched (branchLhs_mono hbr hr hL)
      have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_left _ hL) htr
      have hlt : (χ.subst x (.var z)).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hnsub : ¬ I.ModelsFO (χ.subst x (.var z)) := by
        intro hsub; rw [ecModelsFO_subst_iff] at hsub
        exact hnmod (ecModelsFO_ex_iff.mpr ⟨_, hsub⟩)
      rcases ih _ hlt (r + 1) (χ.subst x (.var z)) rfl
          (Or.inl ⟨hz, hnsub, polarBoundRhs_subst_ex hpb⟩) with
        ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
      · exact Or.inr ⟨r + 1, by omega, e', he', χ.subst x (.var z), φ', hbad'', hseg, hprog'⟩
      · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩
    · obtain ⟨a, ha⟩ := ecModelsFO_ex_iff.mp hmod
      obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      obtain ⟨r, hr, hsched⟩ := (isFairSchedule_iff sched).mp hfair (.exStep x χ t) e
      obtain ⟨hsub, htr⟩ := branch_step_exR hbr hsched (branchRhs_mono hbr hr hR)
      have hseg := branch_active_trace_seg hbr hr (Finset.mem_union_right _ hR) htr
      have hlt : (χ.subst x t).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub_mod : I.ModelsFO (χ.subst x t) := by
        rwa [ecModelsFO_subst_iff, hIfunc, ec_eval_term_eq_quot]
      rcases ih _ hlt (r + 1) (χ.subst x t) rfl
          (Or.inr ⟨hsub, hsub_mod, polarBoundLhs_subst_ex hpb⟩) with
        ⟨e', he', φ', hbad'', hprog'⟩ | ⟨e₁, h1, e', h2, τ₁, φ', hbad'', hs1, hs2⟩
      · exact Or.inr ⟨r + 1, by omega, e', he', χ.subst x t, φ', hbad'', hseg, hprog'⟩
      · exact Or.inr ⟨e₁, by omega, e', h2, τ₁, φ', hbad'', hseg.trans hs1, hs2⟩

private theorem ecAtomsAgree_dirA {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hfair : IsFairSchedule sched) (huntr : IsUntraceableBranch (searchTree S AllowCut sched) π)
    {O I : TwoValStruct (ECDom π)} {β : Ordinal.{0}} {A : Ordinal.{0} → ThreeValStruct (ECDom π)}
    (hterm : IsTerminalWfInduction S.defn O β A)
    (hIeq : I.toThreeValStruct = A β) (hOfunc : O.interpFunc = (ecContext S π).interpFunc)
    {ℓ : PredSym → ℕ} (hℓ : S.defn.IsStratification ℓ) {k : ℕ}
    (hbelow : ECAtomsAgreeBelow π I ℓ k) {P : PredSym} (hP : P ∈ S.defn.defPreds)
    (hPk : ℓ P = k) (us : Fin P.arity → FOTerm) (hL : FOFormula.atom P us ∈ limitLhs π) :
    I.ModelsFO (.atom P us) := by
  rcases (isUntraceableBranch_iff (searchTree S AllowCut sched) π).mp huntr with ⟨hbr, hnotrace⟩
  by_contra hnmod
  obtain ⟨e₀, he₀⟩ := (mem_limitLhs_iff π _).mp hL
  let StateP : ℕ × FOFormula × Bool → Prop := fun s ↦
    if s.2.2 = false then BadECState π I ℓ k s.1 s.2.1
    else ∃ e' > s.1, ∃ φ', BadECState π I ℓ k e' φ' ∧
      IsBranchProgSeg (searchTree S AllowCut sched) π s.1 e' s.2.1 φ'
  have hstep : ∀ s : { p : ℕ × FOFormula × Bool // StateP p },
      ∃ s' : { p : ℕ × FOFormula × Bool // StateP p },
        s.1.1 < s'.1.1 ∧
        IsBranchTraceSeg (searchTree S AllowCut sched) π s.1.1 s'.1.1 s.1.2.1 s'.1.2.1 ∧
        (s.1.2.2 = true → IsBranchProgSeg (searchTree S AllowCut sched) π
          s.1.1 s'.1.1 s.1.2.1 s'.1.2.1) ∧
        (s'.1.2.2 = false → IsBranchProgSeg (searchTree S AllowCut sched) π
          s.1.1 s'.1.1 s.1.2.1 s'.1.2.1) := by
    rintro ⟨⟨e, φ, flag⟩, hs⟩
    cases flag with
    | false =>
      dsimp only [StateP] at hs
      rcases badECState_progress hfair hbr hterm hIeq hOfunc hℓ hbelow
          φ.complexity e φ rfl hs with
        ⟨e', he', φ', hbad', hprog'⟩ | ⟨e₁, he₁, e', he', τ₁, φ', hbad', hs1, hs2⟩
      · refine ⟨⟨(e', φ', false), hbad'⟩, he', hprog'.toTraceSeg,
          fun h ↦ (by cases h), fun _ ↦ hprog'⟩
      · refine ⟨⟨(e₁, τ₁, true), ⟨e', he', φ', hbad', hs2⟩⟩, he₁, hs1,
          fun h ↦ (by cases h), fun h ↦ (by cases h)⟩
    | true =>
      dsimp only [StateP] at hs
      rcases hs with ⟨e', he', φ', hbad', hprog'⟩
      exact ⟨⟨(e', φ', false), hbad'⟩, he', hprog'.toTraceSeg, fun _ ↦ hprog', fun _ ↦ hprog'⟩
  have hpb₀ : PolarBoundRhs S.defn ℓ k (.atom P us) := by
    refine ⟨fun Q hQ ↦ ?_, fun Q hQ ↦ ?_⟩
    · simp only [FOFormula.posPreds_atom, Finset.mem_singleton] at hQ
      subst hQ; exact Or.inr hPk.le
    · simp at hQ
  let seq : ℕ → { p : ℕ × FOFormula × Bool // StateP p } := fun m ↦
    Nat.rec ⟨(e₀, .atom P us, false), Or.inl ⟨he₀, hnmod, hpb₀⟩⟩
      (fun _ s ↦ Classical.choose (hstep s)) m
  have hlt : ∀ m, (seq m).1.1 < (seq (m + 1)).1.1 := fun m ↦
    (Classical.choose_spec (hstep (seq m))).1
  have hseg : ∀ m, IsBranchTraceSeg (searchTree S AllowCut sched) π
      (seq m).1.1 (seq (m + 1)).1.1 (seq m).1.2.1 (seq (m + 1)).1.2.1 := fun m ↦
    (Classical.choose_spec (hstep (seq m))).2.1
  have hprog : ∀ K : ℕ, ∃ k ≥ K, IsBranchProgSeg (searchTree S AllowCut sched) π
      (seq k).1.1 (seq (k + 1)).1.1 (seq k).1.2.1 (seq (k + 1)).1.2.1 := by
    intro K
    cases hflag : (seq (K + 1)).1.2.2 with
    | false => exact ⟨K, le_rfl, (Classical.choose_spec (hstep (seq K))).2.2.2 hflag⟩
    | true =>
      exact ⟨K + 1, Nat.le_succ K,
        (Classical.choose_spec (hstep (seq (K + 1)))).2.2.1 hflag⟩
  obtain ⟨T, hT⟩ := infinitelyProgressingTrace_of_segs (fun m ↦ (seq m).1.1)
    (fun m ↦ (seq m).1.2.1) hlt hseg hprog
  exact hnotrace ⟨(seq 0).1.1, T, hT⟩

private theorem ecAtomsAgree_all {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hfair : IsFairSchedule sched) (huntr : IsUntraceableBranch (searchTree S AllowCut sched) π)
    {O I : TwoValStruct (ECDom π)} {β : Ordinal.{0}} {A : Ordinal.{0} → ThreeValStruct (ECDom π)}
    (hterm : IsTerminalWfInduction S.defn O β A)
    (hIeq : I.toThreeValStruct = A β) (hOfunc : O.interpFunc = (ecContext S π).interpFunc)
    (hOpred : ∀ R ∉ S.defn.defPreds, O.interpPred R = (ecContext S π).interpPred R)
    {ℓ : PredSym → ℕ} (hℓ : S.defn.IsStratification ℓ) :
    ∀ (k : ℕ), ECAtomsAgreeBelow π I ℓ k := by
  rcases (isUntraceableBranch_iff (searchTree S AllowCut sched) π).mp huntr with ⟨hbr, _⟩
  have hIfunc : I.interpFunc = (ecContext S π).interpFunc := by
    have h1 : I.toThreeValStruct.interpFunc = (A β).interpFunc :=
      congrArg ThreeValStruct.interpFunc hIeq
    rw [TwoValStruct.toThreeValStruct_interpFunc, (hterm.1.expands β le_rfl).2.1, hOfunc] at h1
    exact h1
  have hparam : ∀ R ∉ S.defn.defPreds, ∀ vs : Fin R.arity → FOTerm,
      (FOFormula.atom R vs ∈ limitLhs π → I.ModelsFO (.atom R vs)) ∧
      (FOFormula.atom R vs ∈ limitRhs π → ¬ I.ModelsFO (.atom R vs)) := by
    intro R hR vs
    have hIp : I.interpPred R = (ecContext S π).interpPred R := by
      funext q
      have h1 : (I.toThreeValStruct).interpPred R q = (A β).interpPred R q := by rw [hIeq]
      rw [TwoValStruct.toThreeValStruct_interpPred, (hterm.1.expands β le_rfl).2.2 R hR q,
        hOpred R hR] at h1
      cases hi : I.interpPred R q <;> cases ho : (ecContext S π).interpPred R q <;>
        simp_all [Bool.toThreeVal]
    refine ⟨fun hL ↦ ?_, fun hR_mem hmod ↦ ?_⟩
    · rw [ecModelsFO_atom_iff, hIfunc, hIp]
      simp only [ec_eval_term_eq_quot]
      exact (ecContext_interpPred_mk_of_not_mem S hfair hbr hR vs).mpr hL
    · rw [ecModelsFO_atom_iff, hIfunc, hIp] at hmod
      simp only [ec_eval_term_eq_quot] at hmod
      have hL := (ecContext_interpPred_mk_of_not_mem S hfair hbr hR vs).mp hmod
      exact Set.disjoint_left.mp (limit_disjoint hbr) hL hR_mem
  intro k
  induction k using Nat.strong_induction_on with | ind k ih
  intro Q hQ vs
  rcases hQ with hnotdef | hlt
  · exact hparam Q hnotdef vs
  · by_cases hQdef : Q ∈ S.defn.defPreds
    · have hbelow : ECAtomsAgreeBelow π I ℓ (ℓ Q) := fun R hR ws ↦ by
        rcases hR with hRnot | hRlt
        · exact hparam R hRnot ws
        · exact ih (ℓ Q) hlt R (Or.inr hRlt) ws
      refine ⟨fun hL ↦ ecAtomsAgree_dirA hfair huntr hterm hIeq hOfunc hℓ hbelow hQdef rfl vs hL,
        fun hR hmod ↦ ?_⟩
      have hne := ecAtomsAgree_dirB hfair hbr hterm hIeq hOfunc hℓ hbelow le_rfl Q hQdef rfl vs hR
      apply hne
      rw [← hIeq, TwoValStruct.toThreeValStruct_interpPred]
      rw [ecModelsFO_atom_iff, hIfunc] at hmod
      simp only [ec_eval_term_eq_quot] at hmod
      rw [hmod]; rfl
    · exact hparam Q hQdef vs

private theorem ecHintikka_modelsFO {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} {π : ℕ → SearchNode S AllowCut sched}
    (hfair : IsFairSchedule sched) (huntr : IsUntraceableBranch (searchTree S AllowCut sched) π)
    {O I : TwoValStruct (ECDom π)} {β : Ordinal.{0}} {A : Ordinal.{0} → ThreeValStruct (ECDom π)}
    (hterm : IsTerminalWfInduction S.defn O β A)
    (hIeq : I.toThreeValStruct = A β) (hOfunc : O.interpFunc = (ecContext S π).interpFunc)
    (hOpred : ∀ R ∉ S.defn.defPreds, O.interpPred R = (ecContext S π).interpPred R)
    {ℓ : PredSym → ℕ} (hℓ : S.defn.IsStratification ℓ) (φ : FOFormula) :
    (φ ∈ limitLhs π → I.ModelsFO φ) ∧ (φ ∈ limitRhs π → ¬ I.ModelsFO φ) := by
  rcases (isUntraceableBranch_iff (searchTree S AllowCut sched) π).mp huntr with ⟨hbr, _⟩
  have hatoms := ecAtomsAgree_all hfair huntr hterm hIeq hOfunc hOpred hℓ
  have hIfunc : I.interpFunc = (ecContext S π).interpFunc := by
    have h1 : I.toThreeValStruct.interpFunc = (A β).interpFunc :=
      congrArg ThreeValStruct.interpFunc hIeq
    rw [TwoValStruct.toThreeValStruct_interpFunc, (hterm.1.expands β le_rfl).2.1, hOfunc] at h1
    exact h1
  suffices ∀ (c : ℕ) (ψ : FOFormula), ψ.complexity = c →
      (ψ ∈ limitLhs π → I.ModelsFO ψ) ∧ (ψ ∈ limitRhs π → ¬ I.ModelsFO ψ) from
    this φ.complexity φ rfl
  intro c
  induction c using Nat.strong_induction_on with | ind c ih =>
  intro ψ hc
  cases ψ with
  | top => exact ⟨fun _ ↦ rfl, fun hR ↦ False.elim (top_not_mem_limitRhs hbr hR)⟩
  | bot => exact ⟨fun hL ↦ False.elim (bot_not_mem_limitLhs hbr hL),
      fun _ hmod ↦ ThreeVal.noConfusion hmod⟩
  | eq t s =>
    refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
    · rw [ecModelsFO_eq_iff, hIfunc, ec_eval_term_eq_quot, ec_eval_term_eq_quot]
      exact Quotient.sound (ECTermSim.base hL)
    · rw [ecModelsFO_eq_iff, hIfunc, ec_eval_term_eq_quot, ec_eval_term_eq_quot] at hmod
      exact not_ecTermSim_of_mem_limitRhs_eq hfair hbr hR
        (@Quotient.exact _ (ecTermSetoid π) _ _ hmod)
  | atom P vs => exact hatoms (ℓ P + 1) P (Or.inr (Nat.lt_succ_self _)) vs
  | neg χ =>
    have hlt : χ.complexity < c := hc ▸ Nat.lt_succ_self _
    obtain ⟨ihL, ihR⟩ := ih _ hlt χ rfl
    exact ⟨fun hL ↦ ecModelsFO_neg_iff.mpr (ihR (limitLhs_neg hfair hbr hL)),
      fun hR hmod ↦ ecModelsFO_neg_iff.mp hmod (ihL (limitRhs_neg hfair hbr hR))⟩
  | conj χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := limitLhs_conj hfair hbr hL
      exact ecModelsFO_conj_iff.mpr ⟨(ih _ hlt₁ χ₁ rfl).1 h₁, (ih _ hlt₂ χ₂ rfl).1 h₂⟩
    · obtain ⟨hm₁, hm₂⟩ := ecModelsFO_conj_iff.mp hmod
      exact (limitRhs_conj hfair hbr hR).elim
        (fun h₁ ↦ (ih _ hlt₁ χ₁ rfl).2 h₁ hm₁) (fun h₂ ↦ (ih _ hlt₂ χ₂ rfl).2 h₂ hm₂)
  | disj χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
    · exact ecModelsFO_disj_iff.mpr ((limitLhs_disj hfair hbr hL).imp
        (ih _ hlt₁ χ₁ rfl).1 (ih _ hlt₂ χ₂ rfl).1)
    · obtain ⟨h₁, h₂⟩ := limitRhs_disj hfair hbr hR
      exact (ecModelsFO_disj_iff.mp hmod).elim
        ((ih _ hlt₁ χ₁ rfl).2 h₁) ((ih _ hlt₂ χ₂ rfl).2 h₂)
  | imp χ₁ χ₂ =>
    have hlt₁ : χ₁.complexity < c := by rw [← hc]; change χ₁.complexity < _ + _ + 1; omega
    have hlt₂ : χ₂.complexity < c := by rw [← hc]; change χ₂.complexity < _ + _ + 1; omega
    refine ⟨fun hL ↦ ecModelsFO_imp_iff.mpr fun hm₁ ↦ ?_, fun hR hmod ↦ ?_⟩
    · exact (limitLhs_imp hfair hbr hL).elim
        (fun h₁ ↦ False.elim ((ih _ hlt₁ χ₁ rfl).2 h₁ hm₁)) ((ih _ hlt₂ χ₂ rfl).1)
    · obtain ⟨h₁, h₂⟩ := limitRhs_imp hfair hbr hR
      exact (ih _ hlt₂ χ₂ rfl).2 h₂ (ecModelsFO_imp_iff.mp hmod ((ih _ hlt₁ χ₁ rfl).1 h₁))
  | all x χ =>
    refine ⟨fun hL ↦ ecModelsFO_all_iff.mpr fun a ↦ ?_, fun hR hmod ↦ ?_⟩
    · obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      have hlt : (χ.subst x t).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub := (ih _ hlt (χ.subst x t) rfl).1 (limitLhs_all hfair hbr hL t)
      rwa [ecModelsFO_subst_iff, hIfunc, ec_eval_term_eq_quot] at hsub
    · obtain ⟨z, hz⟩ := limitRhs_all hfair hbr hR
      have hlt : (χ.subst x (.var z)).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub := (ih _ hlt (χ.subst x (.var z)) rfl).2 hz
      rw [ecModelsFO_subst_iff] at hsub
      exact hsub (ecModelsFO_all_iff.mp hmod _)
  | ex x χ =>
    refine ⟨fun hL ↦ ?_, fun hR hmod ↦ ?_⟩
    · obtain ⟨z, hz⟩ := limitLhs_ex hfair hbr hL
      have hlt : (χ.subst x (.var z)).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub := (ih _ hlt (χ.subst x (.var z)) rfl).1 hz
      rw [ecModelsFO_subst_iff] at hsub
      exact ecModelsFO_ex_iff.mpr ⟨_, hsub⟩
    · obtain ⟨a, ha⟩ := ecModelsFO_ex_iff.mp hmod
      obtain ⟨t, rfl⟩ := Quotient.exists_rep a
      have hlt : (χ.subst x t).complexity < c := by
        rw [← hc, FOFormula.complexity_subst]; exact Nat.lt_succ_self _
      have hsub := (ih _ hlt (χ.subst x t) rfl).2 (limitRhs_ex hfair hbr hR t)
      rw [ecModelsFO_subst_iff, hIfunc, ec_eval_term_eq_quot] at hsub
      exact hsub ha

end ECBranchTheory

/-! ### Section 4: EC-Completeness, Cut-Restriction, Cut-Free Completeness, and Cut-Elimination -/

/-- Theorem 7.4 (EC-Completeness, `cut-elimination.tex`
lines 51–55): every well-founded-valid $\mathrm{FO(ID)}$-sequent with a stratified definition
is EC-provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem thm_ec_completeness (S : FOIDSequent) (hstrat : S.defn.IsStratified)
    (hvalid : S.IsWfValid) : S.IsECInfProvable := by
  obtain ⟨sched, hfair⟩ := exists_fair_schedule S.defn S.defn.IsElementaryCutFormula
  let T := searchTree S S.defn.IsElementaryCutFormula sched
  have hec : T.IsECDerivation S.defn := searchTree_isECDerivation S (fun _ h ↦ h) sched
  refine ⟨SearchNode S S.defn.IsElementaryCutFormula sched, T,
    ⟨searchTree_root_label S _ sched, searchTree_isPreProof S _ sched, ?_⟩, hec⟩
  by_contra hntc
  obtain ⟨π, huntr⟩ := exists_untraceableBranch_of_not_hasTraceCondition hntc
  rcases (isUntraceableBranch_iff T π).mp huntr with ⟨hbr, _⟩
  let O := ecContext S π
  obtain ⟨W, ⟨β, A, hterm, rfl⟩, htwo⟩ := S.defn.isTotalInContext_of_isStratified hstrat O
  let I : TwoValStruct (ECDom π) :=
    { voc := (A β).voc
      interpFunc := (A β).interpFunc
      interpPred := fun P args ↦ decide ((A β).interpPred P args = .t) }
  have hIeq : I.toThreeValStruct = A β := by
    refine ThreeValStruct.ext rfl rfl (funext fun P ↦ funext fun args ↦ ?_)
    change Bool.toThreeVal (decide ((A β).interpPred P args = .t)) = (A β).interpPred P args
    have hv := htwo P args
    cases h : (A β).interpPred P args
    · rfl
    · exact False.elim (hv h)
    · rfl
  have hImod : I.ModelsWfDef S.defn := modelsWfDef_of_terminalWfInduction hterm hIeq
  rcases (FOIDDef.isStratified_iff S.defn).mp hstrat with ⟨ℓ, hℓ⟩
  have hhint := ecHintikka_modelsFO hfair huntr hterm hIeq rfl (fun _ _ ↦ rfl) hℓ
  obtain ⟨ψ, hψR, hψmod⟩ := hvalid (ECDom π) I hImod fun φ hφ ↦
    (hhint φ).1 (lhs_subset_limitLhs hbr hφ)
  exact (hhint ψ).2 (rhs_subset_limitRhs hbr hψR) hψmod

/-- Theorem 7.5 (Cut-Restriction, `cut-elimination.tex`
lines 57–61): every $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-provable sequent with a stratified
definition is EC-provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem thm_cut_restriction (S : FOIDSequent) (hstrat : S.defn.IsStratified)
    (hprov : S.IsInfProvable) : S.IsECInfProvable :=
  thm_ec_completeness S hstrat (thm_soundness_inf hprov)

/-- Theorem 7.1 (Cut-Free Completeness, `cut-elimination.tex`
lines 21–24): every well-founded-valid $\mathrm{FO(ID)}$-sequent with a positive definition is
cut-free provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem thm_cut_free_completeness (S : FOIDSequent) (hpos : S.defn.IsPositive)
    (hvalid : S.IsWfValid) : S.IsCutFreeInfProvable :=
  (S.isECInfProvable_iff_isCutFreeInfProvable_of_isPositive hpos).mp
    (thm_ec_completeness S (S.defn.isStratified_of_isPositive hpos) hvalid)

/-- Theorem 7.2 (Cut-Elimination, `cut-elimination.tex`
lines 27–31): every $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-provable sequent with a positive
definition is cut-free provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem thm_cut_elimination (S : FOIDSequent) (hpos : S.defn.IsPositive)
    (hprov : S.IsInfProvable) : S.IsCutFreeInfProvable :=
  thm_cut_free_completeness S hpos (thm_soundness_inf hprov)

end Papers.arxiv_2609_26337

