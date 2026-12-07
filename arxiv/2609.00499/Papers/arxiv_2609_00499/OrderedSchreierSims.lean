module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2609_00499.PSGSProto

/-!
# Ordered Schreier–Sims Construction and Abelian `FPC` Corollary (`sec:subgroup_comp`, §4.3–4.4)

Formalizes the simultaneous fixed-point (`sifp3`) iterative PSGS insertion engine, PSGS prototype
construction (`protoTableFormula`, `protoListFormula`, `corol_proto_psgs`), PSGS saturation
(`satTableFormula`, `satListFormula`, `lem_sat_sgs`), the main ordered Schreier–Sims theorem in
`FP + ord` (`thm_ordered_schreier_sims`), and the `ord`-free `FPC` theorem for abelian ambient
groups (`corol_use_of_ord_op`) from Section 4.3–4.4 (`SubgroupComputation.tex:21-26, 181-250`) and
Appendix A (`appendix.tex:122-270`) of Anatole Dahan, *Subgroup Accessibility in Group Order Logic*
(`arXiv:2609.00499`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u v


/-! ### PSGS Saturation (`lem:sat_sgs`, `SubgroupComputation.tex:221-225`) -/

private lemma cast_dep_fin_eq {L : ℕ} {P : Fin L → Type*} (f : ∀ idx : Fin L, P idx)
    {j i : Fin L} (hji : j.val = i.val) (hc : P j = P i) :
    cast hc (f j) = f i := by
  cases Fin.ext hji
  rfl

section Saturation
variable {sig : TypedRelSig.{v}}

private lemma fin2_mul_le (a : Fin 2) (m : ℕ) : a.val * m ≤ m := by
  simpa only [one_mul] using Nat.mul_le_mul_right m (Nat.le_of_lt_succ a.isLt)

private def satEntryFormula (a : Fin 2) (k r : ℕ) (wt : List VarSort) (Δ : List (List VarSort)) :
    FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate (2 * (1 + 2 * k + r)) .numb) :=
  let wk := List.replicate k VarSort.numb
  let wr := List.replicate r VarSort.numb
  let m_single := 1 + 2 * k + r
  let wm := List.replicate (2 * m_single) VarSort.numb
  let Γ_c := (wt ++ wt) ++ wm
  let base := (wt ++ wt).length + a.val * m_single
  let hnumb_all : ∀ (off : ℕ) (_ : (wt ++ wt).length ≤ off) (_ : off < Γ_c.length),
      Γ_c[off] = .numb := fun off hlo _ ↦ by
    rw [List.getElem_append_right hlo]; simp [wm]
  let htag : Γ_c[base]'(by
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega) = .numb :=
    hnumb_all base (by simp [base]) (by
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega)
  let p_st : Fin (wt ++ wt).length → Fin Γ_c.length := fun i ↦
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt
      (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by simp only [List.length_append]; omega)⟩
  let hp_st (i : Fin (wt ++ wt).length) : Γ_c[p_st i] = (wt ++ wt)[i] :=
    List.getElem_append_left i.isLt
  let p_μ : Fin wk.length → Fin Γ_c.length :=
    repIdx (base + 1) (by
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega)
  let hp_μ : ∀ i, Γ_c[p_μ i] = wk[i] := repSort fun i ↦
    hnumb_all _ (by simp [base]; omega) (by
      have hi : i.val < k := by simp
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega)
  let p_ν : Fin wk.length → Fin Γ_c.length :=
    repIdx (base + 1 + k) (by
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega)
  let hp_ν : ∀ i, Γ_c[p_ν i] = wk[i] := repSort fun i ↦
    hnumb_all _ (by simp [base]; omega) (by
      have hi : i.val < k := by simp
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega)
  let p_lam : Fin wr.length → Fin Γ_c.length :=
    repIdx (base + 1 + 2 * k) (by
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega)
  let hp_lam : ∀ i, Γ_c[p_lam i] = wr[i] := repSort fun i ↦
    hnumb_all _ (by simp [base]; omega) (by
      have hi : i.val < r := by simp
      simp only [Γ_c, wm, base, m_single, List.length_append, List.length_replicate]
      have := fin2_mul_le a (1 + 2 * k + r); omega)
  .or
    (.and (atNumbIdx zeroNumb
        ⟨base, by
          simp only [base, m_single, List.length_append, List.length_replicate]
          have := fin2_mul_le a (1 + 2 * k + r); omega⟩ htag)
      (.predVar ⟨0, by simp⟩ fun i ↦
        varAt (pairIdx p_μ (pairIdx p_ν p_st) i) (pairIdx_sort hp_μ (pairIdx_sort hp_ν hp_st) i)))
    (.and (atNumbIdx oneNumbFormula
        ⟨base, by
          simp only [base, m_single, List.length_append, List.length_replicate]
          have := fin2_mul_le a (1 + 2 * k + r); omega⟩ htag)
      (.predVar ⟨1, by simp⟩ fun i ↦
        varAt (pairIdx p_lam p_st i) (pairIdx_sort hp_lam hp_st i)))

private def satTagVal {A : Type u} [Fintype A] (a : Fin 2) (k r : ℕ)
    (p : Tuple A (List.replicate (2 * (1 + 2 * k + r)) .numb)) : ℕ :=
  (numbFin (cast (congrArg (SortVal A) (by simp))
    (p ⟨a.val * (1 + 2 * k + r), by
      simp only [List.length_replicate]; have := fin2_mul_le a (1 + 2 * k + r); omega⟩))).val

private def satMuProj {A : Type u} [Fintype A] (a : Fin 2) (k r : ℕ)
    (p : Tuple A (List.replicate (2 * (1 + 2 * k + r)) .numb)) :
    Tuple A (List.replicate k .numb) := fun i ↦
  cast (congrArg (SortVal A) (by simp))
    (p ⟨a.val * (1 + 2 * k + r) + 1 + i.val, by
      have hi : i.val < k := by simpa using i.isLt
      simp only [List.length_replicate]; have := fin2_mul_le a (1 + 2 * k + r); omega⟩)

private def satNuProj {A : Type u} [Fintype A] (a : Fin 2) (k r : ℕ)
    (p : Tuple A (List.replicate (2 * (1 + 2 * k + r)) .numb)) :
    Tuple A (List.replicate k .numb) := fun i ↦
  cast (congrArg (SortVal A) (by simp))
    (p ⟨a.val * (1 + 2 * k + r) + 1 + k + i.val, by
      have hi : i.val < k := by simpa using i.isLt
      simp only [List.length_replicate]; have := fin2_mul_le a (1 + 2 * k + r); omega⟩)

private def satLamProj {A : Type u} [Fintype A] (a : Fin 2) (k r : ℕ)
    (p : Tuple A (List.replicate (2 * (1 + 2 * k + r)) .numb)) :
    Tuple A (List.replicate r .numb) := fun i ↦
  cast (congrArg (SortVal A) (by simp))
    (p ⟨a.val * (1 + 2 * k + r) + 1 + 2 * k + i.val, by
      have hi : i.val < r := by simpa using i.isLt
      simp only [List.length_replicate]; have := fin2_mul_le a (1 + 2 * k + r); omega⟩)

private lemma eval_satEntryFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    (a : Fin 2) (k r : ℕ) (wt : List VarSort) {Δ : List (List VarSort)}
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I : PredAssign A Δ)
    (st : Tuple A (wt ++ wt))
    (p : Tuple A (List.replicate (2 * (1 + 2 * k + r)) .numb)) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
      (satEntryFormula (sig := sig) a k r wt Δ) (appendTuple st p) ↔
      (satTagVal a k r p = 0 ∧ psgsTableSlice R' (satMuProj a k r p) (satNuProj a k r p) st) ∨
      (satTagVal a k r p = 1 ∧ psgsListSlice S' (satLamProj a k r p) st) := by
  let m_single := 1 + 2 * k + r
  let μ_p := satMuProj a k r p
  let ν_p := satNuProj a k r p
  let lam_p := satLamProj a k r p
  let I₂ := PredAssign.cons R' (PredAssign.cons S' I)
  let u := appendTuple st p
  have htag_eq :
      ∀ {idx : Fin ((wt ++ wt ++ List.replicate (2 * (1 + 2 * k + r)) VarSort.numb).length)}
        (hidx : idx.val = (wt ++ wt).length + a.val * m_single)
        (hc : SortVal A ((wt ++ wt ++ List.replicate (2 * (1 + 2 * k + r)) VarSort.numb)[idx]) =
          SortVal A .numb),
        cast hc (u idx) =
          (cast (congrArg (SortVal A) (by simp))
            (p ⟨a.val * (1 + 2 * k + r), by
              simp only [List.length_replicate]
              have := fin2_mul_le a (1 + 2 * k + r); omega⟩) : SortVal A .numb) :=
    fun hidx hc ↦ eq_of_heq ((cast_heq hc _).trans
      ((appendTuple_get_right_heq st p hidx).trans (cast_heq _ _).symm))
  have hst : ∀ i : Fin (wt ++ wt).length,
      HEq (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by
          simp only [List.length_append]; omega)⟩)
        (st i) :=
    fun i ↦ appendTuple_get_left_heq st p rfl
  have hμ : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + a.val * m_single + 1 + i.val, by
        have hi : i.val < k := by simpa using i.isLt
        simp only [List.length_append, List.length_replicate, m_single]
        have := fin2_mul_le a (1 + 2 * k + r); omega⟩) (μ_p i) := fun i ↦
    (appendTuple_get_right_heq st p
      (j := ⟨a.val * m_single + 1 + i.val, by
        have hi : i.val < k := by simpa using i.isLt
        simp only [List.length_replicate, m_single]
        have := fin2_mul_le a (1 + 2 * k + r); omega⟩)
      (by dsimp; omega)).trans (cast_heq _ _).symm
  have hν : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + a.val * m_single + 1 + k + i.val, by
        have hi : i.val < k := by simpa using i.isLt
        simp only [List.length_append, List.length_replicate, m_single]
        have := fin2_mul_le a (1 + 2 * k + r); omega⟩) (ν_p i) := fun i ↦
    (appendTuple_get_right_heq st p
      (j := ⟨a.val * m_single + 1 + k + i.val, by
        have hi : i.val < k := by simpa using i.isLt
        simp only [List.length_replicate, m_single]
        have := fin2_mul_le a (1 + 2 * k + r); omega⟩)
      (by dsimp; omega)).trans (cast_heq _ _).symm
  have hlam : ∀ i : Fin (List.replicate r VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + a.val * m_single + 1 + 2 * k + i.val, by
        have hi : i.val < r := by simpa using i.isLt
        simp only [List.length_append, List.length_replicate, m_single]
        have := fin2_mul_le a (1 + 2 * k + r); omega⟩) (lam_p i) := fun i ↦
    (appendTuple_get_right_heq st p
      (j := ⟨a.val * m_single + 1 + 2 * k + i.val, by
        have hi : i.val < r := by simpa using i.isLt
        simp only [List.length_replicate, m_single]
        have := fin2_mul_le a (1 + 2 * k + r); omega⟩)
      (by dsimp; omega)).trans (cast_heq _ _).symm
  rw [satEntryFormula, evalFormula_or, evalFormula_and, evalFormula_and]
  refine or_congr (and_congr ?_ ?_) (and_congr ?_ ?_)
  · rw [evalFormula_atNumbIdx, evalFormula_zeroNumb, htag_eq rfl]; rfl
  · rw [evalFormula_predVar, psgsTableSlice_apply]
    exact iff_of_eq (congrArg R' (funext fun i ↦ evalTerm_varAt_heq (sig := sig) A I₂ _ _ u
      (pairIdx_heq _ _ u μ_p (appendTuple ν_p st) hμ (pairIdx_heq _ _ u ν_p st hν hst) i)))
  · rw [evalFormula_atNumbIdx, evalFormula_oneNumbFormula, htag_eq rfl]; rfl
  · rw [evalFormula_predVar, psgsListSlice_apply]
    exact iff_of_eq (congrArg S' (funext fun i ↦ evalTerm_varAt_heq (sig := sig) A I₂ _ _ u
      (pairIdx_heq _ _ u lam_p st hlam hst i)))

private def satEnumFormula (k r : ℕ) (wt : List VarSort) (Δ : List (List VarSort)) :
    FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate (2 * (1 + 2 * k + r)) .numb) :=
  permCompFormula (satEntryFormula (sig := sig) 1 k r wt Δ)
    (satEntryFormula (sig := sig) 0 k r wt Δ)

/-- `FP + ord` transversal-table saturation formula `satTable(R, S)` (`lem:sat_sgs`,
`SubgroupComputation.tex:221-225`, `appendix.tex:230`). -/
def satTableFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig [psgsTableWord k wt, psgsListWord (2 * wt.length) wt]
      (psgsTableWord k wt) :=
  iterInsertTableFormula true φ_mem
    (.predVar ⟨0, by simp⟩ fun i ↦ .var i)
    (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
    (satEnumFormula k (2 * wt.length) wt [psgsTableWord k wt, psgsListWord (2 * wt.length) wt])

/-- `FP + ord` residual-list saturation formula `satList(R, S)` (`lem:sat_sgs`,
`SubgroupComputation.tex:221-225`, `appendix.tex:231`). -/
def satListFormula {k : ℕ} {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb)) :
    FPOrdFormula sig [psgsTableWord k wt, psgsListWord (2 * wt.length) wt]
      (psgsListWord (2 * wt.length) wt) :=
  iterInsertListFormula true φ_mem
    (.predVar ⟨0, by simp⟩ fun i ↦ .var i)
    (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
    (satEnumFormula k (2 * wt.length) wt [psgsTableWord k wt, psgsListWord (2 * wt.length) wt])

private lemma satEntry_dichotomy_and_stable {A : Type u} [Fintype A] [TypedStructure sig A]
    [Nonempty A] (a : Fin 2) {k r m_c : ℕ} {wt : List VarSort}
    {Δ : List (List VarSort)} (I : PredAssign A Δ)
    {K_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    {R' : Tuple A (psgsTableWord k wt) → Prop} {S' : Tuple A (psgsListWord r wt) → Prop}
    (hP : RepresentsPSGSPrototypeCount k r m_c K_chain R' S')
    (p : Tuple A (List.replicate (2 * (1 + 2 * k + r)) .numb)) :
    (∀ st, ¬ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
        (satEntryFormula (sig := sig) a k r wt Δ) (appendTuple st p)) ∨
      ∃ τ ∈ K_chain 0,
        IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
          (satEntryFormula (sig := sig) a k r wt Δ) (appendTuple st p)) τ ∧
        ∀ {R'' : Tuple A (psgsTableWord k wt) → Prop} {S'' : Tuple A (psgsListWord r wt) → Prop},
          (∀ μ ν, (∃ st, psgsTableSlice R' μ ν st) →
            psgsTableSlice R'' μ ν = psgsTableSlice R' μ ν) →
          (∀ lam, (∃ st, psgsListSlice S' lam st) → psgsListSlice S'' lam = psgsListSlice S' lam) →
          IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R'' (PredAssign.cons S'' I))
            (satEntryFormula (sig := sig) a k r wt Δ) (appendTuple st p)) τ := by
  obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
  obtain ⟨hdichR, hdichS⟩ := representsPSGSPrototypeCount_slice_dichotomy hP
  let b_val := satTagVal a k r p
  let μ_p := satMuProj a k r p
  let ν_p := satNuProj a k r p
  let lam_p := satLamProj a k r p
  by_cases hb0 : b_val = 0
  · rcases hdichR μ_p ν_p with hemp | ⟨τ, hτ⟩
    · left; intro st; rw [eval_satEntryFormula]; simp [b_val, μ_p, ν_p, hb0, hemp st]
    · right
      have hτK0 : τ ∈ K_chain 0 := by
        by_cases hμ : numbTupleVal μ_p < (Fintype.card A) ^ k
        · obtain ⟨c, _, _, hocc, hemp_r, _, _⟩ := hP.row_seg ⟨numbTupleVal μ_p, hμ⟩
          have hμeq : natToNumbTuple A k (numbTupleVal μ_p) = μ_p := natToNumbTuple_numbTupleVal μ_p
          by_cases hν : numbTupleVal ν_p < c
          · obtain ⟨ρ, hρK, hρ⟩ := hocc ν_p hν
            rw [hμeq] at hρ
            exact hP.antitone (Fin.zero_le _) ((isPermGraph_unique hτ hρ) ▸ hρK)
          · exact False.elim (hemp_r ν_p (Nat.le_of_not_lt hν) (appendTuple s₀ (τ s₀))
              (by rw [hμeq]; exact (hτ s₀ (τ s₀)).mpr rfl))
        · exact False.elim (hP.table_out_empty μ_p ν_p (Or.inl (Nat.le_of_not_lt hμ))
            (appendTuple s₀ (τ s₀)) ((hτ s₀ (τ s₀)).mpr rfl))
      refine ⟨τ, hτK0, fun s t ↦ ?_, fun hRp _ s t ↦ ?_⟩
      · dsimp only; rw [eval_satEntryFormula]; simp [b_val, μ_p, ν_p, hb0, hτ s t]
      · dsimp only; rw [eval_satEntryFormula]
        rw [hRp μ_p ν_p ⟨appendTuple s₀ (τ s₀), (hτ s₀ (τ s₀)).mpr rfl⟩]
        simp [b_val, μ_p, ν_p, hb0, hτ s t]
  · by_cases hb1 : b_val = 1
    · rcases hdichS lam_p with hemp | ⟨τ, hτ⟩
      · left; intro st; rw [eval_satEntryFormula]; simp [b_val, lam_p, hb1, hemp st]
      · right
        have hτK0 : τ ∈ K_chain 0 := by
          by_cases hlam : numbTupleVal lam_p < m_c
          · obtain ⟨ρ, hρK, hρ⟩ := hP.list_occupied lam_p hlam
            exact hP.antitone (Fin.zero_le _) ((isPermGraph_unique hτ hρ) ▸ hρK)
          · exact False.elim (hP.list_empty lam_p (Nat.le_of_not_lt hlam) (appendTuple s₀ (τ s₀))
              ((hτ s₀ (τ s₀)).mpr rfl))
        refine ⟨τ, hτK0, fun s t ↦ ?_, fun _ hSp s t ↦ ?_⟩
        · dsimp only; rw [eval_satEntryFormula]; simp [b_val, lam_p, hb1, hτ s t]
        · dsimp only; rw [eval_satEntryFormula]
          rw [hSp lam_p ⟨appendTuple s₀ (τ s₀), (hτ s₀ (τ s₀)).mpr rfl⟩]
          simp [b_val, lam_p, hb1, hτ s t]
    · left; intro st; rw [eval_satEntryFormula]; simp [b_val, hb0, hb1]

/-- **Lemma (`lem:sat_sgs`, `SubgroupComputation.tex:221-225`)**: `satTableFormula` and
`satListFormula` saturate any irredundant PSGS prototype `(R_rel, S_rel)` for `K_j = K_0 ⊓ G_j`
into a genuine PSGS for the same subgroup chain `K_j`. -/
theorem lem_sat_sgs {k : ℕ} (hk : 1 ≤ k) {wt : List VarSort}
    (φ_mem : FPOrdFormula (sigExtendRel sig (wt ++ wt)) [] (List.replicate k .numb))
    (A : Type u) [Fintype A] [TypedStructure sig A] [Nonempty A]
    {G_chain K_chain : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    (hG_anti : Antitone G_chain)
    (hG_idx : ∀ i : Fin ((Fintype.card A) ^ k),
      (G_chain i.succ).relIndex (G_chain i.castSucc) ≤ (Fintype.card A) ^ k)
    (hWit : ∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
      ρ ∈ G_chain i.castSucc →
        (ρ ∈ G_chain i.succ ↔
          @evalFormula (sigExtendRel sig (wt ++ wt)) A _
            (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
            (natToNumbTuple A k i.val)))
    (hKG : ∀ j : Fin ((Fintype.card A) ^ k + 1), K_chain j = K_chain 0 ⊓ G_chain j)
    {R_rel : Tuple A (psgsTableWord k wt) → Prop}
    {S_rel : Tuple A (psgsListWord (2 * wt.length) wt) → Prop}
    (hProto : RepresentsOrdPSGSPrototype k K_chain R_rel S_rel) :
    let I_in : PredAssign A [psgsTableWord k wt, psgsListWord (2 * wt.length) wt] :=
      PredAssign.cons R_rel (PredAssign.cons S_rel PredAssign.nil)
    RepresentsPSGS k (2 * wt.length) K_chain
      (evalFormula A I_in (satTableFormula φ_mem))
      (evalFormula A I_in (satListFormula φ_mem)) := by
  intro I_in
  classical
  rcases hProto with ⟨m_init, hP_init, hirr_init⟩
  obtain ⟨s₀⟩ := tuple_nonempty_of_nonempty (A := A) wt
  let r := 2 * wt.length
  have hK0_le : K_chain 0 ≤ G_chain 0 := by rw [hKG 0]; exact inf_le_right
  have hK_eq : (fun j ↦ K_chain 0 ⊓ G_chain j) = K_chain := funext fun j ↦ (hKG j).symm
  have hR_in : evalFormula A I_in (.predVar (sig := sig) ⟨0, by simp⟩ fun i ↦ .var i) = R_rel := by
    funext x; rfl
  have hS_in : evalFormula A I_in (.predVar (sig := sig) ⟨1, by simp⟩ fun i ↦ .var i) = S_rel := by
    funext x; rfl
  obtain ⟨K_fin, m_fin, hKi, hKt, _, hPf, _, hAll⟩ :=
    iterInsert_spec A true hk I_in φ_mem
      (.predVar ⟨0, by simp⟩ fun i ↦ .var i)
      (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
      (satEnumFormula (sig := sig) k r wt [psgsTableWord k wt, psgsListWord r wt])
      hG_anti hG_idx hWit (le_rfl : K_chain 0 ≤ K_chain 0) hK0_le
      (by rw [hR_in, hS_in, hK_eq]; exact hP_init)
      (Or.inl ⟨rfl, rfl, by rw [hS_in]; exact hirr_init⟩)
      (fun {m_c} {K₀} {R'} {S'} hK₀ hP' p σ hσ ↦ by
        rcases satEntry_dichotomy_and_stable (sig := sig) 0 I_in hP' p with
          hemp0 | ⟨τ₀, hτ₀K, hτ₀, hst0⟩
        · exfalso
          have h := (hσ s₀ (σ s₀)).mpr rfl
          rw [satEnumFormula, evalFormula_permCompFormula] at h
          rcases h with ⟨z, _, hz0⟩; exact hemp0 _ hz0
        · rcases satEntry_dichotomy_and_stable (sig := sig) 1 I_in hP' p with
            hemp1 | ⟨τ₁, hτ₁K, hτ₁, hst1⟩
          · exfalso
            have h := (hσ s₀ (σ s₀)).mpr rfl
            rw [satEnumFormula, evalFormula_permCompFormula] at h
            rcases h with ⟨z, hz1, _⟩; exact hemp1 _ hz1
          · have hcomp := isPermGraph_permCompFormula A
              (PredAssign.cons R' (PredAssign.cons S' I_in)) hτ₁ hτ₀
            have heq := isPermGraph_unique hσ hcomp; subst heq
            have h1 : τ₀ ∈ K_chain 0 := hK₀ hτ₀K.1
            have h2 : τ₁ ∈ K_chain 0 := hK₀ hτ₁K.1
            exact ⟨(K_chain 0).mul_mem h1 h2, fun hRp hSp ↦
              isPermGraph_permCompFormula A _ (hst1 hRp hSp) (hst0 hRp hSp)⟩)
  have hKf_eq : K_fin = K_chain 0 := le_antisymm hKt hKi
  rw [hKf_eq, hK_eq] at hPf
  let R_fin := evalFormula A I_in (satTableFormula φ_mem)
  let S_fin := evalFormula A I_in (satListFormula φ_mem)
  -- Helper: pack (b, μ, ν, lam) for a = 0 and a = 1 into Tuple A (List.replicate (2 * m_single)
  -- .numb):
  let m_single := 1 + 2 * k + r
  let packIdx (b₀ b₁ : Fin 2) (μ₀ ν₀ μ₁ ν₁ : Tuple A (List.replicate k .numb))
      (lam₀ lam₁ : Tuple A (List.replicate r .numb)) :
      Tuple A (List.replicate (2 * m_single) .numb) := fun ⟨idx, hidx⟩ ↦
    let q := idx / m_single
    let rem := idx % m_single
    let b_q := if q = 0 then b₀ else b₁
    let μ_q := if q = 0 then μ₀ else μ₁
    let ν_q := if q = 0 then ν₀ else ν₁
    let lam_q := if q = 0 then lam₀ else lam₁
    cast (congrArg (SortVal A) (by simp))
      (if rem = 0 then mkNumb ⟨b_q.val, lt_of_lt_of_le b_q.isLt (Nat.succ_le_succ Fintype.card_pos)⟩
       else if h1 : rem < 1 + k then
         cast (congrArg (SortVal A) (by simp)) (μ_q ⟨rem - 1, by simp; omega⟩)
       else if h2 : rem < 1 + 2 * k then
         cast (congrArg (SortVal A) (by simp)) (ν_q ⟨rem - 1 - k, by simp; omega⟩)
       else
         cast (congrArg (SortVal A) (by simp))
           (lam_q ⟨rem - 1 - 2 * k, by
             have hrem : rem < m_single := Nat.mod_lt _ (by simp [m_single])
             simp [m_single] at hrem ⊢; omega⟩))
  have hpack_entry : ∀ (b₀ b₁ : Fin 2) (μ₀ ν₀ μ₁ ν₁ : Tuple A (List.replicate k .numb))
      (lam₀ lam₁ : Tuple A (List.replicate r .numb)) (a : Fin 2) (st : Tuple A (wt ++ wt)),
      evalFormula A (PredAssign.cons R_fin (PredAssign.cons S_fin I_in))
        (satEntryFormula (sig := sig) a k r wt _)
        (appendTuple st (packIdx b₀ b₁ μ₀ ν₀ μ₁ ν₁ lam₀ lam₁)) ↔
        let b_a := if a.val = 0 then b₀ else b₁
        let μ_a := if a.val = 0 then μ₀ else μ₁
        let ν_a := if a.val = 0 then ν₀ else ν₁
        let lam_a := if a.val = 0 then lam₀ else lam₁
        (b_a.val = 0 ∧ psgsTableSlice R_fin μ_a ν_a st) ∨
        (b_a.val = 1 ∧ psgsListSlice S_fin lam_a st) := by
    intro b₀ b₁ μ₀ ν₀ μ₁ ν₁ lam₀ lam₁ a st
    rw [eval_satEntryFormula]
    have hm_pos : 0 < m_single := by simp [m_single]
    have hdiv : ∀ (off : ℕ) (_ : off < m_single), (a.val * m_single + off) / m_single = a.val :=
      fun off hoff ↦ by
        rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_zero_iff.mpr (Or.inr hoff), add_zero]
    have hmod : ∀ (off : ℕ) (_ : off < m_single), (a.val * m_single + off) % m_single = off :=
      fun off hoff ↦ by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
    have hb_eq : satTagVal a k r (packIdx b₀ b₁ μ₀ ν₀ μ₁ ν₁ lam₀ lam₁) =
        (if a.val = 0 then b₀ else b₁).val := by
      have hd0 := hdiv 0 hm_pos; have hm0 := hmod 0 hm_pos
      simp only [add_zero] at hd0 hm0
      dsimp only [satTagVal, packIdx, m_single] at hd0 hm0 ⊢
      simp [hd0, hm0, cast_cast]
    have hμ_eq : satMuProj a k r (packIdx b₀ b₁ μ₀ ν₀ μ₁ ν₁ lam₀ lam₁) =
        (if a.val = 0 then μ₀ else μ₁) := by
      ext i; have hi : i.val < k := by simpa using i.isLt
      have hoff : 1 + i.val < m_single := by simp [m_single]; omega
      have hd1 := hdiv (1 + i.val) hoff; have hm1 := hmod (1 + i.val) hoff
      simp only [← Nat.add_assoc] at hd1 hm1
      dsimp only [satMuProj, packIdx, m_single] at hd1 hm1 ⊢
      have h0 : ¬ ((a.val * (1 + 2 * k + r) + 1 + i.val) % (1 + 2 * k + r) = 0) := by omega
      have h1 : (a.val * (1 + 2 * k + r) + 1 + i.val) % (1 + 2 * k + r) < 1 + k := by omega
      simp only [h0, ↓reduceIte, h1, ↓reduceDIte, hd1, cast_cast]
      exact cast_dep_fin_eq _ (by dsimp only; omega) _
    have hν_eq : satNuProj a k r (packIdx b₀ b₁ μ₀ ν₀ μ₁ ν₁ lam₀ lam₁) =
        (if a.val = 0 then ν₀ else ν₁) := by
      ext i; have hi : i.val < k := by simpa using i.isLt
      have hoff : 1 + k + i.val < m_single := by simp [m_single]; omega
      have hd1 : (a.val * m_single + 1 + k + i.val) / m_single = a.val := by
        simpa [Nat.add_assoc] using hdiv (1 + k + i.val) hoff
      have hm1 : (a.val * m_single + 1 + k + i.val) % m_single = 1 + k + i.val := by
        simpa [Nat.add_assoc] using hmod (1 + k + i.val) hoff
      dsimp only [satNuProj, packIdx, m_single] at hd1 hm1 ⊢
      have h0 : ¬ ((a.val * (1 + 2 * k + r) + 1 + k + i.val) % (1 + 2 * k + r) = 0) := by omega
      have h1 : ¬ ((a.val * (1 + 2 * k + r) + 1 + k + i.val) % (1 + 2 * k + r) < 1 + k) := by omega
      have h2 : (a.val * (1 + 2 * k + r) + 1 + k + i.val) % (1 + 2 * k + r) < 1 + 2 * k := by omega
      simp only [h0, ↓reduceIte, h1, h2, ↓reduceDIte, hd1, cast_cast]
      exact cast_dep_fin_eq _ (by dsimp only; omega) _
    have hlam_eq : satLamProj a k r (packIdx b₀ b₁ μ₀ ν₀ μ₁ ν₁ lam₀ lam₁) =
        (if a.val = 0 then lam₀ else lam₁) := by
      ext i; have hi : i.val < r := by simpa using i.isLt
      have hoff : 1 + 2 * k + i.val < m_single := by simp [m_single]; omega
      have hd1 : (a.val * m_single + 1 + 2 * k + i.val) / m_single = a.val := by
        simpa [Nat.add_assoc] using hdiv (1 + 2 * k + i.val) hoff
      have hm1 : (a.val * m_single + 1 + 2 * k + i.val) % m_single = 1 + 2 * k + i.val := by
        simpa [Nat.add_assoc] using hmod (1 + 2 * k + i.val) hoff
      dsimp only [satLamProj, packIdx, m_single] at hd1 hm1 ⊢
      have h0 : ¬ ((a.val * (1 + 2 * k + r) + 1 + 2 * k + i.val) % (1 + 2 * k + r) = 0) := by omega
      have h1 : ¬ ((a.val * (1 + 2 * k + r) + 1 + 2 * k + i.val) % (1 + 2 * k + r) < 1 + k) := by
        omega
      have h2 : ¬ ((a.val * (1 + 2 * k + r) + 1 + 2 * k + i.val) % (1 + 2 * k + r) <
        1 + 2 * k) := by omega
      simp only [h0, ↓reduceIte, h1, h2, ↓reduceDIte, hd1, cast_cast]
      exact cast_dep_fin_eq _ (by dsimp only; omega) _
    rw [hb_eq, hμ_eq, hν_eq, hlam_eq]
  -- Apply psgs_saturated_all_pairs!
  let S_finset : Finset (Equiv.Perm (Tuple A wt)) :=
    Finset.univ.filter fun σ ↦ σ ∈ definedPermSet S_fin
  have hS_coe : (S_finset : Set (Equiv.Perm (Tuple A wt))) = definedPermSet S_fin := by
    ext σ; simp [S_finset]
  have hpart := representsPSGSPrototypeCount_isPartialSGS hPf
  have hS_sub : (S_finset : Set (Equiv.Perm (Tuple A wt))) ⊆
      (K_chain ⟨(Fintype.card A) ^ k, Nat.lt_succ_self _⟩ : Set (Equiv.Perm (Tuple A wt))) := by
    rw [hS_coe]
    rintro σ ⟨lam, hlam⟩
    by_cases hlt : numbTupleVal lam < m_fin
    · obtain ⟨ρ, hρK, hρ⟩ := hPf.list_occupied lam hlt
      exact (isPermGraph_unique hlam hρ) ▸ hρK
    · exact False.elim (hPf.list_empty lam (Nat.le_of_not_lt hlt)
        (appendTuple s₀ (σ s₀)) ((hlam s₀ (σ s₀)).mpr rfl))
  have hgen : Subgroup.closure
      ((⋃ i : Fin ((Fintype.card A) ^ k), (psgsRowFinset R_fin i : Set _)) ∪
        (S_finset : Set _)) = K_chain 0 := by
    simp only [coe_psgsRowFinset, hS_coe]
    exact hPf.generates
  have d0_μ := natToNumbTuple A k 0
  have d0_lam := natToNumbTuple A r 0
  have hsatT : ∀ a b : Fin ((Fintype.card A) ^ k),
      ∀ x ∈ psgsRowFinset R_fin a, ∀ y ∈ psgsRowFinset R_fin b,
        x * y ∈ psgsProdSet (psgsRowFinset R_fin) (Subgroup.closure (S_finset : Set _)) 0 := by
    intro a b x hx y hy
    rw [hS_coe, ← groupSpan_def]
    rw [mem_psgsRowFinset_iff] at hx hy
    rcases hx with ⟨ν₀, hν₀⟩; rcases hy with ⟨ν₁, hν₁⟩
    let p := packIdx 0 0 (natToNumbTuple A k a.val) ν₀ (natToNumbTuple A k b.val) ν₁ d0_lam d0_lam
    have he0 : IsPermGraph
        (fun st ↦ evalFormula A (PredAssign.cons R_fin (PredAssign.cons S_fin I_in))
          (satEntryFormula (sig := sig) 0 k r wt _) (appendTuple st p)) x := fun s t ↦ by
      dsimp only; rw [hpack_entry]; simp [hν₀ s t]
    have he1 : IsPermGraph
        (fun st ↦ evalFormula A (PredAssign.cons R_fin (PredAssign.cons S_fin I_in))
          (satEntryFormula (sig := sig) 1 k r wt _) (appendTuple st p)) y := fun s t ↦ by
      dsimp only; rw [hpack_entry]; simp [hν₁ s t]
    exact hAll p (x * y) (isPermGraph_permCompFormula A _ he1 he0)
  have hsatS : ∀ x ∈ S_finset, ∀ b : Fin ((Fintype.card A) ^ k),
      ∀ y ∈ psgsRowFinset R_fin b,
        x * y ∈ psgsProdSet (psgsRowFinset R_fin) (Subgroup.closure (S_finset : Set _)) 0 := by
    intro x hx b y hy
    rw [hS_coe, ← groupSpan_def]
    have hx' : x ∈ definedPermSet S_fin := by simpa [S_finset] using hx
    rw [mem_psgsRowFinset_iff] at hy
    rcases hx' with ⟨lam₀, hlam₀⟩; rcases hy with ⟨ν₁, hν₁⟩
    let p := packIdx 1 0 d0_μ d0_μ (natToNumbTuple A k b.val) ν₁ lam₀ d0_lam
    have he0 : IsPermGraph
        (fun st ↦ evalFormula A (PredAssign.cons R_fin (PredAssign.cons S_fin I_in))
          (satEntryFormula (sig := sig) 0 k r wt _) (appendTuple st p)) x := fun s t ↦ by
      dsimp only; rw [hpack_entry]; simp [psgsListSlice_apply, hlam₀ s t]
    have he1 : IsPermGraph
        (fun st ↦ evalFormula A (PredAssign.cons R_fin (PredAssign.cons S_fin I_in))
          (satEntryFormula (sig := sig) 1 k r wt _) (appendTuple st p)) y := fun s t ↦ by
      dsimp only; rw [hpack_entry]; simp [hν₁ s t]
    exact hAll p (x * y) (isPermGraph_permCompFormula A _ he1 he0)
  obtain ⟨hspan_eq, htrans⟩ := psgs_saturated_all_pairs hpart hS_sub hgen hsatT hsatS
  rw [hS_coe, ← groupSpan_def] at hspan_eq
  exact
    { proto := ⟨m_fin, hPf⟩
      row_transversal := fun i ↦ by rw [← coe_psgsRowFinset R_fin i]; exact htrans i
      residual_span := hspan_eq }

end Saturation

/-! ### Main Theorems: `thm:ordered_schreier_sims` and `corol:use_of_ord_op` (§4.4) -/

section MainTheorems
variable {sig : TypedRelSig.{v}}

private lemma accessibility_zero_eq {ℒ : TypedLogic.{v, u, v}}
    {K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop} {wt : List VarSort}
    {G H : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Subgroup (Equiv.Perm (Tuple A wt))}
    (hwit : WitnessesAccessibility ℒ K 0 wt G H)
    (A : Type u) [Fintype A] [TypedStructure sig A] (hA : K A) :
    H A = G A := by
  obtain ⟨C, hC0, hCend, hanti, hidx⟩ := witnessedAccessibility_chain hwit A hA
  have hle : C ⟨1, by simp⟩ ≤ C 0 := hanti (Fin.zero_le _)
  have h0_eq : (⟨0, by simp⟩ : Fin ((Fintype.card A) ^ 0)).castSucc = 0 := Fin.ext rfl
  have h1_eq : (⟨0, by simp⟩ : Fin ((Fintype.card A) ^ 0)).succ = ⟨1, by simp⟩ := Fin.ext rfl
  have h1 : (C ⟨1, by simp⟩).relIndex (C 0) ≤ 1 := by
    have h := hidx ⟨0, by simp⟩
    rw [h0_eq, h1_eq] at h
    exact h.trans_eq (pow_zero _)
  have hmul := Subgroup.relIndex_mul_card (C ⟨1, by simp⟩) (C 0)
  rw [inf_eq_left.mpr hle] at hmul
  have hcard : Nat.card (C 0) ≤ Nat.card (C ⟨1, by simp⟩) := by
    calc Nat.card (C 0) = (C ⟨1, by simp⟩).relIndex (C 0) * Nat.card (C ⟨1, by simp⟩) := hmul.symm
      _ ≤ 1 * Nat.card (C ⟨1, by simp⟩) := Nat.mul_le_mul_right _ h1
      _ = Nat.card (C ⟨1, by simp⟩) := one_mul _
  have heq : C ⟨1, by simp⟩ = C 0 := Subgroup.eq_of_le_of_card_ge hle hcard
  have hC1 : C ⟨(Fintype.card A) ^ 0, Nat.lt_succ_self _⟩ = C ⟨1, by simp⟩ := rfl
  rw [← hCend, hC1, heq, hC0]

lemma subgroup_perm_eq_of_isEmpty {A : Type u} [Fintype A] (hA : IsEmpty A)
    {wt : List VarSort} (H₁ H₂ : Subgroup (Equiv.Perm (Tuple A wt))) : H₁ = H₂ := by
  have hsubT : Subsingleton (Tuple A wt) :=
    ⟨fun x y ↦ funext fun i ↦ @Subsingleton.elim _ (sortVal_subsingleton_of_isEmpty hA _) _ _⟩
  have hsubP : Subsingleton (Equiv.Perm (Tuple A wt)) :=
    ⟨fun σ₁ σ₂ ↦ Equiv.ext fun x ↦ @Subsingleton.elim _ hsubT (σ₁ x) (σ₂ x)⟩
  ext σ
  rw [@Subsingleton.elim _ hsubP σ 1]
  simp [one_mem]

/-- **Theorem (`thm:ordered_schreier_sims`, `SubgroupComputation.tex:21-26, 229-237`)**:
if `FP + ord` defines an ordered generating set for `G` and witnesses the `k`-accessibility of `H`
from `G` on class `K`, then `FP + ord` defines an ordered generating set for `H` on `K`. -/
theorem thm_ordered_schreier_sims
    (K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop)
    (k : ℕ) (wt : List VarSort)
    (G H : ∀ (A : Type u) [Fintype A] [TypedStructure sig A],
      Subgroup (Equiv.Perm (Tuple A wt)))
    (hG : DefinesOrderedGenSet fpOrdLogic K wt G)
    (hAcc : WitnessesAccessibility fpOrdLogic K k wt G H) :
    DefinesOrderedGenSet fpOrdLogic K wt H := by
  rcases hG with ⟨pLen, φ_G, hφ_G⟩
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨pLen, φ_G, fun A _ _ hKA ↦ (hφ_G A hKA).trans (accessibility_zero_eq hAcc A hKA).symm⟩
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases hAcc with ⟨φ_mem, hφ_mem⟩
    let r := 2 * wt.length
    let wR := psgsTableWord k wt
    let wS := psgsListWord r wt
    let P_table := weakenRightFormula wR wS (protoTableFormula φ_G φ_mem)
    let P_list := weakenRightFormula wS wS (protoListFormula φ_G φ_mem)
    let φ_H : FPOrdFormula sig [] wS :=
      substPred0 P_list (substPred0 (shiftPredFormula [wS] P_table) (satListFormula φ_mem))
    refine ⟨r, φ_H, fun A _ _ hKA ↦ ?_⟩
    by_cases hA : Nonempty A
    · obtain ⟨C, hC0, hCstep, hCend, hCidx⟩ := hφ_mem A hKA
      have hstep_le : ∀ i : Fin ((Fintype.card A) ^ k), C i.succ ≤ C i.castSucc := fun i σ hσ ↦ by
        have hm : σ ∈ (C i.succ : Set _) := hσ; rw [hCstep i] at hm; exact hm.1
      have hanti : Antitone C := antitone_iff_forall_lt.mpr fun i j hij ↦ by
        obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
        have hrec : ∀ d (hi : i.val + d ≤ (Fintype.card A) ^ k),
            C ⟨i.val + d, Nat.lt_succ_of_le hi⟩ ≤ C i := fun d ↦ by
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih => intro hi; exact (hstep_le ⟨i.val + d, by omega⟩).trans (ih (by omega))
        rw [show j = ⟨i.val + d, by omega⟩ from Fin.ext hd]; exact hrec d (by omega)
      have hWit : ∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
          ρ ∈ C i.castSucc →
            (ρ ∈ C i.succ ↔
              @evalFormula (sigExtendRel sig (wt ++ wt)) A _
                (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
                (natToNumbTuple A k i.val)) := fun i ρ hρ ↦ by
        change ρ ∈ (C i.succ : Set _) ↔ _
        rw [hCstep i]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hρ, h⟩⟩
      have hProto := @corol_proto_psgs sig k pLen hk1 wt φ_G φ_mem A _ _ hA C
        ((hφ_G A hKA).trans hC0.symm) hanti hCidx hWit
      have hKG : ∀ j : Fin ((Fintype.card A) ^ k + 1), C j = C 0 ⊓ C j :=
        fun j ↦ (inf_eq_right.mpr (hanti (Fin.zero_le j))).symm
      have hSat := @lem_sat_sgs sig k hk1 wt φ_mem A _ _ hA C C hanti hCidx hWit hKG
        _ _ hProto
      have hφ_H_eq : evalFormula A PredAssign.nil φ_H =
          evalFormula A
            (PredAssign.cons (evalFormula A PredAssign.nil (protoTableFormula φ_G φ_mem))
              (PredAssign.cons (evalFormula A PredAssign.nil (protoListFormula φ_G φ_mem))
                PredAssign.nil)) (satListFormula φ_mem) := by
        funext v; apply propext
        rw [evalFormula_substPred0, evalFormula_substPred0]
        have h1 : (fun x ↦ evalFormula A PredAssign.nil P_list (appendTuple x v)) =
            evalFormula A PredAssign.nil (protoListFormula φ_G φ_mem) :=
          funext fun x ↦ propext (evalFormula_weakenRightFormula A PredAssign.nil _ _ _ x v)
        have h2 : (fun x ↦ evalFormula A (PredAssign.cons
              (evalFormula A PredAssign.nil (protoListFormula φ_G φ_mem)) PredAssign.nil)
              (shiftPredFormula [wS] P_table) (appendTuple x v)) =
            evalFormula A PredAssign.nil (protoTableFormula φ_G φ_mem) :=
          funext fun x ↦ propext (by
            rw [← appendPredAssign_cons_nil _ PredAssign.nil, evalFormula_shiftPredFormula,
              evalFormula_weakenRightFormula])
        rw [h1, h2]
      change groupSpan (evalFormula A PredAssign.nil φ_H) = H A
      rw [hφ_H_eq, hSat.residual_span, hCend]
    · exact subgroup_perm_eq_of_isEmpty (not_nonempty_iff.mp hA) _ _

private lemma fin2_succ_mul_le (a : Fin 2) (k : ℕ) : (a.val + 1) * k ≤ 2 * k :=
  Nat.mul_le_mul_right k a.isLt

private def commonRowEntryFormula (colIdx : Fin 2) (k r : ℕ) (wt : List VarSort)
    (Δ : List (List VarSort)) :
    FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate (3 * k) .numb) :=
  let wk := List.replicate k VarSort.numb
  let wm := List.replicate (3 * k) VarSort.numb
  let Γ_c := (wt ++ wt) ++ wm
  let hnumb : ∀ (off : ℕ) (_ : (wt ++ wt).length ≤ off) (_ : off < Γ_c.length),
      Γ_c[off] = .numb := fun off hlo _ ↦ by
    rw [List.getElem_append_right hlo]; simp [wm]
  let p_st : Fin (wt ++ wt).length → Fin Γ_c.length := fun i ↦
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt
      (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by simp only [List.length_append]; omega)⟩
  let hp_st (i : Fin (wt ++ wt).length) : Γ_c[p_st i] = (wt ++ wt)[i] :=
    List.getElem_append_left i.isLt
  let p_μ : Fin wk.length → Fin Γ_c.length :=
    repIdx (wt ++ wt).length (by simp [Γ_c, wm]; omega)
  let hp_μ : ∀ i, Γ_c[p_μ i] = wk[i] := repSort fun i ↦
    hnumb _ (by omega) (by have := i.isLt; simp [Γ_c, wm]; omega)
  let col_off := (wt ++ wt).length + (colIdx.val + 1) * k
  let p_ν : Fin wk.length → Fin Γ_c.length :=
    repIdx col_off (by have := fin2_succ_mul_le colIdx k; simp [Γ_c, wm, col_off] at *; omega)
  let hp_ν : ∀ i, Γ_c[p_ν i] = wk[i] := repSort fun i ↦
    hnumb _ (by simp [col_off]; omega)
      (by have := fin2_succ_mul_le colIdx k; have := i.isLt; simp [Γ_c, wm, col_off] at *; omega)
  .predVar ⟨0, by simp⟩ fun i ↦
    varAt (pairIdx p_μ (pairIdx p_ν p_st) i) (pairIdx_sort hp_μ (pairIdx_sort hp_ν hp_st) i)

private lemma commonRowEntryFormula_isFO (colIdx : Fin 2) (k r : ℕ) (wt : List VarSort)
    (Δ : List (List VarSort)) :
    IsFO (commonRowEntryFormula (sig := sig) colIdx k r wt Δ) :=
  predVar_isFO _ fun _ ↦ varAt_isFrag _ _

private def commonRowMuProj {A : Type u} [Fintype A] (k : ℕ)
    (p : Tuple A (List.replicate (3 * k) .numb)) :
    Tuple A (List.replicate k .numb) := fun i ↦
  cast (congrArg (SortVal A) (by simp))
    (p ⟨i.val, by have := i.isLt; simp at *; omega⟩)

private def commonRowNuProj {A : Type u} [Fintype A] (colIdx : Fin 2) (k : ℕ)
    (p : Tuple A (List.replicate (3 * k) .numb)) :
    Tuple A (List.replicate k .numb) := fun i ↦
  cast (congrArg (SortVal A) (by simp))
    (p ⟨(colIdx.val + 1) * k + i.val,
      by have := fin2_succ_mul_le colIdx k; have := i.isLt; simp at *; omega⟩)

private lemma eval_commonRowEntryFormula {A : Type u} [Fintype A] [TypedStructure sig A]
    (colIdx : Fin 2) (k r : ℕ) (wt : List VarSort) {Δ : List (List VarSort)}
    (R' : Tuple A (psgsTableWord k wt) → Prop)
    (S' : Tuple A (psgsListWord r wt) → Prop)
    (I : PredAssign A Δ)
    (st : Tuple A (wt ++ wt))
    (p : Tuple A (List.replicate (3 * k) .numb)) :
    evalFormula A (PredAssign.cons R' (PredAssign.cons S' I))
      (commonRowEntryFormula (sig := sig) colIdx k r wt Δ) (appendTuple st p) ↔
      psgsTableSlice R' (commonRowMuProj k p) (commonRowNuProj colIdx k p) st := by
  let μ_p := commonRowMuProj k p
  let ν_p := commonRowNuProj colIdx k p
  let I₂ := PredAssign.cons R' (PredAssign.cons S' I)
  let u := appendTuple st p
  rw [commonRowEntryFormula, evalFormula_predVar, psgsTableSlice_apply]
  have hst : ∀ i : Fin (wt ++ wt).length,
      HEq (u ⟨i.val, Nat.lt_of_lt_of_le i.isLt
        (show (wt ++ wt).length ≤ ((wt ++ wt) ++ _).length by
          simp only [List.length_append]; omega)⟩)
        (st i) :=
    fun i ↦ appendTuple_get_left_heq st p rfl
  have hμ : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + i.val, by have := i.isLt; simp at *; omega⟩) (μ_p i) :=
    fun i ↦ (appendTuple_get_right_heq st p rfl).trans (cast_heq _ _).symm
  have hν : ∀ i : Fin (List.replicate k VarSort.numb).length,
      HEq (u ⟨(wt ++ wt).length + (colIdx.val + 1) * k + i.val, by
        have := fin2_succ_mul_le colIdx k; have := i.isLt; simp at *; omega⟩) (ν_p i) :=
    fun i ↦ (appendTuple_get_right_heq st p
      (j := ⟨(colIdx.val + 1) * k + i.val, by
        have := fin2_succ_mul_le colIdx k; have := i.isLt; simp at *; omega⟩)
      (by dsimp; omega)).trans (cast_heq _ _).symm
  exact iff_of_eq (congrArg R' (funext fun i ↦ evalTerm_varAt_heq (sig := sig) A I₂ _ _ u
    (pairIdx_heq _ _ u μ_p (appendTuple ν_p st) hμ (pairIdx_heq _ _ u ν_p st hν hst) i)))

private def commonRowEnumFormula (k r : ℕ) (wt : List VarSort) (Δ : List (List VarSort)) :
    FPOrdFormula sig ([psgsTableWord k wt, psgsListWord r wt] ++ Δ)
      ((wt ++ wt) ++ List.replicate (3 * k) .numb) :=
  permCompFormula (commonRowEntryFormula (sig := sig) 1 k r wt Δ)
    (commonRowEntryFormula (sig := sig) 0 k r wt Δ)

private lemma commonRowEnumFormula_isFO (k r : ℕ) (wt : List VarSort) (Δ : List (List VarSort)) :
    IsFO (commonRowEnumFormula (sig := sig) k r wt Δ) :=
  permCompFormula_isFO (commonRowEntryFormula_isFO 1 k r wt Δ)
    (commonRowEntryFormula_isFO 0 k r wt Δ)

/-- **Theorem (`corol:use_of_ord_op`, `SubgroupComputation.tex:244-250`, `appendix.tex:248-270`)**:
when `G(A)` is abelian for every `A ∈ K`, `FPC` (without the `ord` operator) suffices to define an
ordered generating set for any `FPC`-witnessed `k`-accessible subgroup `H` of `G` when `FPC`
defines an ordered generating set for `G`. -/
theorem corol_use_of_ord_op
    (K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop)
    (k : ℕ) (wt : List VarSort)
    (G H : ∀ (A : Type u) [Fintype A] [TypedStructure sig A],
      Subgroup (Equiv.Perm (Tuple A wt)))
    (hG : DefinesOrderedGenSet fpcLogic K wt G)
    (hAcc : WitnessesAccessibility fpcLogic K k wt G H)
    (hAb : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], K A →
      ∀ x ∈ G A, ∀ y ∈ G A, Commute x y) :
    DefinesOrderedGenSet fpcLogic K wt H := by
  rcases hG with ⟨pLen, ⟨φ_G, hφ_G_fpc⟩, hφ_G⟩
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨pLen, ⟨φ_G, hφ_G_fpc⟩,
      fun A _ _ hKA ↦ (hφ_G A hKA).trans (accessibility_zero_eq hAcc A hKA).symm⟩
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rcases hAcc with ⟨⟨φ_mem, hφ_mem_fpc⟩, hφ_mem⟩
    let r := max pLen (3 * k) + 2
    let wR := psgsTableWord k wt
    let wS := psgsListWord r wt
    let protoT : FPOrdFormula sig [] wR := protoTableGenFormula false r φ_G φ_mem
    let protoL : FPOrdFormula sig [] wS := protoListGenFormula false r φ_G φ_mem
    let satL : FPOrdFormula sig [wR, wS] wS :=
      iterInsertListFormula false φ_mem
        (.predVar ⟨0, by simp⟩ fun i ↦ .var i)
        (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
        (commonRowEnumFormula k r wt [wR, wS])
    let P_table := weakenRightFormula wR wS protoT
    let P_list := weakenRightFormula wS wS protoL
    let φ_H : FPOrdFormula sig [] wS :=
      substPred0 P_list (substPred0 (shiftPredFormula [wS] P_table) satL)
    have hprotoT_fpc : IsFPC protoT :=
      iterInsertTable_false_isFPC hφ_mem_fpc (trivialTableFormula_isFPC k wt)
        (trivialListFormula_isFO r wt).toIsFPC (protoCandFormula_isFPC hφ_G_fpc)
    have hprotoL_fpc : IsFPC protoL :=
      iterInsertList_false_isFPC hφ_mem_fpc (trivialTableFormula_isFPC k wt)
        (trivialListFormula_isFO r wt).toIsFPC (protoCandFormula_isFPC hφ_G_fpc)
    have hsatL_fpc : IsFPC satL :=
      iterInsertList_false_isFPC hφ_mem_fpc
        (predVar_isFO _ fun _ ↦ var_isFrag _).toIsFPC
        (predVar_isFO _ fun _ ↦ var_isFrag _).toIsFPC
        (commonRowEnumFormula_isFO k r wt [wR, wS]).toIsFPC
    have hφ_H_fpc : IsFPC φ_H :=
      substPred0_isFPC (weakenRightFormula_isFPC _ _ hprotoL_fpc)
        (substPred0_isFPC (shiftPredFormula_isFPC _ (weakenRightFormula_isFPC _ _ hprotoT_fpc))
          hsatL_fpc)
    refine ⟨r, ⟨φ_H, hφ_H_fpc⟩, fun A _ _ hKA ↦ ?_⟩
    by_cases hA : Nonempty A
    · classical
      obtain ⟨s₀⟩ := @tuple_nonempty_of_nonempty A _ hA wt
      obtain ⟨C, hC0, hCstep, hCend, hCidx⟩ := hφ_mem A hKA
      have hstep_le : ∀ i : Fin ((Fintype.card A) ^ k), C i.succ ≤ C i.castSucc := fun i σ hσ ↦ by
        have hm : σ ∈ (C i.succ : Set _) := hσ; rw [hCstep i] at hm; exact hm.1
      have hanti : Antitone C := antitone_iff_forall_lt.mpr fun i j hij ↦ by
        obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
        have hrec : ∀ d (hi : i.val + d ≤ (Fintype.card A) ^ k),
            C ⟨i.val + d, Nat.lt_succ_of_le hi⟩ ≤ C i := fun d ↦ by
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih => intro hi; exact (hstep_le ⟨i.val + d, by omega⟩).trans (ih (by omega))
        rw [show j = ⟨i.val + d, by omega⟩ from Fin.ext hd]; exact hrec d (by omega)
      have hWit : ∀ (i : Fin ((Fintype.card A) ^ k)) (ρ : Equiv.Perm (Tuple A wt)),
          ρ ∈ C i.castSucc →
            (ρ ∈ C i.succ ↔
              @evalFormula (sigExtendRel sig (wt ++ wt)) A _
                (structExtendRel (permGraphTuple ρ)) [] _ PredAssign.nil φ_mem
                (natToNumbTuple A k i.val)) := fun i ρ hρ ↦ by
        change ρ ∈ (C i.succ : Set _) ↔ _
        rw [hCstep i]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hρ, h⟩⟩
      -- Capacity bound: 1 + (n + 1)^pLen + (n + 1)^(3k) ≤ (n + 1)^r!
      have hcap_total : 1 + (Fintype.card A + 1) ^ pLen + (Fintype.card A + 1) ^ (3 * k) ≤
          (Fintype.card A + 1) ^ r := by
        let M := (Fintype.card A + 1) ^ max pLen (3 * k)
        have hM1 : 1 ≤ M := pow_pos (Nat.succ_pos _) _
        have hp1 : (Fintype.card A + 1) ^ pLen ≤ M :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have hp2 : (Fintype.card A + 1) ^ (3 * k) ≤ M :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have h4 : 4 ≤ (Fintype.card A + 1) ^ 2 := by
          have ha : 1 ≤ Fintype.card A := @Fintype.card_pos A _ hA
          calc 4 = 2 * 2 := by decide
            _ ≤ (Fintype.card A + 1) * (Fintype.card A + 1) := Nat.mul_le_mul (by omega) (by omega)
            _ = (Fintype.card A + 1) ^ 2 := (sq _).symm
        calc 1 + (Fintype.card A + 1) ^ pLen + (Fintype.card A + 1) ^ (3 * k)
            ≤ 4 * M := by omega
          _ ≤ (Fintype.card A + 1) ^ 2 * M := Nat.mul_le_mul_right M h4
          _ = (Fintype.card A + 1) ^ r := by dsimp [M, r]; rw [pow_add, mul_comm]
      -- Step 1: Prototype construction without ord:
      obtain ⟨hP0, _⟩ :=
        @representsPSGSPrototypeCount_trivial sig A _ _ hA [] PredAssign.nil k r wt C
      obtain ⟨K_p, m_p, _, hKp_le, hmp_ub, hPp, _, hAll_p⟩ :=
        @iterInsert_spec sig A _ _ hA false k r pLen 1 hk1 wt [] PredAssign.nil φ_mem
          (trivialTableFormula k wt) (trivialListFormula r wt) (protoCandFormula φ_G)
          C ⊥ (C 0) hanti hCidx hWit bot_le le_rfl hP0
          (Or.inr ⟨rfl, by rw [card_tuple_replicate_numb]; omega⟩)
          (fun {_} {_} {R'} {S'} _ _ p σ hσ ↦ by
            have hσ_G : IsPermGraph (fun st ↦ evalFormula A PredAssign.nil φ_G (appendTuple p st))
                σ := fun s t ↦
              (eval_protoCandFormula φ_G R' S' PredAssign.nil (appendTuple s t) p).symm.trans
                (hσ s t)
            have hG0_eq : groupSpan (evalFormula A PredAssign.nil φ_G) = C 0 :=
              (hφ_G A hKA).trans hC0.symm
            exact ⟨hG0_eq ▸ Subgroup.subset_closure ⟨p, hσ_G⟩, fun _ _ s t ↦
              (eval_protoCandFormula φ_G _ _ PredAssign.nil (appendTuple s t) p).trans (hσ_G s t)⟩)
      have hC0_le_Kp : C 0 ≤ K_p := by
        have hG0_eq : groupSpan (evalFormula A PredAssign.nil φ_G) = C 0 :=
          (hφ_G A hKA).trans hC0.symm
        rw [← hG0_eq, groupSpan_def, Subgroup.closure_le]
        rintro σ ⟨p, hp⟩
        have hp_c : IsPermGraph (fun st ↦ evalFormula A
            (PredAssign.cons (evalFormula A PredAssign.nil protoT)
              (PredAssign.cons (evalFormula A PredAssign.nil protoL) PredAssign.nil))
            (protoCandFormula φ_G) (appendTuple st p)) σ := fun s t ↦
          (eval_protoCandFormula φ_G _ _ PredAssign.nil (appendTuple s t) p).trans (hp s t)
        have hprod := hAll_p p σ hp_c
        have hpart := representsPSGSPrototypeCount_isPartialSGS hPp
        have hSle : groupSpan (evalFormula A PredAssign.nil protoL) ≤
            K_p ⊓ C ⟨(Fintype.card A) ^ k, Nat.lt_succ_self _⟩ := by
          rw [groupSpan_def, Subgroup.closure_le]
          rintro ρ ⟨lam, hlam⟩
          by_cases hlt : numbTupleVal lam < m_p
          · obtain ⟨ρ', hρ'K, hρ'⟩ := hPp.list_occupied lam hlt
            exact (isPermGraph_unique hlam hρ') ▸ hρ'K
          · exact False.elim (hPp.list_empty lam (Nat.le_of_not_lt hlt)
              (appendTuple s₀ (ρ s₀)) ((hlam s₀ (ρ s₀)).mpr rfl))
        exact (psgsProdSet_subset_H hpart.1 hpart.2.1 hSle (Nat.zero_le _) hprod).1
      have hKp_eq : K_p = C 0 := le_antisymm hKp_le hC0_le_Kp
      rw [hKp_eq] at hPp
      -- Step 2: Common-row saturation without ord:
      let R_p := evalFormula A PredAssign.nil protoT
      let S_p := evalFormula A PredAssign.nil protoL
      let I_p : PredAssign A [wR, wS] := PredAssign.cons R_p (PredAssign.cons S_p PredAssign.nil)
      let satT : FPOrdFormula sig [wR, wS] wR :=
        iterInsertTableFormula false φ_mem
          (.predVar ⟨0, by simp⟩ fun i ↦ .var i)
          (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
          (commonRowEnumFormula k r wt [wR, wS])
      have hRp_in :
          evalFormula A I_p (.predVar (sig := sig) ⟨0, by simp⟩ fun i ↦ .var i) = R_p := by
        funext x; rfl
      have hSp_in :
          evalFormula A I_p (.predVar (sig := sig) ⟨1, by simp⟩ fun i ↦ .var i) = S_p := by
        funext x; rfl
      rw [card_tuple_replicate_numb] at hmp_ub
      obtain ⟨K_s, m_s, hCs_lo, hCs_hi, _, hPs, _, hAll_s⟩ :=
        @iterInsert_spec sig A _ _ hA false k r (3 * k) m_p hk1 wt [wR, wS] I_p φ_mem
          (.predVar ⟨0, by simp⟩ fun i ↦ .var i)
          (.predVar ⟨1, by simp⟩ fun i ↦ .var i)
          (commonRowEnumFormula k r wt [wR, wS])
          C (C 0) (C 0) hanti hCidx hWit le_rfl le_rfl (by rw [hRp_in, hSp_in]; exact hPp)
          (Or.inr ⟨rfl, by rw [card_tuple_replicate_numb]; omega⟩)
          (fun {m_c} {K₀} {R'} {S'} hK₀ hP' p σ hσ ↦ by
            obtain ⟨hdichR, _⟩ := representsPSGSPrototypeCount_slice_dichotomy hP'
            let μ_p := commonRowMuProj k p
            let ν₀ := commonRowNuProj 0 k p
            let ν₁ := commonRowNuProj 1 k p
            rcases hdichR μ_p ν₀ with hemp0 | ⟨τ₀, hτ₀⟩
            · exfalso
              have h := (hσ s₀ (σ s₀)).mpr rfl
              rw [commonRowEnumFormula, evalFormula_permCompFormula] at h
              rcases h with ⟨z, _, hz0⟩
              rw [eval_commonRowEntryFormula] at hz0; exact hemp0 _ hz0
            · rcases hdichR μ_p ν₁ with hemp1 | ⟨τ₁, hτ₁⟩
              · exfalso
                have h := (hσ s₀ (σ s₀)).mpr rfl
                rw [commonRowEnumFormula, evalFormula_permCompFormula] at h
                rcases h with ⟨z, hz1, _⟩
                rw [eval_commonRowEntryFormula] at hz1; exact hemp1 _ hz1
              · have he0 : IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R'
                    (PredAssign.cons S' I_p)) (commonRowEntryFormula (sig := sig) 0 k r wt _)
                    (appendTuple st p)) τ₀ := fun s t ↦ by
                  dsimp only; rw [eval_commonRowEntryFormula]; exact hτ₀ s t
                have he1 : IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R'
                    (PredAssign.cons S' I_p)) (commonRowEntryFormula (sig := sig) 1 k r wt _)
                    (appendTuple st p)) τ₁ := fun s t ↦ by
                  dsimp only; rw [eval_commonRowEntryFormula]; exact hτ₁ s t
                have heq := isPermGraph_unique hσ (isPermGraph_permCompFormula A _ he1 he0)
                subst heq
                have h_in_C0 : ∀ ν τ, IsPermGraph (psgsTableSlice R' μ_p ν) τ → τ ∈ C 0 := by
                  intro ν τ hτ
                  by_cases hμ : numbTupleVal μ_p < (Fintype.card A) ^ k
                  · obtain ⟨c, _, _, hocc, hemp_r, _, _⟩ := hP'.row_seg ⟨numbTupleVal μ_p, hμ⟩
                    have hμeq := natToNumbTuple_numbTupleVal μ_p
                    by_cases hν : numbTupleVal ν < c
                    · obtain ⟨ρ, hρK, hρ⟩ := hocc ν hν
                      rw [hμeq] at hρ
                      exact hK₀ (hP'.antitone (Fin.zero_le _) ((isPermGraph_unique hτ hρ) ▸ hρK)).1
                    · exact False.elim (hemp_r ν (Nat.le_of_not_lt hν) (appendTuple s₀ (τ s₀))
                        (by rw [hμeq]; exact (hτ s₀ (τ s₀)).mpr rfl))
                  · exact False.elim (hP'.table_out_empty μ_p ν (Or.inl (Nat.le_of_not_lt hμ))
                      (appendTuple s₀ (τ s₀)) ((hτ s₀ (τ s₀)).mpr rfl))
                refine ⟨(C 0).mul_mem (h_in_C0 ν₀ τ₀ hτ₀) (h_in_C0 ν₁ τ₁ hτ₁),
                  fun {R''} {S''} hRp _ ↦ ?_⟩
                have he0' : IsPermGraph (fun st ↦
                    evalFormula A (PredAssign.cons R'' (PredAssign.cons S'' I_p))
                      (commonRowEntryFormula (sig := sig) 0 k r wt [wR, wS])
                      (appendTuple st p)) τ₀ := fun s t ↦ by
                  dsimp only
                  rw [eval_commonRowEntryFormula,
                    hRp μ_p ν₀ ⟨appendTuple s₀ (τ₀ s₀), (hτ₀ s₀ (τ₀ s₀)).mpr rfl⟩]
                  exact hτ₀ s t
                have he1' : IsPermGraph (fun st ↦
                    evalFormula A (PredAssign.cons R'' (PredAssign.cons S'' I_p))
                      (commonRowEntryFormula (sig := sig) 1 k r wt [wR, wS])
                      (appendTuple st p)) τ₁ := fun s t ↦ by
                  dsimp only
                  rw [eval_commonRowEntryFormula,
                    hRp μ_p ν₁ ⟨appendTuple s₀ (τ₁ s₀), (hτ₁ s₀ (τ₁ s₀)).mpr rfl⟩]
                  exact hτ₁ s t
                exact isPermGraph_permCompFormula A _ he1' he0')
      have hKs_eq : K_s = C 0 := le_antisymm hCs_hi hCs_lo
      have hC_eq : (fun j ↦ K_s ⊓ C j) = C := funext fun j ↦ by
        rw [hKs_eq]; exact inf_eq_right.mpr (hanti (Fin.zero_le j))
      rw [hC_eq] at hPs
      -- Apply psgs_saturated_abelian_common_row!
      let R_fin := evalFormula A I_p satT
      let S_fin := evalFormula A I_p satL
      let S_finset : Finset (Equiv.Perm (Tuple A wt)) :=
        Finset.univ.filter fun σ ↦ σ ∈ definedPermSet S_fin
      have hS_coe : (S_finset : Set _) = definedPermSet S_fin := by ext σ; simp [S_finset]
      have hpart := representsPSGSPrototypeCount_isPartialSGS hPs
      have hS_sub : (S_finset : Set (Equiv.Perm (Tuple A wt))) ⊆
          (C ⟨(Fintype.card A) ^ k, Nat.lt_succ_self _⟩ : Set (Equiv.Perm (Tuple A wt))) := by
        rw [hS_coe]
        rintro σ ⟨lam, hlam⟩
        by_cases hlt : numbTupleVal lam < m_s
        · obtain ⟨ρ, hρK, hρ⟩ := hPs.list_occupied lam hlt
          exact (isPermGraph_unique hlam hρ) ▸ hρK
        · exact False.elim (hPs.list_empty lam (Nat.le_of_not_lt hlt)
            (appendTuple s₀ (σ s₀)) ((hlam s₀ (σ s₀)).mpr rfl))
      have hgen : Subgroup.closure
          ((⋃ i : Fin ((Fintype.card A) ^ k), (psgsRowFinset R_fin i : Set _)) ∪
            (S_finset : Set _)) = C 0 := by
        simp only [coe_psgsRowFinset, hS_coe]; exact hPs.generates
      have hsatRow : ∀ i : Fin ((Fintype.card A) ^ k),
          ∀ x ∈ psgsRowFinset R_fin i, ∀ y ∈ psgsRowFinset R_fin i,
            x * y ∈ psgsProdSet (psgsRowFinset R_fin) (Subgroup.closure (S_finset : Set _)) 0 := by
        intro i x hx y hy
        rw [hS_coe, ← groupSpan_def]
        rw [mem_psgsRowFinset_iff] at hx hy
        rcases hx with ⟨ν₀, hν₀⟩; rcases hy with ⟨ν₁, hν₁⟩
        let μ_i := natToNumbTuple A k i.val
        let p : Tuple A (List.replicate (3 * k) .numb) := fun ⟨idx, hidx⟩ ↦
          cast (congrArg (SortVal A) (by simp))
            ((if h1 : idx < k then
                cast (congrArg (SortVal A) (by simp)) (μ_i ⟨idx, by simp; omega⟩)
              else if h2 : idx < 2 * k then
                cast (congrArg (SortVal A) (by simp)) (ν₀ ⟨idx - k, by simp; omega⟩)
              else cast (congrArg (SortVal A) (by simp))
                (ν₁ ⟨idx - 2 * k, by simp at hidx ⊢; omega⟩)) : SortVal A .numb)
        have he0 : IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R_fin
            (PredAssign.cons S_fin I_p)) (commonRowEntryFormula (sig := sig) 0 k r wt _)
            (appendTuple st p)) x := fun s t ↦ by
          dsimp only; rw [eval_commonRowEntryFormula]
          have hμ_p : commonRowMuProj k p = μ_i := by
            ext j; have hj : j.val < k := by simpa using j.isLt
            simp only [commonRowMuProj, p, hj, ↓reduceDIte, cast_cast]
            exact cast_eq _ (μ_i j)
          have hν_p : commonRowNuProj 0 k p = ν₀ := by
            ext j; have hj : j.val < k := by simpa using j.isLt
            have h1 : ¬ (((0 : Fin 2).val + 1) * k + j.val < k) := by
              simp only [Fin.val_zero]; omega
            have h2 : ((0 : Fin 2).val + 1) * k + j.val < 2 * k := by
              simp only [Fin.val_zero]; omega
            simp only [commonRowNuProj, p, h1, h2, ↓reduceDIte, cast_cast]
            exact cast_dep_fin_eq ν₀ (by simp only [Fin.val_zero]; omega) _
          rw [hμ_p, hν_p]; exact hν₀ s t
        have he1 : IsPermGraph (fun st ↦ evalFormula A (PredAssign.cons R_fin
            (PredAssign.cons S_fin I_p)) (commonRowEntryFormula (sig := sig) 1 k r wt _)
            (appendTuple st p)) y := fun s t ↦ by
          dsimp only; rw [eval_commonRowEntryFormula]
          have hμ_p : commonRowMuProj k p = μ_i := by
            ext j; have hj : j.val < k := by simpa using j.isLt
            simp only [commonRowMuProj, p, hj, ↓reduceDIte, cast_cast]
            exact cast_eq _ (μ_i j)
          have hν_p : commonRowNuProj 1 k p = ν₁ := by
            ext j; have hj : j.val < k := by simpa using j.isLt
            have h1 : ¬ (((1 : Fin 2).val + 1) * k + j.val < k) := by
              simp only [Fin.val_one]; omega
            have h2 : ¬ (((1 : Fin 2).val + 1) * k + j.val < 2 * k) := by
              simp only [Fin.val_one]; omega
            simp only [commonRowNuProj, p, h1, h2, ↓reduceDIte, cast_cast]
            exact cast_dep_fin_eq ν₁ (by simp only [Fin.val_one]; omega) _
          rw [hμ_p, hν_p]; exact hν₁ s t
        exact hAll_s p (x * y) (isPermGraph_permCompFormula A _ he1 he0)
      have hab_C0 : ∀ x ∈ C 0, ∀ y ∈ C 0, Commute x y := by
        rw [hC0]; exact hAb A hKA
      obtain ⟨hspan_eq, _⟩ :=
        psgs_saturated_abelian_common_row hpart hS_sub hgen hab_C0 hsatRow
      rw [hS_coe, ← groupSpan_def] at hspan_eq
      have hφ_H_eq : evalFormula A PredAssign.nil φ_H = S_fin := by
        funext v; apply propext
        rw [evalFormula_substPred0, evalFormula_substPred0]
        have h1 : (fun x ↦ evalFormula A PredAssign.nil P_list (appendTuple x v)) = S_p :=
          funext fun x ↦ propext (evalFormula_weakenRightFormula A PredAssign.nil _ _ _ x v)
        have h2 : (fun x ↦ evalFormula A (PredAssign.cons S_p PredAssign.nil)
              (shiftPredFormula [wS] P_table) (appendTuple x v)) = R_p :=
          funext fun x ↦ propext (by
            rw [← appendPredAssign_cons_nil _ PredAssign.nil, evalFormula_shiftPredFormula,
              evalFormula_weakenRightFormula])
        rw [h1, h2]
      change groupSpan (evalFormula A PredAssign.nil φ_H) = H A
      rw [hφ_H_eq, hspan_eq, hCend]
    · exact subgroup_perm_eq_of_isEmpty (not_nonempty_iff.mp hA) _ _

end MainTheorems

end Papers.arxiv_2609_00499
