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

public import Papers.arxiv_2609_00499.ColouredReindex

/-!
# Definability of Coloured Graph Automorphisms in `FPC` (`sec:col_graph_aut`, §5.2–5.3)

Formalizes the `FPC` Cayley-graph enumeration of polynomially bounded local groups
(`phiStarFormula`, `lem_enumeration`), the `FPC` ordered generating set for the direct product of
local centres (`zetaFormula`, `corol_centre_ordered`), the reduction to abelian local groups
(`prop_wlog_abelian`), and the main `FPC` automorphism-group definability theorem on `oPBCG_k`
(`pbcgMemFormula`, `thm_pbcg`) from Section 5.2–5.3 (`ColouredAut.tex:168-236`) of Anatole Dahan,
*Subgroup Accessibility in Group Order Logic* (`arXiv:2609.00499`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Local-Slice Normalization and Cayley-Graph Enumeration (`lem:enumeration`) -/

section Enumeration

private abbrev pairElem {A : Type u} [Fintype A] (x y : A) : Tuple A [VarSort.elem, VarSort.elem] :=
  consTuple (s := VarSort.elem) x (consTuple (s := VarSort.elem) y nilTuple)

private lemma closure_eq_of_one_mem_mul_gen {G : Type*} [Group G] [Finite G]
    {S U : Set G} (h1 : (1 : G) ∈ U) (hsub : U ⊆ (Subgroup.closure S : Set G))
    (hmul : ∀ γ ∈ S, ∀ u ∈ U, γ * u ∈ U) :
    U = (Subgroup.closure S : Set G) := by
  have hinv : ∀ γ ∈ S, ∀ u ∈ U, γ⁻¹ * u ∈ U := fun γ hγ u hu ↦ by
    let f : ↥U → ↥U := fun x ↦ ⟨γ * x.1, hmul γ hγ x.1 x.2⟩
    have hinj : Function.Injective f := fun x₁ x₂ h ↦
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    obtain ⟨⟨u', hu'⟩, heq⟩ := (Finite.surjective_of_injective hinj) ⟨u, hu⟩
    have hmul_eq : γ * u' = u := congrArg Subtype.val heq
    exact (show γ⁻¹ * u = u' by rw [← hmul_eq, inv_mul_cancel_left]) ▸ hu'
  let H : Subgroup G :=
    { carrier := {g : G | ∀ u ∈ U, g * u ∈ U ∧ g⁻¹ * u ∈ U}
      one_mem' := fun u hu ↦ by simp [hu]
      mul_mem' := fun {a b} ha hb u hu ↦
        ⟨by rw [mul_assoc]; exact (ha _ (hb u hu).1).1,
         by rw [mul_inv_rev, mul_assoc]; exact (hb _ (ha u hu).2).2⟩
      inv_mem' := fun {a} ha u hu ↦ ⟨(ha u hu).2, by simpa using (ha u hu).1⟩ }
  have hle : Subgroup.closure S ≤ H :=
    (Subgroup.closure_le _).mpr fun γ hγ u hu ↦ ⟨hmul γ hγ u hu, hinv γ hγ u hu⟩
  exact Set.Subset.antisymm hsub fun g hg ↦ by simpa using (hle hg 1 h1).1

-- Helper placing X(μ, q, x, y) or phiExt(μ, q, x, y) inside the Cayley-BFS context:
private def predWAt {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    FPOrdFormula (pbcgSig k) ((List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :: Δ) Γ :=
  let p_head : Fin ([VarSort.numb] : List VarSort).length → Fin Γ.length := fun _ ↦ i_μ
  let hp_head : ∀ j : Fin ([VarSort.numb] : List VarSort).length, Γ[p_head j] =
    ([VarSort.numb])[j] :=
    fun ⟨0, _⟩ ↦ h_μ
  let p_st : Fin ([VarSort.elem, VarSort.elem] : List VarSort).length → Fin Γ.length :=
    fun ⟨j, _⟩ ↦ match j with | 0 => i_s | 1 => i_t
  let hp_st : ∀ j : Fin ([VarSort.elem, VarSort.elem] : List VarSort).length, Γ[p_st j] =
    ([VarSort.elem, VarSort.elem])[j] :=
    fun ⟨j, _⟩ ↦ match j with | 0 => h_s | 1 => h_t
  .predVar ⟨0, by simp⟩ fun idx ↦
    varAt (pairIdx (pairIdx p_head p_ν) p_st idx)
      (pairIdx_sort (pairIdx_sort hp_head hp_ν) hp_st idx)

private lemma predWAt_isFO {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    IsFO (predWAt (k := k) (Δ := Δ) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) :=
  predVar_isFO _ fun _ ↦ varAt_isFrag _ _

private lemma predWAt_isFPC {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    IsFPC (predWAt (k := k) (Δ := Δ) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) :=
  predVar_isFrag _ fun _ ↦ varAt_isFrag _ _

private lemma eval_predWAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} {Γ : List VarSort}
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (I : PredAssign A Δ)
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem)
    (v : Tuple A Γ) (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k VarSort.numb))
    (s t : A)
    (hμv : HEq (v i_μ) μ) (hνv : ∀ j, HEq (v (p_ν j)) (ν j))
    (hsv : HEq (v i_s) s) (htv : HEq (v i_t) t) :
    evalFormula A (PredAssign.cons X I) (predWAt (k := k) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) v ↔
      X (appendTuple (consTuple μ ν) (consTuple (s := VarSort.elem) s (consTuple (s :=
        VarSort.elem) t nilTuple))) := by
  rw [predWAt, evalFormula_predVar]
  have h1 : ∀ j : Fin ([VarSort.numb] : List VarSort).length,
      HEq (v i_μ) (consTuple μ nilTuple j) := fun ⟨0, _⟩ ↦ hμv
  have hcons : appendTuple (consTuple μ nilTuple) ν = consTuple μ ν := by
    ext ⟨j, _⟩; cases j <;> rfl
  rw [← hcons]
  apply iff_of_eq; refine congrArg X (funext fun idx ↦ ?_)
  exact evalTerm_varAt_heq (sig := pbcgSig k) A (PredAssign.cons X I) _ _ v
    (pairIdx_heq _ _ v (appendTuple (consTuple μ nilTuple) ν)
      (pairElem s t)
      (pairIdx_heq _ _ v (consTuple μ nilTuple) ν h1 hνv)
      (fun ⟨j, _⟩ ↦ by match j with | 0 => exact hsv | 1 => exact htv) idx)

private def phiExtAt {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    FPOrdFormula (pbcgSig k) Δ Γ :=
  let p_head : Fin ([VarSort.numb] : List VarSort).length → Fin Γ.length := fun _ ↦ i_μ
  let hp_head : ∀ j : Fin ([VarSort.numb] : List VarSort).length, Γ[p_head j] =
    ([VarSort.numb])[j] :=
    fun ⟨0, _⟩ ↦ h_μ
  let p_st : Fin ([VarSort.elem, VarSort.elem] : List VarSort).length → Fin Γ.length :=
    fun ⟨j, _⟩ ↦ match j with | 0 => i_s | 1 => i_t
  let hp_st : ∀ j : Fin ([VarSort.elem, VarSort.elem] : List VarSort).length, Γ[p_st j] =
    ([VarSort.elem, VarSort.elem])[j] :=
    fun ⟨j, _⟩ ↦ match j with | 0 => h_s | 1 => h_t
  mapVarFormula (pairIdx (pairIdx p_head p_ν) p_st)
    (pairIdx_sort (pairIdx_sort hp_head hp_ν) hp_st) (phiExtFormula k)

private lemma phiExtAt_isFPC {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    IsFPC (phiExtAt (k := k) (Δ := Δ) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) :=
  mapVarFormula_isFPC _ _ (phiExtFormula_isFPC k)

private lemma eval_phiExtAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} {Γ : List VarSort} (I : PredAssign A Δ)
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem)
    (v : Tuple A Γ) (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k VarSort.numb))
    (s t : A)
    (hμv : HEq (v i_μ) μ) (hνv : ∀ j, HEq (v (p_ν j)) (ν j))
    (hsv : HEq (v i_s) s) (htv : HEq (v i_t) t) :
    evalFormula A I (phiExtAt (k := k) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) v ↔
      evalFormula A I (phiExtFormula k)
        (appendTuple (consTuple μ ν) (consTuple (s := VarSort.elem) s (consTuple (s :=
          VarSort.elem) t nilTuple))) := by
  have hcons : appendTuple (consTuple μ nilTuple) ν = consTuple μ ν := by
    ext ⟨j, _⟩; cases j <;> rfl
  rw [← hcons]
  exact evalFormula_mapVarFormula_heq (sig := pbcgSig k) A I _ _ _ v
    (pairIdx_heq _ _ v (appendTuple (consTuple μ nilTuple) ν)
      (pairElem s t)
      (pairIdx_heq _ _ v (consTuple μ nilTuple) ν (fun ⟨0, _⟩ ↦ hμv) hνv)
      (fun ⟨j, _⟩ ↦ by match j with | 0 => exact hsv | 1 => exact htv))
    (phiExtFormula k)

-- Candidate pair freshness `isNewCayleyPairFormula k` in context `List.replicate (2 * k) .numb ++
-- [.numb]`:
private def cayleyCompAt {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_q1 p_q2 : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_q1 : ∀ j, Γ[p_q1 j] = (List.replicate k VarSort.numb)[j])
    (hp_q2 : ∀ j, Γ[p_q2 j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    FPOrdFormula (pbcgSig k) ((List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :: Δ) Γ :=
  .ex VarSort.elem (.and
    (predWAt i_μ.succ h_μ (fun j ↦ (p_q1 j).succ) hp_q1 i_s.succ ⟨0, Nat.succ_pos _⟩ h_s rfl)
    (phiExtAt i_μ.succ h_μ (fun j ↦ (p_q2 j).succ) hp_q2 ⟨0, Nat.succ_pos _⟩ i_t.succ rfl h_t))

private lemma cayleyCompAt_isFPC {k : ℕ} {Δ : List (List VarSort)} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_q1 p_q2 : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_q1 : ∀ j, Γ[p_q1 j] = (List.replicate k VarSort.numb)[j])
    (hp_q2 : ∀ j, Γ[p_q2 j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    IsFPC (cayleyCompAt (k := k) (Δ := Δ) i_μ h_μ p_q1 p_q2 hp_q1 hp_q2 i_s i_t h_s h_t) :=
  ex_isFPC (and_isFPC (predWAt_isFPC _ _ _ _ _ _ _ _)
    (phiExtAt_isFPC _ _ _ _ _ _ _ _))

private lemma eval_cayleyCompAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Δ : List (List VarSort)} {Γ : List VarSort}
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (I : PredAssign A Δ)
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_q1 p_q2 : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_q1 : ∀ j, Γ[p_q1 j] = (List.replicate k VarSort.numb)[j])
    (hp_q2 : ∀ j, Γ[p_q2 j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem)
    (v : Tuple A Γ) (μ : SortVal A VarSort.numb) (q₁ q₂ : Tuple A (List.replicate k VarSort.numb))
    (s t : A)
    (hμv : HEq (v i_μ) μ) (hq1 : ∀ j, HEq (v (p_q1 j)) (q₁ j))
    (hq2 : ∀ j, HEq (v (p_q2 j)) (q₂ j)) (hsv : HEq (v i_s) s) (htv : HEq (v i_t) t) :
    evalFormula A (PredAssign.cons X I)
      (cayleyCompAt (k := k) i_μ h_μ p_q1 p_q2 hp_q1 hp_q2 i_s i_t h_s h_t) v ↔
      ∃ z : A,
        X (appendTuple (consTuple μ q₁) (consTuple (s := VarSort.elem) s (consTuple (s :=
          VarSort.elem) z nilTuple))) ∧
        evalFormula A (PredAssign.cons X I) (phiExtFormula k)
          (appendTuple (consTuple μ q₂) (consTuple (s := VarSort.elem) z (consTuple (s :=
            VarSort.elem) t nilTuple))) := by
  rw [cayleyCompAt, evalFormula_ex]
  refine exists_congr fun z ↦ ?_
  rw [evalFormula_and]
  refine and_congr ?_ ?_
  · exact eval_predWAt (k := k) X I _ _ _ _ _ _ _ _ (consTuple (s :=
      VarSort.elem) z v) μ q₁ s z hμv hq1 hsv HEq.rfl
  · exact eval_phiExtAt (k := k) (PredAssign.cons X I) _ _ _ _ _ _ _ _ (consTuple (s :=
      VarSort.elem) z v) μ q₂ z t hμv hq2 HEq.rfl htv

private lemma elem2_allNumb_sort {L : List VarSort} [IsAllNumb L] {i : ℕ} (hi : 2 ≤ i)
    (h : i < ([VarSort.elem, VarSort.elem] ++ L).length) :
    ([VarSort.elem, VarSort.elem] ++ L)[i]'h = VarSort.numb := by
  have hsub : i - 2 < L.length := by simp at h; omega
  exact (@getElem_append_eq_right VarSort [VarSort.elem, VarSort.elem] L i (i - 2) h hsub
    (by dsimp; omega)).trans (getElem_isAllNumb ⟨i - 2, hsub⟩)

private def newCayleyC1 (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ((List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :: Δ)
      (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]) :=
  exTuple [VarSort.elem, VarSort.elem]
    (predWAt ⟨2 + 2 * k, lt_len (by omega)⟩ (elem2_allNumb_sort (by dsimp; omega) _)
      (repIdx 2 (le_len (by omega)))
      (repSort fun _ ↦ elem2_allNumb_sort (by omega) _)
      ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl)

private def newCayleyC2 (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ((List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :: Δ)
      (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]) :=
  exTuple [VarSort.elem, VarSort.elem]
    (phiExtAt ⟨2 + 2 * k, lt_len (by omega)⟩ (elem2_allNumb_sort (by dsimp; omega) _)
      (repIdx (2 + k) (le_len (by omega)))
      (repSort fun _ ↦ elem2_allNumb_sort (by omega) _)
      ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl)

private def newCayleyC3 (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ((List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :: Δ)
      (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]) :=
  allTuple (List.replicate k VarSort.numb) (exTuple [VarSort.elem, VarSort.elem] (.and
    (cayleyCompAt ⟨2 + 3 * k, lt_len (by omega)⟩ (elem2_allNumb_sort (by dsimp; omega) _)
      (repIdx (2 + k) (le_len (by omega)))
      (repIdx (2 + 2 * k) (le_len (by omega)))
      (repSort fun _ ↦ elem2_allNumb_sort (by omega) _)
      (repSort fun _ ↦ elem2_allNumb_sort (by omega) _)
      ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl)
    (.not (predWAt ⟨2 + 3 * k, lt_len (by omega)⟩ (elem2_allNumb_sort (by dsimp; omega) _)
      (repIdx 2 (le_len (by omega)))
      (repSort fun _ ↦ elem2_allNumb_sort (by omega) _)
      ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl))))

private def isNewCayleyPairFormula (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ((List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :: Δ)
      (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]) :=
  .and (newCayleyC1 k) (.and (newCayleyC2 k) (newCayleyC3 k))

private lemma isNewCayleyPairFormula_isFPC (k : ℕ) {Δ : List (List VarSort)} :
    IsFPC (isNewCayleyPairFormula k (Δ := Δ)) :=
  and_isFPC (exTuple_isFPC (predWAt_isFPC _ _ _ _ _ _ _ _))
    (and_isFPC (exTuple_isFPC (phiExtAt_isFPC _ _ _ _ _ _ _ _))
      (allTuple_isFPC (exTuple_isFPC (and_isFPC
        (cayleyCompAt_isFPC _ _ _ _ _ _ _ _ _ _)
        (not_isFPC (predWAt_isFPC _ _ _ _ _ _ _ _))))))

private def firstPairSubMap (k : ℕ) :
    Fin (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]).length →
      Fin (List.replicate (2 * k) VarSort.numb ++
        (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb])).length :=
  fun i ↦
    if _ : i.val < 2 * k then ⟨i.val, lt_len (by omega)⟩
    else ⟨4 * k, lt_len (by omega)⟩

private def isFirstNewCayleyPairFormula (k : ℕ) {Δ : List (List VarSort)} :
    FPOrdFormula (pbcgSig k) ((List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :: Δ)
      (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]) :=
  let w2k : List VarSort := List.replicate (2 * k) VarSort.numb
  let Γ₀ : List VarSort := w2k ++ [VarSort.numb]
  let hlex1 : ∀ j : Fin (2 * k),
      (w2k ++ Γ₀)[0 + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb :=
    fun j ↦ getElem_isAllNumb ⟨0 + j.val, lt_len (by have := j.isLt; omega)⟩
  let hlex2 : ∀ j : Fin (2 * k),
      (w2k ++ Γ₀)[2 * k + j.val]'(lt_len (by have := j.isLt; omega)) = VarSort.numb :=
    fun j ↦ getElem_isAllNumb ⟨2 * k + j.val, lt_len (by have := j.isLt; omega)⟩
  let hsub_sort : ∀ i, (w2k ++ Γ₀)[firstPairSubMap k i] = Γ₀[i] := fun i ↦
    (getElem_isAllNumb (firstPairSubMap k i)).trans (getElem_isAllNumb i).symm
  .and (isNewCayleyPairFormula k)
    (allTuple w2k (.imp
      (placeReplicate2 (tupleLexLtFormula (2 * k)) 0 (2 * k)
        (le_len (by omega)) (le_len (by omega)) hlex1 hlex2)
      (.not (mapVarFormula (firstPairSubMap k) hsub_sort (isNewCayleyPairFormula k)))))

private lemma isFirstNewCayleyPairFormula_isFPC (k : ℕ) {Δ : List (List VarSort)} :
    IsFPC (isFirstNewCayleyPairFormula k (Δ := Δ)) :=
  and_isFPC (isNewCayleyPairFormula_isFPC k) (allTuple_isFPC (imp_isFPC
    (placeReplicate2_isFrag _ _ _ _ _ _ (tupleLexLtFormula_isFO (2 * k)).toIsFPC)
    (not_isFPC (mapVarFormula_isFPC _ _ (isNewCayleyPairFormula_isFPC k)))))

private def phiStarOccPred (k : ℕ) :
    FPOrdFormula (pbcgSig k) [List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]]
      (List.replicate k VarSort.numb ++ [VarSort.numb]) :=
  exTuple [VarSort.elem, VarSort.elem]
    (predWAt ⟨2 + k, lt_len (by omega)⟩ (elem2_allNumb_sort (by dsimp; omega) _)
      (repIdx 2 (le_len (by omega)))
      (repSort fun _ ↦ elem2_allNumb_sort (by omega) _)
      ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl)

private lemma w_sort_numb {k i : ℕ} (hi : i < k + 1)
    (h : i < (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length) :
    (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])[i]'h =
      VarSort.numb :=
  (@getElem_append_eq_left VarSort (List.replicate (k + 1) VarSort.numb)
    [VarSort.elem, VarSort.elem] i h (lt_len hi)).trans (List.getElem_replicate _)

private lemma w_sort_s (k : ℕ)
    (h : k + 1 < (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length) :
    (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])[k + 1]'h =
      VarSort.elem :=
  @getElem_append_eq_right VarSort (List.replicate (k + 1) VarSort.numb)
    [VarSort.elem, VarSort.elem] (k + 1) 0 h (by decide) (by rw [List.length_replicate])

private lemma w_sort_t (k : ℕ)
    (h : k + 2 < (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length) :
    (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])[k + 2]'h =
      VarSort.elem :=
  @getElem_append_eq_right VarSort (List.replicate (k + 1) VarSort.numb)
    [VarSort.elem, VarSort.elem] (k + 2) 1 h (by decide) (by rw [List.length_replicate])

private lemma w_ex_sort_μ (k : ℕ)
    (h : 1 < ([VarSort.elem] ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])).length) :
    ([VarSort.elem] ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))[1]'h =
      VarSort.numb :=
  (@getElem_append_eq_right VarSort [VarSort.elem]
    (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) 1 0 h
    (lt_len (by omega)) rfl).trans (w_sort_numb (Nat.zero_lt_succ k) _)

private lemma qp_w_sort_numb {k m : ℕ} (hm : m < 2 * k + (k + 1))
    (h : m < (List.replicate (2 * k) VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])).length) :
    (List.replicate (2 * k) VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))[m]'h =
      VarSort.numb := by
  by_cases hlt : m < 2 * k
  · exact (@getElem_append_eq_left VarSort (List.replicate (2 * k) VarSort.numb) _ m h
      (lt_len hlt)).trans (List.getElem_replicate _)
  · have hsub : m - 2 * k <
        (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length :=
      lt_len (by omega)
    exact (@getElem_append_eq_right VarSort (List.replicate (2 * k) VarSort.numb) _
      m (m - 2 * k) h hsub (by rw [List.length_replicate]; omega)).trans
      (w_sort_numb (by omega) hsub)

private lemma qp_w_sort_s (k : ℕ)
    (h : 3 * k + 1 < (List.replicate (2 * k) VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])).length) :
    (List.replicate (2 * k) VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))[3 * k + 1]'h =
      VarSort.elem :=
  have hs : k + 1 <
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length :=
    lt_len (by omega)
  (@getElem_append_eq_right VarSort (List.replicate (2 * k) VarSort.numb) _
    (3 * k + 1) (k + 1) h hs (by rw [List.length_replicate]; omega)).trans (w_sort_s k hs)

private lemma qp_w_sort_t (k : ℕ)
    (h : 3 * k + 2 < (List.replicate (2 * k) VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])).length) :
    (List.replicate (2 * k) VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))[3 * k + 2]'h =
      VarSort.elem :=
  have ht : k + 2 <
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length :=
    lt_len (by omega)
  (@getElem_append_eq_right VarSort (List.replicate (2 * k) VarSort.numb) _
    (3 * k + 2) (k + 2) h ht (by rw [List.length_replicate]; omega)).trans (w_sort_t k ht)

private def phiStarBaseF (k : ℕ) :
    FPOrdFormula (pbcgSig k) [List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]]
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
  .and (.ex VarSort.elem (colourRankAt ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩
      (w_ex_sort_μ k _) rfl))
    (.and (placeReplicate (tupleZeroFormula k) 1 (le_len (by omega))
        (fun j ↦ w_sort_numb (by have := j.isLt; omega) _))
      (.eq (varAt ⟨k + 1, lt_len (by omega)⟩ (w_sort_s k _))
        (varAt ⟨k + 2, lt_len (by omega)⟩ (w_sort_t k _))))

private def phiStarOccMap (k : ℕ) :
    Fin (List.replicate k VarSort.numb ++ [VarSort.numb]).length →
      Fin (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length :=
  fun i ↦
    if _ : i.val < k then ⟨1 + i.val, lt_len (by omega)⟩
    else ⟨0, lt_len (by omega)⟩

private lemma phiStarOccMap_sort (k : ℕ)
    (i : Fin (List.replicate k VarSort.numb ++ [VarSort.numb]).length) :
    (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])[phiStarOccMap k i] =
      (List.replicate k VarSort.numb ++ [VarSort.numb])[i] := by
  have hlhs : (List.replicate (k + 1) VarSort.numb ++
      [VarSort.elem, VarSort.elem])[phiStarOccMap k i] = VarSort.numb := by
    by_cases h : i.val < k <;> simp only [phiStarOccMap, h, ↓reduceDIte]
    · exact w_sort_numb (by dsimp; omega) _
    · exact w_sort_numb (Nat.zero_lt_succ k) _
  exact hlhs.trans (getElem_isAllNumb i).symm

private def phiStarQpMap (k : ℕ) :
    Fin (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]).length →
      Fin (List.replicate (2 * k) VarSort.numb ++
        (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])).length :=
  fun i ↦
    if _ : i.val < 2 * k then ⟨i.val, lt_len (by omega)⟩
    else ⟨2 * k, lt_len (by omega)⟩

private lemma phiStarQpMap_sort (k : ℕ)
    (i : Fin (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb]).length) :
    (List.replicate (2 * k) VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))[phiStarQpMap k i] =
      (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb])[i] :=
  (qp_w_sort_numb (by dsimp only [phiStarQpMap]; split <;> (dsimp; omega)) _).trans
    (getElem_isAllNumb i).symm

private def phiStarStepRecF (k : ℕ) :
    FPOrdFormula (pbcgSig k) [List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]]
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
  .and (mapVarFormula (phiStarOccMap k) (phiStarOccMap_sort k)
      (countNumbTupleFormula k k (phiStarOccPred k)))
    (exTuple (List.replicate (2 * k) VarSort.numb) (.and
      (mapVarFormula (phiStarQpMap k) (phiStarQpMap_sort k) (isFirstNewCayleyPairFormula k))
      (cayleyCompAt ⟨2 * k, lt_len (by omega)⟩ (qp_w_sort_numb (by dsimp; omega) _)
        (repIdx 0 (le_len (by omega)))
        (repIdx k (le_len (by omega)))
        (repSort fun j ↦ qp_w_sort_numb (by have := j.isLt; omega) _)
        (repSort fun j ↦ qp_w_sort_numb (by have := j.isLt; omega) _)
        ⟨3 * k + 1, lt_len (by omega)⟩
        ⟨3 * k + 2, lt_len (by omega)⟩ (qp_w_sort_s k _) (qp_w_sort_t k _))))

private def phiStarStepCore (k : ℕ) :
    FPOrdFormula (pbcgSig k) [List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]]
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
  .or (phiStarBaseF k) (phiStarStepRecF k)

private lemma phiStarStepCore_isFPC (k : ℕ) : IsFPC (phiStarStepCore k) :=
  or_isFPC
    (and_isFPC (ex_isFPC (colourRankAt_isFPC _ _ _ _))
      (and_isFPC (placeReplicate_isFrag _ _ _ (tupleZeroFormula_isFO k).toIsFPC)
        (eq_isFrag (varAt_isFrag _ _) (varAt_isFrag _ _))))
    (and_isFPC
      (mapVarFormula_isFPC _ _ (countNumbTupleFormula_isFPC k k
        (exTuple_isFPC (predWAt_isFPC _ _ _ _ _ _ _ _))))
      (exTuple_isFPC (and_isFPC
        (mapVarFormula_isFPC _ _ (isFirstNewCayleyPairFormula_isFPC k))
        (cayleyCompAt_isFPC _ _ _ _ _ _ _ _ _ _))))

/-- `FPC` Cayley-graph enumeration formula `Φ^*(μ, ν, s, t)` (`lem:enumeration`,
`ColouredAut.tex:168-180`). -/
def phiStarFormula (k : ℕ) :
    FPOrdFormula (pbcgSig k) [] (List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
  let W := List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]
  .ifp W (weakenRightFormula W W (phiStarStepCore k)) (fun i ↦ .var i)

/-- `phiStarFormula k` belongs to the fragment `FPC`. -/
lemma phiStarFormula_isFPC (k : ℕ) : IsFPC (phiStarFormula k) :=
  ifp_isFPC (weakenRightFormula_isFPC _ _ (phiStarStepCore_isFPC k)) (fun _ ↦ var_isFrag _)

/-- `singleColourPerm hR i 1` acts as the identity on `A`. -/
lemma singleColourPerm_one_apply {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (i : Fin (numColours (pbcgPreord k A))) (s : A) :
    singleColourPerm hR i 1 s = s := by
  by_cases hs : s ∈ colourClass k A i.val
  · exact singleColourPerm_apply_same hR i 1 ⟨s, hs⟩
  · exact singleColourPerm_apply_ne hR i 1 hs

/-- Composition of two `singleColourPerm` extensions on the same colour class `i`. -/
lemma singleColourPerm_comp_apply {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (i : Fin (numColours (pbcgPreord k A)))
    (γ₂ γ₁ : Equiv.Perm ↥(colourClass k A i.val)) (s : A) :
    singleColourPerm hR i γ₂ (singleColourPerm hR i γ₁ s) =
      singleColourPerm hR i (γ₂ * γ₁) s := by
  by_cases hs : s ∈ colourClass k A i.val
  · rw [singleColourPerm_apply_same hR i γ₁ ⟨s, hs⟩,
      singleColourPerm_apply_same hR i γ₂ (γ₁ ⟨s, hs⟩),
      singleColourPerm_apply_same hR i (γ₂ * γ₁) ⟨s, hs⟩]
    rfl
  · rw [singleColourPerm_apply_ne hR i γ₁ hs, singleColourPerm_apply_ne hR i γ₂ hs,
      singleColourPerm_apply_ne hR i (γ₂ * γ₁) hs]

private def q1Of {k : ℕ} {A : Type u} [Fintype A]
    (qp : Tuple A (List.replicate (2 * k) VarSort.numb)) : Tuple A (List.replicate k VarSort.numb)
      :=
  fun j ↦ cast (congrArg (SortVal A) (by simp))
    (qp ⟨j.val, by have := j.isLt; simp at *; omega⟩)

private def q2Of {k : ℕ} {A : Type u} [Fintype A]
    (qp : Tuple A (List.replicate (2 * k) VarSort.numb)) : Tuple A (List.replicate k VarSort.numb)
      :=
  fun j ↦ cast (congrArg (SortVal A) (by simp))
    (qp ⟨k + j.val, by have := j.isLt; simp at *; omega⟩)

private def pairOf {k : ℕ} {A : Type u} [Fintype A]
    (q₁ q₂ : Tuple A (List.replicate k VarSort.numb))
      : Tuple A (List.replicate (2 * k) VarSort.numb) :=
  cast (congrArg (Tuple A) (by simp [two_mul])) (appendTuple q₁ q₂)

private lemma q1Of_pairOf {k : ℕ} {A : Type u} [Fintype A]
    (q₁ q₂ : Tuple A (List.replicate k VarSort.numb)) : q1Of (pairOf q₁ q₂) = q₁ := by
  ext j
  apply eq_of_heq
  exact (cast_heq _ _).trans ((cast_tuple_heq (by simp [two_mul]) (appendTuple q₁ q₂)
    ⟨j.val, by have := j.isLt; simp at *; omega⟩).trans (appendTuple_get_left_heq q₁ q₂ rfl))

private lemma q2Of_pairOf {k : ℕ} {A : Type u} [Fintype A]
    (q₁ q₂ : Tuple A (List.replicate k VarSort.numb)) : q2Of (pairOf q₁ q₂) = q₂ := by
  ext j
  apply eq_of_heq
  exact (cast_heq _ _).trans ((cast_tuple_heq (by simp [two_mul]) (appendTuple q₁ q₂)
    ⟨k + j.val, by have := j.isLt; simp at *; omega⟩).trans
    (appendTuple_get_right_heq q₁ q₂ (by simp)))

private lemma card_filter_numbTupleVal_lt {k m : ℕ} {A : Type u} [Fintype A]
    (hm : m ≤ (Fintype.card A + 1) ^ k)
    (P : Tuple A (List.replicate k VarSort.numb) → Prop) [DecidablePred P]
    (hP : ∀ ρ : Tuple A (List.replicate k VarSort.numb), P ρ ↔ numbTupleVal ρ < m) :
    (Finset.univ.filter P).card = m := by
  let e : Fin m ≃ ↥(Finset.univ.filter P) :=
    { toFun := fun j ↦ ⟨natToNumbTuple A k j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hP _).mpr (by rw [numbTupleVal_natToNumbTuple (lt_of_lt_of_le j.isLt hm)]; exact j.isLt)⟩⟩
      invFun := fun ρ ↦ ⟨numbTupleVal ρ.1, (hP ρ.1).mp (Finset.mem_filter.mp ρ.2).2⟩
      left_inv := fun j ↦ Fin.ext (numbTupleVal_natToNumbTuple (lt_of_lt_of_le j.isLt hm))
      right_inv := fun ρ ↦ Subtype.ext (natToNumbTuple_numbTupleVal ρ.1) }
  exact (Fintype.card_coe (Finset.univ.filter P)).symm.trans
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin m))

private lemma hex_pair_elem {A : Type u} [Fintype A]
    (P : Tuple A [VarSort.elem, VarSort.elem] → Prop) :
    (∃ st : Tuple A [VarSort.elem, VarSort.elem], P st) ↔
      ∃ s t : A, P (pairElem s t) :=
  ⟨fun ⟨st, hst⟩ ↦
    let s : A := st ⟨0, by decide⟩
    let t : A := st ⟨1, by decide⟩
    ⟨s, t, by
      have heq : pairElem s t = st := by
        ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      exact heq.symm ▸ hst⟩,
   fun ⟨s, t, hst⟩ ↦ ⟨pairElem s t, hst⟩⟩

private lemma eval_newCayleyC1 {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (qp : Tuple A (List.replicate (2 * k) VarSort.numb)) (μ : SortVal A VarSort.numb) :
    evalFormula A (PredAssign.cons X PredAssign.nil) (newCayleyC1 k)
      (appendTuple qp (consTuple μ nilTuple)) ↔
      ∃ s t : A, X (appendTuple (consTuple μ (q1Of qp)) (pairElem s t)) := by
  rw [newCayleyC1, evalFormula_exTuple, hex_pair_elem]
  refine exists_congr fun s ↦ exists_congr fun t ↦ ?_
  have hμ : HEq (appendTuple qp (consTuple μ nilTuple) ⟨2 * k, lt_len (by omega)⟩) μ :=
    appendTuple_get_right_heq qp (consTuple μ nilTuple)
      (j := ⟨0, by decide⟩) (eq_len_add (l := List.replicate (2 * k) VarSort.numb) rfl)
  have hq1 : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple qp (consTuple μ nilTuple)
        ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q1Of qp j) := fun j ↦
    (appendTuple_get_left_heq qp (consTuple μ nilTuple)
      (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans (cast_heq _ _).symm
  exact eval_predWAt (k := k) X PredAssign.nil _ _ _ _ _ _ _ _
    (appendTuple (pairElem s t) (appendTuple qp (consTuple μ nilTuple))) μ (q1Of qp) s t
    ((appendTuple_get_right_heq (pairElem s t) _
      (j := ⟨2 * k, lt_len (by omega)⟩) rfl).trans hμ)
    (fun j ↦ (appendTuple_get_right_heq (pairElem s t) _
      (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans (hq1 j))
    (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨0, by decide⟩) rfl)
    (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨1, by decide⟩) rfl)

private lemma repIdx_val_eq {k : ℕ} {Γ : List VarSort} (o : ℕ) (ho : o + k ≤ Γ.length)
    (j : Fin (List.replicate k VarSort.numb).length) :
    (repIdx o ho j).val = o + j.val := rfl

private lemma eval_newCayleyC2 {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (qp : Tuple A (List.replicate (2 * k) VarSort.numb)) (μ : SortVal A VarSort.numb) :
    evalFormula A (PredAssign.cons X PredAssign.nil) (newCayleyC2 k)
      (appendTuple qp (consTuple μ nilTuple)) ↔
      ∃ s t : A, evalFormula A (PredAssign.cons X PredAssign.nil) (phiExtFormula k)
        (appendTuple (consTuple μ (q2Of qp)) (pairElem s t)) := by
  rw [newCayleyC2, evalFormula_exTuple, hex_pair_elem]
  refine exists_congr fun s ↦ exists_congr fun t ↦ ?_
  have hμ : HEq (appendTuple qp (consTuple μ nilTuple) ⟨2 * k, lt_len (by omega)⟩) μ :=
    appendTuple_get_right_heq qp (consTuple μ nilTuple)
      (j := ⟨0, by decide⟩) (eq_len_add (l := List.replicate (2 * k) VarSort.numb) rfl)
  have hq2 : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple qp (consTuple μ nilTuple)
        ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q2Of qp j) := fun j ↦
    (appendTuple_get_left_heq qp (consTuple μ nilTuple)
      (j := ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans (cast_heq _ _).symm
  exact eval_phiExtAt (k := k) (PredAssign.cons X PredAssign.nil) _ _ _ _ _ _ _ _
    (appendTuple (pairElem s t) (appendTuple qp (consTuple μ nilTuple))) μ (q2Of qp) s t
    ((appendTuple_get_right_heq (pairElem s t) _
      (j := ⟨2 * k, lt_len (by omega)⟩) rfl).trans hμ)
    (fun j ↦ (appendTuple_get_right_heq (pairElem s t) _
      (j := ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩)
      (by rw [repIdx_val_eq]; dsimp; omega)).trans (hq2 j))
    (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨0, by decide⟩) rfl)
    (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨1, by decide⟩) rfl)

private lemma eval_newCayleyC3 {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (qp : Tuple A (List.replicate (2 * k) VarSort.numb)) (μ : SortVal A VarSort.numb) :
    evalFormula A (PredAssign.cons X PredAssign.nil) (newCayleyC3 k)
      (appendTuple qp (consTuple μ nilTuple)) ↔
      ∀ ρ : Tuple A (List.replicate k VarSort.numb), ∃ s t : A,
        (∃ z : A, X (appendTuple (consTuple μ (q1Of qp)) (pairElem s z)) ∧
          evalFormula A (PredAssign.cons X PredAssign.nil) (phiExtFormula k)
            (appendTuple (consTuple μ (q2Of qp)) (pairElem z t))) ∧
        ¬ X (appendTuple (consTuple μ ρ) (pairElem s t)) := by
  rw [newCayleyC3, evalFormula_allTuple]
  have hμ : HEq (appendTuple qp (consTuple μ nilTuple) ⟨2 * k, lt_len (by omega)⟩) μ :=
    appendTuple_get_right_heq qp (consTuple μ nilTuple)
      (j := ⟨0, by decide⟩) (eq_len_add (l := List.replicate (2 * k) VarSort.numb) rfl)
  have hq1 : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple qp (consTuple μ nilTuple)
        ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q1Of qp j) := fun j ↦
    (appendTuple_get_left_heq qp (consTuple μ nilTuple)
      (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans (cast_heq _ _).symm
  have hq2 : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple qp (consTuple μ nilTuple)
        ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q2Of qp j) := fun j ↦
    (appendTuple_get_left_heq qp (consTuple μ nilTuple)
      (j := ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans (cast_heq _ _).symm
  refine forall_congr' fun ρ ↦ ?_
  rw [evalFormula_exTuple, hex_pair_elem]
  refine exists_congr fun s ↦ exists_congr fun t ↦ ?_
  rw [evalFormula_and, evalFormula_not]
  have hμ_u : HEq
      (appendTuple (pairElem s t) (appendTuple ρ (appendTuple qp (consTuple μ nilTuple)))
        ⟨2 + 3 * k, lt_len (by omega)⟩) μ :=
    (appendTuple_get_right_heq (pairElem s t) _ (j := ⟨3 * k, lt_len (by omega)⟩) rfl).trans
      ((appendTuple_get_right_heq ρ _ (j := ⟨2 * k, lt_len (by omega)⟩)
        (eq_len_add (by dsimp; omega))).trans hμ)
  have hρ_u : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple (pairElem s t) (appendTuple ρ (appendTuple qp (consTuple μ nilTuple)))
        ⟨2 + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (ρ j) := fun j ↦
    (appendTuple_get_right_heq (pairElem s t) _
      (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans
      (appendTuple_get_left_heq ρ _ rfl)
  have hq1_u : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple (pairElem s t) (appendTuple ρ (appendTuple qp (consTuple μ nilTuple)))
        ⟨2 + k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q1Of qp j) := fun j ↦
    (appendTuple_get_right_heq (pairElem s t) _
      (j := ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (by dsimp; omega)).trans
      ((appendTuple_get_right_heq ρ _
        (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩)
        (eq_len_add (l := List.replicate k VarSort.numb) rfl)).trans (hq1 j))
  have hq2_u : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple (pairElem s t) (appendTuple ρ (appendTuple qp (consTuple μ nilTuple)))
        ⟨2 + 2 * k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q2Of qp j) := fun j ↦
    (appendTuple_get_right_heq (pairElem s t) _
      (j := ⟨2 * k + j.val, lt_len (by have := fin_lt_len j; omega)⟩)
      (by dsimp; omega)).trans
      ((appendTuple_get_right_heq ρ _
        (j := ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩)
        (eq_len_add (by dsimp; omega))).trans (hq2 j))
  refine and_congr ?_ (not_congr ?_)
  · exact eval_cayleyCompAt (k := k) X PredAssign.nil _ _ _ _ _ _ _ _ _ _ _
      μ (q1Of qp) (q2Of qp) s t hμ_u hq1_u hq2_u
      (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨0, by decide⟩) rfl)
      (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨1, by decide⟩) rfl)
  · exact eval_predWAt (k := k) X PredAssign.nil _ _ _ _ _ _ _ _ _ μ ρ s t
      hμ_u hρ_u
      (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨0, by decide⟩) rfl)
      (appendTuple_get_left_heq (pairElem s t) _ (j := ⟨1, by decide⟩) rfl)

private lemma eval_isNewCayleyPairFormula {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A]
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (qp : Tuple A (List.replicate (2 * k) VarSort.numb)) (μ : SortVal A VarSort.numb) :
    evalFormula A (PredAssign.cons X PredAssign.nil) (isNewCayleyPairFormula k)
      (appendTuple qp (consTuple μ nilTuple)) ↔
      (∃ s t : A, X (appendTuple (consTuple μ (q1Of qp)) (pairElem s t))) ∧
      (∃ s t : A, evalFormula A (PredAssign.cons X PredAssign.nil) (phiExtFormula k)
        (appendTuple (consTuple μ (q2Of qp)) (pairElem s t))) ∧
      (∀ ρ : Tuple A (List.replicate k VarSort.numb), ∃ s t : A,
        (∃ z : A, X (appendTuple (consTuple μ (q1Of qp)) (pairElem s z)) ∧
          evalFormula A (PredAssign.cons X PredAssign.nil) (phiExtFormula k)
            (appendTuple (consTuple μ (q2Of qp)) (pairElem z t))) ∧
        ¬ X (appendTuple (consTuple μ ρ) (pairElem s t))) := by
  rw [isNewCayleyPairFormula, evalFormula_and, evalFormula_and]
  exact and_congr (eval_newCayleyC1 X qp μ)
    (and_congr (eval_newCayleyC2 X qp μ) (eval_newCayleyC3 X qp μ))

private lemma eval_isFirstNewCayleyPairFormula {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A]
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (qp : Tuple A (List.replicate (2 * k) VarSort.numb)) (μ : SortVal A VarSort.numb) :
    evalFormula A (PredAssign.cons X PredAssign.nil) (isFirstNewCayleyPairFormula k)
      (appendTuple qp (consTuple μ nilTuple)) ↔
      evalFormula A (PredAssign.cons X PredAssign.nil) (isNewCayleyPairFormula k)
        (appendTuple qp (consTuple μ nilTuple)) ∧
      ∀ qp' : Tuple A (List.replicate (2 * k) VarSort.numb), numbTupleVal qp' < numbTupleVal qp →
        ¬ evalFormula A (PredAssign.cons X PredAssign.nil) (isNewCayleyPairFormula k)
            (appendTuple qp' (consTuple μ nilTuple)) := by
  rw [isFirstNewCayleyPairFormula, evalFormula_and, evalFormula_allTuple]
  refine and_congr Iff.rfl (forall_congr' fun qp' ↦ ?_)
  rw [evalFormula_imp, evalFormula_not]
  apply imp_congr
  · refine Iff.trans ?_
      (evalFormula_tupleLexLtFormula (sig := pbcgSig k)
        A (PredAssign.cons X PredAssign.nil) (2 * k) qp' qp)
    exact evalFormula_placeReplicate2 (sig := pbcgSig k) (PredAssign.cons X PredAssign.nil)
      (tupleLexLtFormula (2 * k)) 0 (2 * k) _ _ _ _
      (appendTuple qp' (appendTuple qp (consTuple μ nilTuple))) qp' qp
      (fun j ↦ appendTuple_get_left_heq qp' _ (Nat.zero_add j.val))
      (fun _ ↦ heq_b1 qp' qp (consTuple μ nilTuple) (by simp))
  · apply not_congr
    exact evalFormula_mapVarFormula_heq (sig := pbcgSig k) A (PredAssign.cons X PredAssign.nil) _ _
      (appendTuple qp' (consTuple μ nilTuple))
      (appendTuple qp' (appendTuple qp (consTuple μ nilTuple))) (fun idx ↦ by
        by_cases h : idx.val < 2 * k
        · exact (tuple_get_heq _ (j := ⟨idx.val, lt_len (by omega)⟩)
            (by simp only [firstPairSubMap, h, ↓reduceDIte])).trans
            ((appendTuple_get_left_heq qp' (appendTuple qp (consTuple μ nilTuple))
              (i := ⟨idx.val, lt_len (by omega)⟩)
              (j := ⟨idx.val, lt_len h⟩) rfl).trans
              (appendTuple_get_left_heq qp' (consTuple μ nilTuple)
                (i := idx) (j := ⟨idx.val, lt_len h⟩) rfl).symm)
        · have hidx : idx.val = 2 * k := by have := fin_lt_len idx; omega
          exact (tuple_get_heq _ (j := ⟨4 * k, lt_len (by omega)⟩)
            (by simp only [firstPairSubMap, h, ↓reduceDIte])).trans
            ((appendTuple_get_right_heq qp' (appendTuple qp (consTuple μ nilTuple))
                (j := ⟨2 * k, lt_len (by omega)⟩) (eq_len_add (by dsimp; omega))).trans
              ((appendTuple_get_right_heq qp (consTuple μ nilTuple)
                (j := ⟨0, by decide⟩)
                (eq_len_add (l := List.replicate (2 * k) VarSort.numb) rfl)).trans
                (appendTuple_get_right_heq qp' (consTuple μ nilTuple) (i := idx)
                  (j := ⟨0, by decide⟩) (by simp [hidx])).symm)))
      (isNewCayleyPairFormula k)

private lemma eval_phiStarBaseF {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k VarSort.numb)) (s t : A) :
    evalFormula A (PredAssign.cons X PredAssign.nil) (phiStarBaseF k)
      (appendTuple (consTuple μ ν) (pairElem s t)) ↔
      (∃ x : A, (numbFin μ).val = colourRank (pbcgPreord k A) x) ∧ numbTupleVal ν = 0 ∧ s = t := by
  have hμ_u : HEq (appendTuple (consTuple μ ν) (pairElem s t) ⟨0, lt_len (by omega)⟩) μ :=
    appendTuple_get_left_heq (consTuple μ ν) _ (j := ⟨0, lt_len (by omega)⟩) rfl
  have hν_u : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple (consTuple μ ν) (pairElem s t)
        ⟨1 + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (ν j) := fun j ↦
    appendTuple_get_left_heq (consTuple μ ν) _
      (j := ⟨j.val + 1, lt_len (by have := fin_lt_len j; omega)⟩) (Nat.add_comm 1 j.val)
  have hs_u : HEq (appendTuple (consTuple μ ν) (pairElem s t) ⟨k + 1, lt_len (by omega)⟩) s :=
    appendTuple_get_right_heq (consTuple μ ν) _ (j := ⟨0, by decide⟩)
      (eq_len_add (l := VarSort.numb :: List.replicate k VarSort.numb) rfl)
  have ht_u : HEq (appendTuple (consTuple μ ν) (pairElem s t) ⟨k + 2, lt_len (by omega)⟩) t :=
    appendTuple_get_right_heq (consTuple μ ν) _ (j := ⟨1, by decide⟩)
      (eq_len_add (l := VarSort.numb :: List.replicate k VarSort.numb) rfl)
  rw [phiStarBaseF, evalFormula_and, evalFormula_and, evalFormula_ex, evalFormula_eq]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact exists_congr fun x ↦
      eval_colourRankAt (k := k) (PredAssign.cons X PredAssign.nil) hR _ _ _ _
        (consTuple (s := VarSort.elem) x (appendTuple (consTuple μ ν) (pairElem s t))) μ x
        hμ_u HEq.rfl
  · refine Iff.trans ?_
      (evalFormula_tupleZeroFormula (sig := pbcgSig k) A (PredAssign.cons X PredAssign.nil) k ν)
    exact evalFormula_placeReplicate (sig := pbcgSig k) (PredAssign.cons X PredAssign.nil)
      (tupleZeroFormula k) 1 _ _ (appendTuple (consTuple μ ν) (pairElem s t)) ν
      (fun j ↦ hν_u ⟨j.val, lt_len j.isLt⟩)
  · rw [evalTerm_varAt_heq (sig := pbcgSig k) A _ _ _ _ hs_u,
      evalTerm_varAt_heq (sig := pbcgSig k) A _ _ _ _ ht_u]
    exact Iff.rfl

private lemma eval_phiStarStepCore {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (hR : IsTotalPreorder (pbcgPreord k A))
    (X : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) → Prop)
    (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k VarSort.numb)) (s t : A)
    [DecidablePred fun ρ : Tuple A (List.replicate k VarSort.numb) ↦
      ∃ a b : A, X (appendTuple (consTuple μ ρ) (pairElem a b))] :
    evalFormula A (PredAssign.cons X PredAssign.nil) (phiStarStepCore k)
      (appendTuple (consTuple μ ν) (pairElem s t)) ↔
      ((∃ x : A, (numbFin μ).val = colourRank (pbcgPreord k A) x) ∧ numbTupleVal ν = 0 ∧ s = t) ∨
      (numbTupleVal ν = (Finset.univ.filter fun ρ : Tuple A (List.replicate k VarSort.numb) ↦
          ∃ a b : A, X (appendTuple (consTuple μ ρ) (pairElem a b))).card ∧
        ∃ qp : Tuple A (List.replicate (2 * k) VarSort.numb),
          evalFormula A (PredAssign.cons X PredAssign.nil) (isFirstNewCayleyPairFormula k)
            (appendTuple qp (consTuple μ nilTuple)) ∧
          ∃ z : A, X (appendTuple (consTuple μ (q1Of qp)) (pairElem s z)) ∧
            evalFormula A (PredAssign.cons X PredAssign.nil) (phiExtFormula k)
              (appendTuple (consTuple μ (q2Of qp)) (pairElem z t))) := by
  have hdec : (Finset.univ.filter fun ρ : Tuple A (List.replicate k VarSort.numb) ↦
      ∃ a b : A, X (appendTuple (consTuple μ ρ) (pairElem a b))) =
      (@Finset.filter (Tuple A (List.replicate k VarSort.numb))
        (fun ρ ↦ ∃ a b : A, X (appendTuple (consTuple μ ρ) (pairElem a b)))
        (Classical.decPred _) Finset.univ) := by congr 1
  rw [hdec]
  classical
  have hμ_u : HEq (appendTuple (consTuple μ ν) (pairElem s t) ⟨0, lt_len (by omega)⟩) μ :=
    appendTuple_get_left_heq (consTuple μ ν) _ (j := ⟨0, lt_len (by omega)⟩) rfl
  have hν_u : ∀ j : Fin (List.replicate k VarSort.numb).length,
      HEq (appendTuple (consTuple μ ν) (pairElem s t)
        ⟨1 + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (ν j) := fun j ↦
    appendTuple_get_left_heq (consTuple μ ν) _
      (j := ⟨j.val + 1, lt_len (by have := fin_lt_len j; omega)⟩) (Nat.add_comm 1 j.val)
  have hs_u : HEq (appendTuple (consTuple μ ν) (pairElem s t) ⟨k + 1, lt_len (by omega)⟩) s :=
    appendTuple_get_right_heq (consTuple μ ν) _ (j := ⟨0, by decide⟩)
      (eq_len_add (l := VarSort.numb :: List.replicate k VarSort.numb) rfl)
  have ht_u : HEq (appendTuple (consTuple μ ν) (pairElem s t) ⟨k + 2, lt_len (by omega)⟩) t :=
    appendTuple_get_right_heq (consTuple μ ν) _ (j := ⟨1, by decide⟩)
      (eq_len_add (l := VarSort.numb :: List.replicate k VarSort.numb) rfl)
  rw [phiStarStepCore, evalFormula_or]
  refine or_congr (eval_phiStarBaseF hR X μ ν s t) ?_
  rw [phiStarStepRecF, evalFormula_and, evalFormula_exTuple]
  apply and_congr
  · refine Iff.trans ?_
      (Iff.trans
        (evalFormula_countNumbTupleFormula (sig := pbcgSig k)
          A (PredAssign.cons X PredAssign.nil) k k
          (phiStarOccPred k) ν (consTuple μ nilTuple))
        (iff_of_eq (congrArg (numbTupleVal ν = ·) (congrArg Finset.card ?_))))
    · exact evalFormula_mapVarFormula_heq (sig := pbcgSig k) A
        (PredAssign.cons X PredAssign.nil) _ _
        (appendTuple ν (consTuple μ nilTuple))
        (appendTuple (consTuple μ ν) (pairElem s t)) (fun idx ↦ by
          by_cases h : idx.val < k
          · exact (tuple_get_heq _ (j := ⟨1 + idx.val, lt_len (by omega)⟩)
              (by simp only [phiStarOccMap, h, ↓reduceDIte])).trans
              ((hν_u ⟨idx.val, lt_len h⟩).trans
                (appendTuple_get_left_heq ν (consTuple μ nilTuple)
                  (i := idx) (j := ⟨idx.val, lt_len h⟩) rfl).symm)
          · have hidx : idx.val = k := by have := fin_lt_len idx; omega
            exact (tuple_get_heq _ (j := ⟨0, lt_len (by omega)⟩)
              (by simp only [phiStarOccMap, h, ↓reduceDIte])).trans
              (hμ_u.trans (appendTuple_get_right_heq ν (consTuple μ nilTuple)
                (i := idx) (j := ⟨0, by decide⟩)
                (eq_len_add (hidx.trans (Nat.add_zero k).symm))).symm))
        (countNumbTupleFormula k k (phiStarOccPred k))
    · ext ρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, phiStarOccPred,
        evalFormula_exTuple, hex_pair_elem]
      refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
      exact eval_predWAt (k := k) X PredAssign.nil _ _ _ _ _ _ _ _
        (appendTuple (pairElem a b) (appendTuple ρ (consTuple μ nilTuple)))
        μ ρ a b
        ((appendTuple_get_right_heq (pairElem a b) (appendTuple ρ (consTuple μ nilTuple))
          (j := ⟨k, lt_len (by omega)⟩) rfl).trans
          (appendTuple_get_right_heq ρ (consTuple μ nilTuple)
            (j := ⟨0, by decide⟩) (eq_len_add (l := List.replicate k VarSort.numb) rfl)))
        (fun j ↦ (appendTuple_get_right_heq (pairElem a b)
          (appendTuple ρ (consTuple μ nilTuple))
          (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans
          (appendTuple_get_left_heq ρ (consTuple μ nilTuple) rfl))
        (appendTuple_get_left_heq (pairElem a b) _ (j := ⟨0, by decide⟩) rfl)
        (appendTuple_get_left_heq (pairElem a b) _ (j := ⟨1, by decide⟩) rfl)
  · refine exists_congr fun qp ↦ ?_
    rw [evalFormula_and]
    have hμ_qp : HEq (appendTuple qp (appendTuple (consTuple μ ν) (pairElem s t))
        ⟨2 * k, lt_len (by omega)⟩) μ :=
      (appendTuple_get_right_heq qp _ (j := ⟨0, lt_len (by omega)⟩)
        (eq_len_add (l := List.replicate (2 * k) VarSort.numb) rfl)).trans hμ_u
    have hq1_qp : ∀ j : Fin (List.replicate k VarSort.numb).length,
        HEq (appendTuple qp (appendTuple (consTuple μ ν) (pairElem s t))
          ⟨0 + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q1Of qp j) := fun j ↦
      (appendTuple_get_left_heq qp _
        (j := ⟨j.val, lt_len (by have := fin_lt_len j; omega)⟩)
        (Nat.zero_add j.val)).trans (cast_heq _ _).symm
    have hq2_qp : ∀ j : Fin (List.replicate k VarSort.numb).length,
        HEq (appendTuple qp (appendTuple (consTuple μ ν) (pairElem s t))
          ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (q2Of qp j) := fun j ↦
      (appendTuple_get_left_heq qp _
        (j := ⟨k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) rfl).trans
        (cast_heq _ _).symm
    have hs_qp : HEq (appendTuple qp (appendTuple (consTuple μ ν) (pairElem s t))
        ⟨3 * k + 1, lt_len (by omega)⟩) s :=
      (appendTuple_get_right_heq qp _ (j := ⟨k + 1, lt_len (by omega)⟩)
        (eq_len_add (by dsimp; omega))).trans hs_u
    have ht_qp : HEq (appendTuple qp (appendTuple (consTuple μ ν) (pairElem s t))
        ⟨3 * k + 2, lt_len (by omega)⟩) t :=
      (appendTuple_get_right_heq qp _ (j := ⟨k + 2, lt_len (by omega)⟩)
        (eq_len_add (by dsimp; omega))).trans ht_u
    apply and_congr
    · exact evalFormula_mapVarFormula_heq (sig := pbcgSig k) A
        (PredAssign.cons X PredAssign.nil) _ _
        (appendTuple qp (consTuple μ nilTuple))
        (appendTuple qp (appendTuple (consTuple μ ν) (pairElem s t))) (fun idx ↦ by
          by_cases h : idx.val < 2 * k
          · exact (tuple_get_heq _ (j := ⟨idx.val, lt_len (by omega)⟩)
              (by simp only [phiStarQpMap, h, ↓reduceDIte])).trans
              ((appendTuple_get_left_heq qp _
                (i := ⟨idx.val, lt_len (by omega)⟩)
                (j := ⟨idx.val, lt_len h⟩) rfl).trans
                (appendTuple_get_left_heq qp (consTuple μ nilTuple)
                  (i := idx) (j := ⟨idx.val, lt_len h⟩) rfl).symm)
          · have hidx : idx.val = 2 * k := by have := fin_lt_len idx; omega
            exact (tuple_get_heq _ (j := ⟨2 * k, lt_len (by omega)⟩)
              (by simp only [phiStarQpMap, h, ↓reduceDIte])).trans
              (hμ_qp.trans (appendTuple_get_right_heq qp (consTuple μ nilTuple)
                (i := idx) (j := ⟨0, by decide⟩) (by simp [hidx])).symm))
        (isFirstNewCayleyPairFormula k)
    · exact eval_cayleyCompAt (k := k) X PredAssign.nil _ _ _ _ _ _ _ _ _ _ _
        μ (q1Of qp) (q2Of qp) s t hμ_qp hq1_qp hq2_qp hs_qp ht_qp

private lemma localPhiGenSet_fin_irrel {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A]
    (i : Fin (numColours (pbcgPreord k A))) (h' : i.val < numColours (pbcgPreord k A))
    (γ : Equiv.Perm ↥(colourClass k A i.val)) :
    γ ∈ localPhiGenSet k A ⟨i.val, h'⟩ ↔ γ ∈ localPhiGenSet k A i :=
  Iff.rfl

private lemma singleColourPerm_fin_irrel {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (i : Fin (numColours (pbcgPreord k A))) (h' : i.val < numColours (pbcgPreord k A))
    (γ : Equiv.Perm ↥(colourClass k A i.val)) :
    singleColourPerm hR ⟨i.val, h'⟩ γ = singleColourPerm hR i γ :=
  rfl

/-- **Lemma (`lem:enumeration`, `ColouredAut.tex:168-180`)**: `phiStarFormula k` is an `FPC`
formula `Φ^*(μ, ν, s, t)` such that on every `A ∈ oPBCG_k`, for each colour `i < m` (`μ_i`),
`ν ↦ Φ^*(A, μ_i, ν)` bijectively enumerates `{graph(singleColourPerm γ) | γ ∈ Γ_i}` (and its
restriction to `A_i × A_i` bijectively enumerates `{graph(γ) | γ ∈ Γ_i}`) on the initial segment
`numbTupleVal ν < |Γ_i|`, while `Φ^*(A, μ, ν) = ∅` for `μ ≥ m` or `numbTupleVal ν ≥ |Γ_i|`. -/
theorem lem_enumeration (k : ℕ) :
    IsFPC (phiStarFormula k) ∧
    ∀ (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A] (h : IsOPBCG k A),
      (∀ (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k VarSort.numb)),
        numColours (pbcgPreord k A) ≤ (numbFin μ).val →
        ∀ s t : A, ¬ evalFormula A PredAssign.nil (phiStarFormula k)
          (appendTuple (consTuple μ ν) (consTuple (s := VarSort.elem) s (consTuple (s :=
            VarSort.elem) t nilTuple)))) ∧
      ∀ i : Fin (numColours (pbcgPreord k A)),
        let μ_i : SortVal A VarSort.numb :=
          mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
        let c_i := Nat.card (localPhiGroup k A i)
        (∀ ν : Tuple A (List.replicate k VarSort.numb), c_i ≤ numbTupleVal ν →
          ∀ s t : A, ¬ evalFormula A PredAssign.nil (phiStarFormula k)
            (appendTuple (consTuple μ_i ν) (consTuple (s := VarSort.elem) s (consTuple (s :=
              VarSort.elem) t nilTuple)))) ∧
        ∃ enum : {ν : Tuple A (List.replicate k VarSort.numb) // numbTupleVal ν < c_i} ≃
            ↥(localPhiGroup k A i),
          ∀ (ν : {ν : Tuple A (List.replicate k VarSort.numb) // numbTupleVal ν < c_i}) (s t : A),
            evalFormula A PredAssign.nil (phiStarFormula k)
              (appendTuple (consTuple μ_i ν.1) (consTuple (s := VarSort.elem) s (consTuple (s :=
                VarSort.elem) t nilTuple))) ↔
              singleColourPerm h.isTotalPreord i (enum ν).1 s = t := by
  refine ⟨phiStarFormula_isFPC k, fun A _ _ h ↦ ?_⟩
  classical
  let wk := List.replicate k VarSort.numb
  let w2k := List.replicate (2 * k) VarSort.numb
  let W := List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]
  let m := numColours (pbcgPreord k A)
  let stepF : (Tuple A W → Prop) → Tuple A W → Prop := fun X a ↦
    evalFormula A (PredAssign.cons X PredAssign.nil) (phiStarStepCore k) a
  have hifp_eq : ∀ u : Tuple A W,
      evalFormula A PredAssign.nil (phiStarFormula k) u ↔
        ifpIter stepF (Fintype.card (Tuple A W)) u := fun u ↦ by
    dsimp only [phiStarFormula]; rw [evalFormula_ifp]
    have hts : (fun idx ↦ evalTerm A PredAssign.nil (.var idx) u) = u :=
      funext fun idx ↦ evalTerm_var (sig := pbcgSig k) A PredAssign.nil idx u
    have hG_eq : (fun (X : Tuple A W → Prop) (a : Tuple A W) ↦
        evalFormula A (PredAssign.cons X PredAssign.nil)
          (weakenRightFormula W W (phiStarStepCore k)) (appendTuple a u)) = stepF :=
      funext fun X ↦ funext fun a ↦ propext
        (evalFormula_weakenRightFormula A (PredAssign.cons X PredAssign.nil) W W
          (phiStarStepCore k) a u)
    rw [hts, hG_eq]
  refine ⟨fun μ ν hμ_ge ↦ ?_, fun i ↦ ?_⟩
  · have hiter_out : ∀ (n : ℕ) (ν' : Tuple A wk) (s t : A),
        ¬ ifpIter stepF n (appendTuple (consTuple μ ν') (pairElem s t)) := by
      intro n; induction n with
      | zero => intro _ _ _; simp
      | succ n ih =>
        intro ν' s t; rw [ifpIter_succ]
        rintro (hold | hstep)
        · exact ih ν' s t hold
        · dsimp only [stepF] at hstep
          rw [eval_phiStarStepCore h.isTotalPreord _ μ ν' s t] at hstep
          rcases hstep with ⟨⟨x, hcx⟩, _, _⟩ | ⟨_, qp, hfirst, _⟩
          · have hlt := colourRank_lt_numColours h.isTotalPreord x; omega
          · rw [eval_isFirstNewCayleyPairFormula, eval_isNewCayleyPairFormula] at hfirst
            rcases hfirst.1.1 with ⟨s₀, t₀, hX⟩; exact ih (q1Of qp) s₀ t₀ hX
    intro s t h1
    exact hiter_out _ ν s t ((hifp_eq (appendTuple (consTuple μ ν) (pairElem s t))).mp h1)
  · let μ_i : SortVal A VarSort.numb :=
      mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
    have hμ_i_val : (numbFin μ_i).val = i.val := rfl
    let ftG : Fintype ↥(localPhiGroup k A i) := Fintype.ofFinite _
    let c_i := Nat.card (localPhiGroup k A i)
    have hc_fintype : c_i = @Fintype.card ↥(localPhiGroup k A i) ftG :=
      @Nat.card_eq_fintype_card _ ftG
    have hc_pos : 0 < c_i := Nat.card_pos
    have hc_lt : c_i < (Fintype.card A) ^ k := h.card_local_lt i
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp at hc_lt; omega
    have hc_lt_pow1 : c_i < (Fintype.card A + 1) ^ k :=
      lt_trans hc_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.ne_of_gt hk_pos))
    obtain ⟨x₀, hx₀⟩ := exists_colourRank_eq h.isTotalPreord i.isLt
    have hiter_in : ∀ n : ℕ,
        ∃ f : Fin (min n c_i) → ↥(localPhiGroup k A i),
          Function.Injective f ∧
          (∀ h0 : 0 < min n c_i, f ⟨0, h0⟩ = 1) ∧
          (∀ ν : Tuple A wk, min n c_i ≤ numbTupleVal ν → ∀ s t : A,
            ¬ ifpIter stepF n (appendTuple (consTuple μ_i ν) (pairElem s t))) ∧
          (∀ (j : Fin (min n c_i)) (s t : A),
            ifpIter stepF n (appendTuple (consTuple μ_i (natToNumbTuple A k j.val))
              (pairElem s t)) ↔
              singleColourPerm h.isTotalPreord i (f j).1 s = t) := by
      intro n; induction n with
      | zero =>
        refine ⟨fun j ↦ False.elim (by have := j.isLt; omega),
          fun j ↦ False.elim (by have := j.isLt; omega), fun h0 ↦ by omega,
          fun _ _ _ _ ↦ by simp, fun j ↦ False.elim (by have := j.isLt; omega)⟩
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hmin1 : min 1 c_i = 1 := Nat.min_eq_left hc_pos
          refine ⟨fun _ ↦ 1, fun j₁ j₂ _ ↦ Fin.ext (by omega), fun _ ↦ rfl,
            fun ν hν s t hev ↦ ?_, fun j s t ↦ ?_⟩
          · rw [hmin1] at hν; rw [ifpIter_succ] at hev; simp only [ifpIter_zero, false_or] at hev
            dsimp only [stepF] at hev
            rw [eval_phiStarStepCore h.isTotalPreord _ μ_i ν s t] at hev
            rcases hev with ⟨_, hν0, _⟩ | ⟨_, qp, hfirst, _⟩
            · omega
            · rw [eval_isFirstNewCayleyPairFormula, eval_isNewCayleyPairFormula] at hfirst
              rcases hfirst.1.1 with ⟨_, _, hfalse⟩; exact hfalse
          · have hj0 : j.val = 0 := by omega
            rw [ifpIter_succ]; simp only [ifpIter_zero, false_or]
            dsimp only [stepF]
            rw [eval_phiStarStepCore h.isTotalPreord _ μ_i (natToNumbTuple A k j.val) s t,
              hj0, numbTupleVal_natToNumbTuple (pow_pos (Nat.succ_pos _) k),
              Subgroup.coe_one, singleColourPerm_one_apply]
            refine ⟨?_, fun hst ↦ Or.inl ⟨⟨x₀, hμ_i_val.trans hx₀.symm⟩, rfl, hst⟩⟩
            rintro (⟨_, _, hst⟩ | ⟨_, qp, hfirst, _⟩)
            · exact hst
            · rw [eval_isFirstNewCayleyPairFormula, eval_isNewCayleyPairFormula] at hfirst
              rcases hfirst.1.1 with ⟨_, _, hfalse⟩; exact False.elim hfalse
        · obtain ⟨f, hf_inj, hf0, hemp, hocc⟩ := ih
          let m_n := min n c_i
          have hm_pos : 0 < m_n := lt_min hn_pos hc_pos
          have hm_le_c : m_n ≤ c_i := min_le_right n c_i
          have hm_lt_pow1 : m_n < (Fintype.card A + 1) ^ k := lt_of_le_of_lt hm_le_c hc_lt_pow1
          have hslice_n : ∀ (ρ : Tuple A wk) (hlt : numbTupleVal ρ < m_n) (s t : A),
              ifpIter stepF n (appendTuple (consTuple μ_i ρ) (pairElem s t)) ↔
                singleColourPerm h.isTotalPreord i (f ⟨numbTupleVal ρ, hlt⟩).1 s = t :=
            fun ρ hlt s t ↦ by
              have h1 := hocc ⟨numbTupleVal ρ, hlt⟩ s t
              dsimp only at h1
              rwa [natToNumbTuple_numbTupleVal ρ] at h1
          have hcnt_n : (Finset.univ.filter fun ρ : Tuple A wk ↦
              ∃ a b : A, ifpIter stepF n
                (appendTuple (consTuple μ_i ρ) (pairElem a b))).card = m_n := by
            refine card_filter_numbTupleVal_lt (le_of_lt hm_lt_pow1) _ fun ρ ↦ ?_
            by_cases hlt : numbTupleVal ρ < m_n
            · simp only [hlt, iff_true]
              exact ⟨x₀, singleColourPerm h.isTotalPreord i (f ⟨numbTupleVal ρ, hlt⟩).1 x₀,
                (hslice_n ρ hlt _ _).mpr rfl⟩
            · simp only [hlt, iff_false]; push Not
              exact hemp ρ (Nat.le_of_not_lt hlt)
          by_cases hlt_c : n < c_i
          · have hm_eq_n : m_n = n := Nat.min_eq_left (le_of_lt hlt_c)
            have hmin_succ : min (n + 1) c_i = m_n + 1 := by
              rw [hm_eq_n]; exact Nat.min_eq_left (Nat.succ_le_of_lt hlt_c)
            let U : Set (Equiv.Perm ↥(colourClass k A i.val)) :=
              Set.range fun j : Fin m_n ↦ (f j).1
            have h1_mem_U : (1 : Equiv.Perm ↥(colourClass k A i.val)) ∈ U :=
              ⟨⟨0, hm_pos⟩, congrArg Subtype.val (hf0 hm_pos)⟩
            have hU_sub : U ⊆ (Subgroup.closure (localPhiGenSet k A i) : Set _) := by
              rintro _ ⟨j, rfl⟩; exact (f j).2
            have hex_gen : ∃ γ ∈ localPhiGenSet k A i, ∃ u ∈ U, γ * u ∉ U := by
              by_contra hno; push Not at hno
              have hU_eq := closure_eq_of_one_mem_mul_gen h1_mem_U hU_sub hno
              have hsurj : Function.Surjective f := fun ⟨g, hg⟩ ↦ by
                have hgU : g ∈ U := by rw [hU_eq]; exact hg
                rcases hgU with ⟨j, rfl⟩; exact ⟨j, rfl⟩
              have hcard_eq := @Fintype.card_congr _ _ _ ftG (Equiv.ofBijective f ⟨hf_inj, hsurj⟩)
              rw [Fintype.card_fin, ← hc_fintype] at hcard_eq
              omega
            rcases hex_gen with ⟨γ₀, ⟨q₂_0, hq₂_0⟩, _, ⟨j₀, rfl⟩, hnot_U⟩
            let q₁_0 := natToNumbTuple A k j₀.val
            have hphiExt_q₂_0 : ∀ s t : A,
                evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil) (phiExtFormula k)
                  (appendTuple (consTuple μ_i q₂_0) (pairElem s t)) ↔
                  singleColourPerm h.isTotalPreord i γ₀ s = t :=
              eval_phiExtFormula_of_on_colour (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                h.isTotalPreord μ_i q₂_0 i.isLt γ₀ hq₂_0
            let qp₀ : Tuple A w2k := pairOf q₁_0 q₂_0
            have hnew₀ : evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                (isNewCayleyPairFormula k) (appendTuple qp₀ (consTuple μ_i nilTuple)) := by
              rw [eval_isNewCayleyPairFormula, q1Of_pairOf, q2Of_pairOf]
              refine ⟨⟨x₀, singleColourPerm h.isTotalPreord i (f j₀).1 x₀,
                  (hocc j₀ _ _).mpr rfl⟩,
                ⟨x₀, singleColourPerm h.isTotalPreord i γ₀ x₀, (hphiExt_q₂_0 _ _).mpr rfl⟩,
                fun ρ ↦ ?_⟩
              have hcomp₀ : ∀ s t : A,
                  (∃ z : A, ifpIter stepF n
                      (appendTuple (consTuple μ_i q₁_0) (pairElem s z)) ∧
                    evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                      (phiExtFormula k)
                      (appendTuple (consTuple μ_i q₂_0) (pairElem z t))) ↔
                    singleColourPerm h.isTotalPreord i (γ₀ * (f j₀).1) s = t := fun s t ↦ by
                constructor
                · rintro ⟨z, hz1, hz2⟩
                  rw [← (hphiExt_q₂_0 z t).mp hz2, ← (hocc j₀ s z).mp hz1,
                    singleColourPerm_comp_apply]
                · rintro rfl
                  exact ⟨singleColourPerm h.isTotalPreord i (f j₀).1 s,
                    (hocc j₀ _ _).mpr rfl,
                    (hphiExt_q₂_0 _ _).mpr
                      (singleColourPerm_comp_apply h.isTotalPreord i γ₀ (f j₀).1 s)⟩
              by_cases hρ : numbTupleVal ρ < m_n
              · have hne_g : γ₀ * (f j₀).1 ≠ (f ⟨numbTupleVal ρ, hρ⟩).1 :=
                  fun heq ↦ hnot_U ⟨⟨numbTupleVal ρ, hρ⟩, heq.symm⟩
                have hne_p : singleColourPerm h.isTotalPreord i (γ₀ * (f j₀).1) ≠
                    singleColourPerm h.isTotalPreord i (f ⟨numbTupleVal ρ, hρ⟩).1 :=
                  fun heq ↦ hne_g (singleColourPerm_injective h.isTotalPreord i heq)
                have hex_s : ∃ s : A, singleColourPerm h.isTotalPreord i (γ₀ * (f j₀).1) s ≠
                    singleColourPerm h.isTotalPreord i (f ⟨numbTupleVal ρ, hρ⟩).1 s := by
                  by_contra hall; push Not at hall
                  exact hne_p (Equiv.ext hall)
                rcases hex_s with ⟨s₁, hs₁⟩
                refine ⟨s₁, singleColourPerm h.isTotalPreord i (γ₀ * (f j₀).1) s₁,
                  (hcomp₀ _ _).mpr rfl, ?_⟩
                rw [hslice_n ρ hρ]; exact Ne.symm hs₁
              · exact ⟨x₀, singleColourPerm h.isTotalPreord i (γ₀ * (f j₀).1) x₀,
                  (hcomp₀ _ _).mpr rfl, hemp ρ (Nat.le_of_not_lt hρ) _ _⟩
            let hex_v : ∃ v : ℕ, ∃ qp : Tuple A w2k, numbTupleVal qp = v ∧
                evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                  (isNewCayleyPairFormula k) (appendTuple qp (consTuple μ_i nilTuple)) :=
              ⟨numbTupleVal qp₀, qp₀, rfl, hnew₀⟩
            let qp_min := (Nat.find_spec hex_v).choose
            have hqp_min_val : numbTupleVal qp_min = Nat.find hex_v :=
              (Nat.find_spec hex_v).choose_spec.1
            have hnew_min : evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                (isNewCayleyPairFormula k) (appendTuple qp_min (consTuple μ_i nilTuple)) :=
              (Nat.find_spec hex_v).choose_spec.2
            have hfirst_iff : ∀ qp : Tuple A w2k,
                evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                  (isFirstNewCayleyPairFormula k) (appendTuple qp (consTuple μ_i nilTuple)) ↔
                  qp = qp_min := fun qp ↦ by
              rw [eval_isFirstNewCayleyPairFormula]
              constructor
              · rintro ⟨hnq, hmin_q⟩
                have hge : Nat.find hex_v ≤ numbTupleVal qp :=
                  Nat.find_min' hex_v ⟨qp, rfl, hnq⟩
                have hnot_lt : ¬ (numbTupleVal qp_min < numbTupleVal qp) :=
                  fun hlt ↦ hmin_q qp_min hlt hnew_min
                exact numbTupleVal_injective (by omega)
              · rintro rfl
                refine ⟨hnew_min, fun qp' hlt hnq' ↦ ?_⟩
                rw [hqp_min_val] at hlt
                exact Nat.find_min hex_v hlt ⟨qp', rfl, hnq'⟩
            have hnew_min' := (eval_isNewCayleyPairFormula _ qp_min μ_i).mp hnew_min
            rcases hnew_min' with ⟨⟨s₁, t₁, hq1_ne⟩, ⟨s₂, t₂, hq2_ne⟩, hfresh_min⟩
            have hq1_lt : numbTupleVal (q1Of qp_min) < m_n := by
              by_contra hge
              exact hemp (q1Of qp_min) (Nat.le_of_not_lt hge) s₁ t₁ hq1_ne
            let j₁ : Fin m_n := ⟨numbTupleVal (q1Of qp_min), hq1_lt⟩
            obtain ⟨hμ_m, γ_min, hγ_min_gen, hγ_min_iff⟩ :
                ∃ (hμ_m : (numbFin μ_i).val < m) (γ_min : Equiv.Perm ↥(colourClass k A i.val)),
                  γ_min ∈ localPhiGenSet k A i ∧
                  ∀ s t : A, evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                    (phiExtFormula k)
                    (appendTuple (consTuple μ_i (q2Of qp_min))
                      (pairElem s t)) ↔
                    singleColourPerm h.isTotalPreord i γ_min s = t := by
              rcases eval_phiExtFormula_opbcg (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                h μ_i (q2Of qp_min) with he | ⟨hμ_m, γ_m, hgen_m, hiff_m⟩
              · exact False.elim (he s₂ t₂ hq2_ne)
              · exact ⟨hμ_m, γ_m, hgen_m, fun s t ↦ hiff_m s t⟩
            have hcomp_min : ∀ s t : A,
                (∃ z : A, ifpIter stepF n
                    (appendTuple (consTuple μ_i (q1Of qp_min))
                      (pairElem s z)) ∧
                  evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                    (phiExtFormula k)
                    (appendTuple (consTuple μ_i (q2Of qp_min))
                      (pairElem z t))) ↔
                  singleColourPerm h.isTotalPreord i (γ_min * (f j₁).1) s = t := fun s t ↦ by
              constructor
              · rintro ⟨z, hz1, hz2⟩
                rw [← (hγ_min_iff z t).mp hz2, ← (hslice_n (q1Of qp_min) hq1_lt s z).mp hz1,
                  singleColourPerm_comp_apply]
              · rintro rfl
                exact ⟨singleColourPerm h.isTotalPreord i (f j₁).1 s,
                  (hslice_n (q1Of qp_min) hq1_lt _ _).mpr rfl,
                  (hγ_min_iff _ _).mpr
                    (singleColourPerm_comp_apply h.isTotalPreord i γ_min (f j₁).1 s)⟩
            let g_new : ↥(localPhiGroup k A i) :=
              ⟨γ_min * (f j₁).1, (localPhiGroup k A i).mul_mem
                (Subgroup.subset_closure hγ_min_gen) (f j₁).2⟩
            have hg_new_ne : ∀ j : Fin m_n, g_new ≠ f j := fun j heq ↦ by
              rcases hfresh_min (natToNumbTuple A k j.val) with ⟨s, t, hc, hnx⟩
              rw [hcomp_min, show γ_min * (f j₁).1 = (f j).1 from congrArg Subtype.val heq] at hc
              exact hnx ((hocc j s t).mpr hc)
            let f' : Fin (min (n + 1) c_i) → ↥(localPhiGroup k A i) := fun j ↦
              if hj : j.val < m_n then f ⟨j.val, hj⟩ else g_new
            refine ⟨f', ?_, ?_, ?_, ?_⟩
            · intro a b hab
              by_cases ha : a.val < m_n <;> by_cases hb : b.val < m_n
              · simp only [f', ha, hb, ↓reduceDIte] at hab
                exact Fin.ext (congrArg (fun x ↦ x.val) (hf_inj hab))
              · simp only [f', ha, hb, ↓reduceDIte] at hab
                exact False.elim (hg_new_ne ⟨a.val, ha⟩ hab.symm)
              · simp only [f', ha, hb, ↓reduceDIte] at hab
                exact False.elim (hg_new_ne ⟨b.val, hb⟩ hab)
              · exact Fin.ext (by omega)
            · intro h0; simp only [f', hm_pos, ↓reduceDIte]; exact hf0 hm_pos
            · intro ν hν s t hev
              rw [hmin_succ] at hν; rw [ifpIter_succ] at hev
              rcases hev with hold | hstep
              · exact hemp ν (by omega) s t hold
              · dsimp only [stepF] at hstep
                rw [eval_phiStarStepCore h.isTotalPreord _ μ_i ν s t, hcnt_n] at hstep
                rcases hstep with ⟨_, h0, _⟩ | ⟨hm_eq, _⟩ <;> omega
            · intro j s t
              have hj_lt_pow1 : j.val < (Fintype.card A + 1) ^ k := by
                have := j.isLt.trans_eq hmin_succ; omega
              have hval_j : numbTupleVal (natToNumbTuple A k j.val) = j.val :=
                numbTupleVal_natToNumbTuple hj_lt_pow1
              rw [ifpIter_succ]; dsimp only [stepF]
              rw [eval_phiStarStepCore h.isTotalPreord _ μ_i (natToNumbTuple A k j.val) s t,
                hcnt_n, hval_j]
              by_cases hj : j.val < m_n
              · simp only [f', hj, ↓reduceDIte]
                rw [hocc ⟨j.val, hj⟩ s t]
                refine ⟨?_, Or.inl⟩
                rintro (h1 | ⟨_, hj0, rfl⟩ | ⟨hjeq, _⟩)
                · exact h1
                · have h0_eq : (⟨j.val, hj⟩ : Fin m_n) = ⟨0, hm_pos⟩ := Fin.ext hj0
                  rw [h0_eq, show (f ⟨0, hm_pos⟩).1 = 1 from congrArg Subtype.val (hf0 hm_pos),
                    singleColourPerm_one_apply]
                · omega
              · have hjeq : j.val = m_n := by have := j.isLt.trans_eq hmin_succ; omega
                simp only [f', hj, ↓reduceDIte]
                have hnot_old : ¬ ifpIter stepF n (appendTuple
                    (consTuple μ_i (natToNumbTuple A k j.val))
                    (pairElem s t)) :=
                      hemp _ (by omega) s t
                refine ⟨?_, fun hgn ↦ Or.inr (Or.inr ⟨hjeq, qp_min, (hfirst_iff qp_min).mpr rfl,
                  (hcomp_min s t).mpr hgn⟩)⟩
                rintro (hold | ⟨_, hj0, _⟩ | ⟨_, qp, hqp_f, hcomp_qp⟩)
                · exact False.elim (hnot_old hold)
                · omega
                · rw [hfirst_iff] at hqp_f; subst hqp_f; exact (hcomp_min s t).mp hcomp_qp
          · have hc_le_n : c_i ≤ n := Nat.le_of_not_lt hlt_c
            have hm_eq_c : m_n = c_i := Nat.min_eq_right hc_le_n
            have hmin_succ : min (n + 1) c_i = c_i := Nat.min_eq_right (Nat.le_succ_of_le hc_le_n)
            have hf_surj : Function.Surjective f :=
              ((@Fintype.bijective_iff_injective_and_card _ _ _ ftG f).mpr
                ⟨hf_inj, (Fintype.card_fin m_n).trans (hm_eq_c.trans hc_fintype)⟩).2
            have hno_new : ∀ qp : Tuple A w2k,
                ¬ evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                    (isNewCayleyPairFormula k) (appendTuple qp (consTuple μ_i nilTuple)) := by
              intro qp hnq
              rw [eval_isNewCayleyPairFormula] at hnq
              rcases hnq with ⟨⟨s₁, t₁, hq1_ne⟩, ⟨s₂, t₂, hq2_ne⟩, hfresh⟩
              have hq1_lt : numbTupleVal (q1Of qp) < m_n := by
                by_contra hge; exact hemp (q1Of qp) (Nat.le_of_not_lt hge) s₁ t₁ hq1_ne
              rcases eval_phiExtFormula_opbcg (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                h μ_i (q2Of qp) with he | ⟨hμ_q, γ_q, hgen_q, hiff_q⟩
              · exact he s₂ t₂ hq2_ne
              · let γ_q' : Equiv.Perm ↥(colourClass k A i.val) := γ_q
                have hgen_q' : γ_q' ∈ localPhiGenSet k A i := hgen_q
                have hiff_q' : ∀ s t : A,
                    evalFormula A (PredAssign.cons (ifpIter stepF n) PredAssign.nil)
                      (phiExtFormula k)
                      (appendTuple (consTuple μ_i (q2Of qp)) (pairElem s t)) ↔
                      singleColourPerm h.isTotalPreord i γ_q' s = t := fun s t ↦ hiff_q s t
                let g_prod : ↥(localPhiGroup k A i) :=
                  ⟨γ_q' * (f ⟨numbTupleVal (q1Of qp), hq1_lt⟩).1,
                    (localPhiGroup k A i).mul_mem (Subgroup.subset_closure hgen_q')
                      (f ⟨numbTupleVal (q1Of qp), hq1_lt⟩).2⟩
                obtain ⟨j₂, hj₂⟩ := hf_surj g_prod
                rcases hfresh (natToNumbTuple A k j₂.val) with ⟨s, t, ⟨z, hz1, hz2⟩, hnx⟩
                have hst : singleColourPerm h.isTotalPreord i (f j₂).1 s = t := by
                  rw [show (f j₂).1 = g_prod.1 from congrArg Subtype.val hj₂,
                    ← singleColourPerm_comp_apply,
                    (hslice_n (q1Of qp) hq1_lt s z).mp hz1, (hiff_q' z t).mp hz2]
                exact hnx ((hocc j₂ s t).mpr hst)
            have hstep_imp : ∀ (ν : Tuple A wk) (s t : A),
                stepF (ifpIter stepF n) (appendTuple (consTuple μ_i ν) (pairElem s t)) →
                ifpIter stepF n (appendTuple (consTuple μ_i ν) (pairElem s t)) := by
              intro ν s t hst
              dsimp only [stepF] at hst
              rw [eval_phiStarStepCore h.isTotalPreord _ μ_i ν s t] at hst
              rcases hst with ⟨_, hν0, rfl⟩ | ⟨_, qp, hfirst, _⟩
              · have hν_eq : ν = natToNumbTuple A k 0 :=
                  (hν0 ▸ natToNumbTuple_numbTupleVal ν).symm
                rw [hν_eq]
                exact (hocc ⟨0, hm_pos⟩ s s).mpr (by
                  rw [show (f ⟨0, hm_pos⟩).1 = 1 from congrArg Subtype.val (hf0 hm_pos),
                    singleColourPerm_one_apply])
              · rw [eval_isFirstNewCayleyPairFormula] at hfirst
                exact False.elim (hno_new qp hfirst.1)
            let f' : Fin (min (n + 1) c_i) → ↥(localPhiGroup k A i) :=
              fun j ↦ f ⟨j.val, by omega⟩
            refine ⟨f', fun a b hab ↦ Fin.ext (congrArg (fun x ↦ x.val) (hf_inj hab)),
              fun _ ↦ hf0 hm_pos, fun ν hν s t hev ↦ ?_, fun j s t ↦ ?_⟩
            · rw [ifpIter_succ] at hev
              exact hemp ν (by omega) s t (hev.elim id (hstep_imp ν s t))
            · rw [ifpIter_succ]
              exact ⟨fun hev ↦ (hocc ⟨j.val, by omega⟩ s t).mp (hev.elim id (hstep_imp _ s t)),
                fun h1 ↦ Or.inl ((hocc ⟨j.val, by omega⟩ s t).mpr h1)⟩
    have hc_le_W : c_i ≤ Fintype.card (Tuple A W) := by
      have hcW := Fintype.card_congr
        (tupleAppendEquiv A (List.replicate (k + 1) VarSort.numb) [VarSort.elem, VarSort.elem])
      rw [Fintype.card_prod, card_tuple_replicate_numb] at hcW
      have hpos_ee : 0 < Fintype.card (Tuple A [VarSort.elem, VarSort.elem]) :=
        @Fintype.card_pos _ _ ⟨pairElem x₀ x₀⟩
      have hpow_le : (Fintype.card A + 1) ^ k ≤ (Fintype.card A + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k)
      have hle_W : (Fintype.card A + 1) ^ (k + 1) ≤ Fintype.card (Tuple A W) := by
        dsimp only [W]; rw [hcW]; exact Nat.le_mul_of_pos_right _ hpos_ee
      omega
    obtain ⟨f, hf_inj, _, hemp, hocc⟩ := hiter_in (Fintype.card (Tuple A W))
    have hmin_W : min (Fintype.card (Tuple A W)) c_i = c_i := Nat.min_eq_right hc_le_W
    let f_c : Fin c_i → ↥(localPhiGroup k A i) := fun j ↦ f ⟨j.val, hmin_W.symm ▸ j.isLt⟩
    have hfc_bij : Function.Bijective f_c :=
      (@Fintype.bijective_iff_injective_and_card _ _ _ ftG f_c).mpr
        ⟨fun a b hab ↦ Fin.ext (congrArg (fun x ↦ x.val) (hf_inj hab)),
         (Fintype.card_fin c_i).trans hc_fintype⟩
    let valEquiv : {ν : Tuple A wk // numbTupleVal ν < c_i} ≃ Fin c_i :=
      { toFun := fun ν ↦ ⟨numbTupleVal ν.1, ν.2⟩
        invFun := fun j ↦ ⟨natToNumbTuple A k j.val, by
          rw [numbTupleVal_natToNumbTuple (lt_trans j.isLt hc_lt_pow1)]; exact j.isLt⟩
        left_inv := fun ν ↦ Subtype.ext (natToNumbTuple_numbTupleVal ν.1)
        right_inv := fun j ↦ Fin.ext (numbTupleVal_natToNumbTuple (lt_trans j.isLt hc_lt_pow1)) }
    refine ⟨fun ν hν s t h1 ↦
        hemp ν (hmin_W.symm ▸ hν) s t
          ((hifp_eq (appendTuple (consTuple μ_i ν) (pairElem s t))).mp h1),
      valEquiv.trans (Equiv.ofBijective f_c hfc_bij),
      fun ν s t ↦ (hifp_eq (appendTuple (consTuple μ_i ν.1) (pairElem s t))).trans
        ((natToNumbTuple_numbTupleVal ν.1) ▸ hocc ⟨numbTupleVal ν.1, hmin_W.symm ▸ ν.2⟩ s t)⟩

end Enumeration

end Papers.arxiv_2609_00499
