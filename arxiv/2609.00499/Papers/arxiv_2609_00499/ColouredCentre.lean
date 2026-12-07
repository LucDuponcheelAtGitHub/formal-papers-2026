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

public import Papers.arxiv_2609_00499.ColouredAut

/-!
# Local Centres and `FPC` Definability of `Aut(A)` on `oPBCG_k` (§5.2–5.3)

Formalizes the `FPC` ordered generating set for the direct product of local centres
(`zetaFormula`, `corol_centre_ordered`), the reduction to abelian local groups
(`prop_wlog_abelian`), Babai's colour-pair accessibility witness (`pbcgMemFormula`,
`pbcg_witnessesAccessibility`), and the main `FPC` automorphism-group definability theorem on
`oPBCG_k` (`thm_pbcg`) from Section 5.2–5.3 (`ColouredAut.tex:182-236`) of Anatole Dahan,
*Subgroup Accessibility in Group Order Logic* (`arXiv:2609.00499`).
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Domain-Tuple Permutation Transport (`A ≃ Tuple A [.elem]`) -/

/-- Canonical bijection between 1-tuples `Tuple A [.elem]` and domain elements `A`. -/
def elemSingleEquiv (A : Type u) [Fintype A] : Tuple A [VarSort.elem] ≃ A where
  toFun x := x ⟨0, by decide⟩
  invFun a := consTuple (s := VarSort.elem) a nilTuple
  left_inv x := by ext ⟨j, hj⟩; match j with | 0 => rfl
  right_inv _ := rfl

/-- Canonical group isomorphism `Equiv.Perm A ≃* Equiv.Perm (Tuple A [.elem])` induced by
`elemSingleEquiv`. -/
def elemSinglePermEquiv (A : Type u) [Fintype A] :
    Equiv.Perm A ≃* Equiv.Perm (Tuple A [VarSort.elem]) where
  toFun σ := mapTupleHom [VarSort.elem] A σ
  invFun τ := (elemSingleEquiv A).symm.trans (τ.trans (elemSingleEquiv A))
  left_inv _ := Equiv.ext fun _ ↦ rfl
  right_inv τ := Equiv.ext fun x ↦ by
    ext ⟨j, hj⟩; match j with
    | 0 =>
      exact congrArg (fun u : Tuple A [VarSort.elem] ↦ (τ u) ⟨0, hj⟩)
        ((elemSingleEquiv A).left_inv x)
  map_mul' σ₁ σ₂ := (mapTupleHom [VarSort.elem] A).map_mul σ₁ σ₂

/-- Action of `elemSinglePermEquiv A σ` on a singleton domain tuple `consTuple a nilTuple`. -/
lemma elemSinglePermEquiv_apply {A : Type u} [Fintype A] (σ : Equiv.Perm A) (a : A) :
    elemSinglePermEquiv A σ (consTuple (s := VarSort.elem) a nilTuple) = consTuple (s :=
      VarSort.elem) (σ a) nilTuple := by
  ext ⟨j, hj⟩; match j with | 0 => rfl

/-- Automorphism group `Aut(A)` transported to `Subgroup (Equiv.Perm (Tuple A [.elem]))` to match
the tuple-typed interface of `DefinesOrderedGenSet` (`wt = [.elem]`). -/
def autTupleSubgroup (sig : TypedRelSig.{v}) (A : Type u) [Fintype A] [TypedStructure sig A] :
    Subgroup (Equiv.Perm (Tuple A [VarSort.elem])) :=
  (autSubgroup sig A).map (elemSinglePermEquiv A).toMonoidHom

/-- Unfolding equation for `autTupleSubgroup`. -/
lemma autTupleSubgroup_eq (sig : TypedRelSig.{v}) (A : Type u) [Fintype A] [TypedStructure sig A] :
    autTupleSubgroup sig A = (autSubgroup sig A).map (elemSinglePermEquiv A).toMonoidHom := by rfl

/-! ### `FPC` Ordered Generating Set for Local Centres (`corol:centre_ordered`) -/

section CentreOrdered

private def phiStarAt {k : ℕ} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    FPOrdFormula (pbcgSig k) [] Γ :=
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
    (pairIdx_sort (pairIdx_sort hp_head hp_ν) hp_st) (phiStarFormula k)

private lemma phiStarAt_isFPC {k : ℕ} {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem) :
    IsFPC (phiStarAt (k := k) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) :=
  mapVarFormula_isFPC _ _ (phiStarFormula_isFPC k)

private lemma eval_phiStarAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    {Γ : List VarSort}
    (i_μ : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb)
    (p_ν : Fin (List.replicate k VarSort.numb).length → Fin Γ.length)
    (hp_ν : ∀ j, Γ[p_ν j] = (List.replicate k VarSort.numb)[j])
    (i_s i_t : Fin Γ.length) (h_s : Γ[i_s] = VarSort.elem) (h_t : Γ[i_t] = VarSort.elem)
    (v : Tuple A Γ) (μ : SortVal A VarSort.numb) (ν : Tuple A (List.replicate k VarSort.numb))
      (s t : A)
    (hμv : HEq (v i_μ) μ) (hνv : ∀ j, HEq (v (p_ν j)) (ν j))
    (hsv : HEq (v i_s) s) (htv : HEq (v i_t) t) :
    evalFormula A PredAssign.nil (phiStarAt (k := k) i_μ h_μ p_ν hp_ν i_s i_t h_s h_t) v ↔
      evalFormula A PredAssign.nil (phiStarFormula k)
        (appendTuple (consTuple μ ν) (consTuple (s := VarSort.elem) s (consTuple (s :=
          VarSort.elem) t nilTuple))) := by
  have hcons : appendTuple (consTuple μ nilTuple) ν = consTuple μ ν := by
    ext ⟨j, _⟩; cases j <;> rfl
  rw [← hcons]
  exact evalFormula_mapVarFormula_heq (sig := pbcgSig k) A PredAssign.nil _ _ _ v
    (pairIdx_heq _ _ v (appendTuple (consTuple μ nilTuple) ν)
      (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))
      (pairIdx_heq _ _ v (consTuple μ nilTuple) ν (fun ⟨0, _⟩ ↦ hμv) hνv)
      (fun ⟨j, _⟩ ↦ by match j with | 0 => exact hsv | 1 => exact htv))
    (phiStarFormula k)

private lemma zeta3_sort_numb {k m : ℕ} (hm1 : 3 ≤ m) (hm2 : m < 3 + k + (k + 1))
    (h : m < ([VarSort.elem, VarSort.elem, VarSort.elem] ++
      (List.replicate k VarSort.numb ++
        (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))).length) :
    ([VarSort.elem, VarSort.elem, VarSort.elem] ++
      (List.replicate k VarSort.numb ++
        (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])))[m]'h =
      VarSort.numb := by
  have h1 : m - 3 < (List.replicate k VarSort.numb ++
      (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem])).length :=
    lt_len (by omega)
  refine (@getElem_append_eq_right VarSort [VarSort.elem, VarSort.elem, VarSort.elem] _
    m (m - 3) h h1 (by dsimp; omega)).trans ?_
  by_cases hlt : m - 3 < k
  · exact (@getElem_append_eq_left VarSort (List.replicate k VarSort.numb) _ (m - 3) h1
      (lt_len hlt)).trans (List.getElem_replicate _)
  · have h2 : m - 3 - k <
        (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]).length :=
      lt_len (by omega)
    have h3 : m - 3 - k < (List.replicate (k + 1) VarSort.numb).length := lt_len (by omega)
    exact (@getElem_append_eq_right VarSort (List.replicate k VarSort.numb) _
      (m - 3) (m - 3 - k) h1 h2 (by rw [List.length_replicate]; omega)).trans
      ((@getElem_append_eq_left VarSort (List.replicate (k + 1) VarSort.numb)
        [VarSort.elem, VarSort.elem] (m - 3 - k) h2 h3).trans (List.getElem_replicate _))

private def zetaComp1F (k : ℕ) :
    FPOrdFormula (pbcgSig k) []
      ([VarSort.elem, VarSort.elem] ++ (List.replicate k VarSort.numb ++
        (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))) :=
  .ex VarSort.elem (.and
    (phiStarAt (k := k) ⟨3 + k, lt_len (by omega)⟩
      (zeta3_sort_numb (by dsimp; omega) (by dsimp; omega) _)
      (repIdx 3 (le_len (by omega)))
      (repSort fun j ↦ zeta3_sort_numb (by omega) (by have := j.isLt; omega) _)
      ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl)
    (phiStarAt (k := k) ⟨3 + k, lt_len (by omega)⟩
      (zeta3_sort_numb (by dsimp; omega) (by dsimp; omega) _)
      (repIdx (4 + k) (le_len (by omega)))
      (repSort fun j ↦ zeta3_sort_numb (by omega) (by have := j.isLt; omega) _)
      ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl))

private def zetaComp2F (k : ℕ) :
    FPOrdFormula (pbcgSig k) []
      ([VarSort.elem, VarSort.elem] ++ (List.replicate k VarSort.numb ++
        (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]))) :=
  .ex VarSort.elem (.and
    (phiStarAt (k := k) ⟨3 + k, lt_len (by omega)⟩
      (zeta3_sort_numb (by dsimp; omega) (by dsimp; omega) _)
      (repIdx (4 + k) (le_len (by omega)))
      (repSort fun j ↦ zeta3_sort_numb (by omega) (by have := j.isLt; omega) _)
      ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl)
    (phiStarAt (k := k) ⟨3 + k, lt_len (by omega)⟩
      (zeta3_sort_numb (by dsimp; omega) (by dsimp; omega) _)
      (repIdx 3 (le_len (by omega)))
      (repSort fun j ↦ zeta3_sort_numb (by omega) (by have := j.isLt; omega) _)
      ⟨0, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl))

/-- `FPC` formula `ζ(μ, ν, s, t)` enumerating the local centres `Z(Γ_i)` and defining an ordered
generating set for `Z(A) = ∏_{i < m} Z(Γ_i)` (`corol:centre_ordered`, `ColouredAut.tex:182-192`). -/
def zetaFormula (k : ℕ) :
    FPOrdFormula (pbcgSig k) [] (List.replicate (k +
      1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
  .and (phiStarFormula k)
    (allTuple (List.replicate k VarSort.numb)
      (.all VarSort.elem (.all VarSort.elem (iffFormula (zetaComp1F k) (zetaComp2F k)))))

/-- `zetaFormula k` belongs to the fragment `FPC`. -/
lemma zetaFormula_isFPC (k : ℕ) : IsFPC (zetaFormula k) :=
  and_isFPC (phiStarFormula_isFPC k) (allTuple_isFPC (all_isFPC (all_isFPC (iffFormula_isFPC
    (ex_isFPC (and_isFPC (phiStarAt_isFPC _ _ _ _ _ _ _ _) (phiStarAt_isFPC _ _ _ _ _ _ _ _)))
    (ex_isFPC (and_isFPC (phiStarAt_isFPC _ _ _ _ _ _ _ _) (phiStarAt_isFPC _ _ _ _ _ _ _ _)))))))

private lemma closure_singleColourPerm_eq_prodLocalSubgroup {k : ℕ} {A : Type u} [Fintype A]
    [TypedStructure (pbcgSig k) A] (hR : IsTotalPreorder (pbcgPreord k A))
    (Γ : ∀ i : Fin (numColours (pbcgPreord k A)), Subgroup (Equiv.Perm ↥(colourClass k A i.val))) :
    Subgroup.closure {σ : Equiv.Perm A |
      ∃ (i : Fin (numColours (pbcgPreord k A))) (γ : Equiv.Perm ↥(colourClass k A i.val)),
        γ ∈ Γ i ∧ singleColourPerm hR i γ = σ} = prodLocalSubgroup hR Γ := by
  classical
  let m := numColours (pbcgPreord k A)
  let S : Set (Equiv.Perm A) :=
    {σ | ∃ (i : Fin m) (γ : Equiv.Perm ↥(colourClass k A i.val)),
      γ ∈ Γ i ∧ singleColourPerm hR i γ = σ}
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, γ, hγ, rfl⟩
    have hc : ∀ x : A,
        colourRank (pbcgPreord k A) (singleColourPerm hR i γ x) = colourRank (pbcgPreord k A) x :=
      fun x ↦ by
        by_cases hx : x ∈ colourClass k A i.val
        · rw [singleColourPerm_apply_same hR i γ ⟨x, hx⟩]
          exact (γ ⟨x, hx⟩).2.trans hx.symm
        · rw [singleColourPerm_apply_ne hR i γ hx]
    rw [SetLike.mem_coe, mem_prodLocalSubgroup_iff]
    refine ⟨hc, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have heq : restrictColourPerm (singleColourPerm hR j γ) hc j = γ := by
        ext x
        exact singleColourPerm_apply_same hR j γ x
      rwa [heq]
    · have heq : restrictColourPerm (singleColourPerm hR i γ) hc j = 1 := by
        ext x
        have hx_not : x.val ∉ colourClass k A i.val := fun hxi ↦
          hji (Fin.ext (x.2.symm.trans hxi))
        exact singleColourPerm_apply_ne hR i γ hx_not
      rw [heq]; exact (Γ j).one_mem
  · intro σ hσ
    rcases (mem_prodLocalSubgroup_iff hR Γ σ).mp hσ with ⟨hσ_c, hσ_mem⟩
    rw [← prodLocalPerm_restrictColourPerm hR σ hσ_c]
    let g : ∀ i : Fin m, Equiv.Perm ↥(colourClass k A i.val) :=
      fun i ↦ restrictColourPerm σ hσ_c i
    have hfin : ∀ F : Finset (Fin m),
        prodLocalPerm hR (fun i ↦ if i ∈ F then g i else 1) ∈ Subgroup.closure S := by
      intro F
      refine Finset.induction_on F ?_ ?_
      · simp only [Finset.notMem_empty, ↓reduceIte]
        change prodLocalPerm hR 1 ∈ Subgroup.closure S
        rw [map_one]
        exact (Subgroup.closure S).one_mem
      · intro i₀ F hi₀ ih
        have hmul_eq : singleColourPerm hR i₀ (g i₀) *
            prodLocalPerm hR (fun i ↦ if i ∈ F then g i else 1) =
            prodLocalPerm hR (fun i ↦ if i ∈ insert i₀ F then g i else 1) := by
          ext x
          dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases hx : x ∈ colourClass k A i₀.val
          · have hF_fix : prodLocalPerm hR (fun i ↦ if i ∈ F then g i else 1) x = x := by
              rw [prodLocalPerm_apply hR _ i₀ ⟨x, hx⟩]
              simp [hi₀]
            rw [hF_fix, singleColourPerm_apply_same hR i₀ (g i₀) ⟨x, hx⟩,
              prodLocalPerm_apply hR _ i₀ ⟨x, hx⟩]
            simp
          · let y := prodLocalPerm hR (fun i ↦ if i ∈ F then g i else 1) x
            have hy_c : colourRank (pbcgPreord k A) y = colourRank (pbcgPreord k A) x :=
              colourRank_prodLocalPerm hR _ x
            have hy_not : y ∉ colourClass k A i₀.val := fun hy ↦ hx (hy_c.symm.trans hy)
            rw [singleColourPerm_apply_ne hR i₀ (g i₀) hy_not]
            dsimp only [y]
            rw [prodLocalPerm_apply_at hR, prodLocalPerm_apply_at hR]
            have hne : (⟨colourRank (pbcgPreord k A) x,
                colourRank_lt_numColours hR x⟩ : Fin m) ≠ i₀ := fun heq ↦ hx (congrArg Fin.val heq)
            simp [hne]
        rw [← hmul_eq]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i₀, g i₀, hσ_mem i₀, rfl⟩) ih
    simpa using hfin Finset.univ

/-- **Corollary (`corol:centre_ordered`, `ColouredAut.tex:182-192`)**: `zetaFormula k` is an `FPC`
formula defining an ordered generating set for `Z(A) = ∏_{i < m} Z(Γ_i)` on `oPBCG_k`. -/
theorem corol_centre_ordered (k : ℕ) :
    IsFPC (zetaFormula k) ∧
    (∀ (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A] (h : IsOPBCG k A),
      groupSpan (wp := List.replicate (k + 1) VarSort.numb) (wt := [VarSort.elem])
        (evalFormula A PredAssign.nil (zetaFormula k)) =
        (pbcgCentreGroup h.isTotalPreord).map (elemSinglePermEquiv A).toMonoidHom) ∧
    DefinesOrderedGenSet fpcLogic.{u, 0} (IsOPBCG k) [VarSort.elem]
      (fun A _ _ ↦ by
        classical
        exact if h : IsOPBCG k A then
          (pbcgCentreGroup h.isTotalPreord).map (elemSinglePermEquiv A).toMonoidHom
        else ⊥) := by
  have hmain : ∀ (A : Type u) [Fintype A] [TypedStructure (pbcgSig k) A] (h : IsOPBCG k A),
      groupSpan (wp := List.replicate (k + 1) VarSort.numb) (wt := [VarSort.elem])
        (evalFormula A PredAssign.nil (zetaFormula k)) =
        (pbcgCentreGroup h.isTotalPreord).map (elemSinglePermEquiv A).toMonoidHom := by
    intro A _ _ h
    by_cases hA : Nonempty A
    · classical
      obtain ⟨a₀⟩ := hA
      obtain ⟨hout, hin⟩ := (lem_enumeration k).2 A h
      let wk := List.replicate k VarSort.numb
      let m := numColours (pbcgPreord k A)
      let enumOf (i : Fin m) := (hin i).2.choose
      have henumOf : ∀ (i : Fin m)
          (ν : {ν : Tuple A wk // numbTupleVal ν < Nat.card (localPhiGroup k A i)}) (s t : A),
          evalFormula A PredAssign.nil (phiStarFormula k)
            (appendTuple
              (consTuple (mkNumb ⟨i.val, lt_of_lt_of_le i.isLt
                ((numColours_le_card _).trans (Nat.le_succ _))⟩) ν.1)
              (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))) ↔
            singleColourPerm h.isTotalPreord i (enumOf i ν).1 s = t :=
        fun i ↦ (hin i).2.choose_spec
      have hzeta_in : ∀ (i : Fin m)
          (ν : {ν : Tuple A wk // numbTupleVal ν < Nat.card (localPhiGroup k A i)}) (s t : A),
          evalFormula A PredAssign.nil (zetaFormula k)
            (appendTuple
              (consTuple (mkNumb ⟨i.val, lt_of_lt_of_le i.isLt
                ((numColours_le_card _).trans (Nat.le_succ _))⟩) ν.1)
              (consTuple (s := VarSort.elem) s (consTuple (s := VarSort.elem) t nilTuple))) ↔
            (enumOf i ν).1 ∈ subgroupCentre (localPhiGroup k A i) ∧
              singleColourPerm h.isTotalPreord i (enumOf i ν).1 s = t := by
        intro i ν s t
        let μ_i : SortVal A VarSort.numb :=
          mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
        let γ := enumOf i ν
        let v₀ : Tuple A (List.replicate (k + 1) VarSort.numb ++ [VarSort.elem, VarSort.elem]) :=
          appendTuple (consTuple μ_i ν.1) (consTuple (s := VarSort.elem) s (consTuple (s :=
            VarSort.elem) t nilTuple))
        have hcomm_iff :
            evalFormula A PredAssign.nil
              (allTuple wk
                (.all VarSort.elem (.all VarSort.elem
                  (iffFormula (zetaComp1F k) (zetaComp2F k))))) v₀ ↔
              γ.1 ∈ subgroupCentre (localPhiGroup k A i) := by
          rw [evalFormula_allTuple, mem_subgroupCentre_iff]
          simp only [γ.2, true_and]
          have hbody : ∀ ρ : Tuple A wk,
              evalFormula A PredAssign.nil
                (.all VarSort.elem (.all VarSort.elem (iffFormula (zetaComp1F k) (zetaComp2F k))))
                (appendTuple (w₁ := wk) ρ v₀) ↔
                (∀ hρ : numbTupleVal ρ < Nat.card (localPhiGroup k A i),
                  (enumOf i ⟨ρ, hρ⟩).1 * γ.1 = γ.1 * (enumOf i ⟨ρ, hρ⟩).1) := fun ρ ↦ by
            rw [evalFormula_all]; simp only [evalFormula_all, evalFormula_iff]
            have hcomp : ∀ (x y : A),
                (evalFormula A PredAssign.nil (zetaComp1F k)
                  (consTuple (s := VarSort.elem) y (consTuple (s :=
                    VarSort.elem) x (appendTuple (w₁ := wk) ρ v₀))) ↔
                  ∃ z : A, evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ρ) (consTuple (s :=
                        VarSort.elem) x (consTuple (s :=
                        VarSort.elem) z nilTuple))) ∧
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ν.1) (consTuple (s :=
                        VarSort.elem) z (consTuple (s :=
                        VarSort.elem) y nilTuple)))) ∧
                (evalFormula A PredAssign.nil (zetaComp2F k)
                  (consTuple (s := VarSort.elem) y (consTuple (s :=
                    VarSort.elem) x (appendTuple (w₁ := wk) ρ v₀))) ↔
                  ∃ z : A, evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ν.1) (consTuple (s :=
                        VarSort.elem) x (consTuple (s :=
                        VarSort.elem) z nilTuple))) ∧
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ρ) (consTuple (s :=
                        VarSort.elem) z (consTuple (s :=
                        VarSort.elem) y nilTuple)))) := by
              intro x y
              let u₂ := consTuple (s := VarSort.elem) y (consTuple (s :=
                VarSort.elem) x (appendTuple (w₁ := wk) ρ v₀))
              have hμ_u : ∀ z : A, HEq (consTuple (s :=
                VarSort.elem) z u₂ ⟨3 + k, lt_len (by omega)⟩) μ_i :=
                fun z ↦
                  (tuple_get_heq (consTuple (s := VarSort.elem) z u₂)
                    (j := ⟨k + 3, lt_len (by omega)⟩) (Nat.add_comm 3 k)).trans
                    ((appendTuple_get_right_heq ρ v₀ (j := ⟨0, lt_len (by omega)⟩)
                      (eq_len_add (l := wk) rfl)).trans
                      (appendTuple_get_left_heq (consTuple μ_i ν.1) _ (j := ⟨0, by simp⟩) rfl))
              have hρ_u : ∀ (z : A) (j : Fin wk.length),
                  HEq (consTuple (s := VarSort.elem) z u₂
                    ⟨3 + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (ρ j) :=
                fun z j ↦
                  (tuple_get_heq (consTuple (s := VarSort.elem) z u₂)
                    (j := ⟨j.val + 3, lt_len (by have := fin_lt_len j; omega)⟩)
                    (Nat.add_comm 3 j.val)).trans
                    (appendTuple_get_left_heq ρ v₀ rfl)
              have hν_u : ∀ (z : A) (j : Fin wk.length),
                  HEq (consTuple (s := VarSort.elem) z u₂
                    ⟨4 + k + j.val, lt_len (by have := fin_lt_len j; omega)⟩) (ν.1 j) :=
                fun z j ↦
                  (tuple_get_heq (consTuple (s := VarSort.elem) z u₂)
                    (j := ⟨(k + (j.val + 1)) + 3, lt_len (by have := fin_lt_len j; omega)⟩)
                    (by dsimp; omega)).trans
                    ((appendTuple_get_right_heq ρ v₀
                      (j := ⟨j.val + 1, lt_len (by have := fin_lt_len j; omega)⟩)
                      (eq_len_add (l := wk) rfl)).trans
                      (appendTuple_get_left_heq (consTuple μ_i ν.1) _
                        (j := ⟨j.val + 1, lt_len (by have := fin_lt_len j; omega)⟩) rfl))
              constructor
              · rw [zetaComp1F, evalFormula_ex]; refine exists_congr fun z ↦ ?_
                rw [evalFormula_and]
                exact and_congr
                  (eval_phiStarAt (k := k) _ _ _ _ _ _ _ _
                    (consTuple (s := VarSort.elem) z u₂) μ_i ρ x z
                    (hμ_u z) (hρ_u z) HEq.rfl HEq.rfl)
                  (eval_phiStarAt (k := k) _ _ _ _ _ _ _ _
                    (consTuple (s := VarSort.elem) z u₂) μ_i ν.1 z y
                    (hμ_u z) (hν_u z) HEq.rfl HEq.rfl)
              · rw [zetaComp2F, evalFormula_ex]; refine exists_congr fun z ↦ ?_
                rw [evalFormula_and]
                exact and_congr
                  (eval_phiStarAt (k := k) _ _ _ _ _ _ _ _
                    (consTuple (s := VarSort.elem) z u₂) μ_i ν.1 x z
                    (hμ_u z) (hν_u z) HEq.rfl HEq.rfl)
                  (eval_phiStarAt (k := k) _ _ _ _ _ _ _ _
                    (consTuple (s := VarSort.elem) z u₂) μ_i ρ z y
                    (hμ_u z) (hρ_u z) HEq.rfl HEq.rfl)
            by_cases hρ : numbTupleVal ρ < Nat.card (localPhiGroup k A i)
            · simp only [hρ, forall_true_left]
              constructor
              · intro hall
                apply singleColourPerm_injective h.isTotalPreord i
                ext x
                have hxy := hall x
                  (singleColourPerm h.isTotalPreord i ((enumOf i ⟨ρ, hρ⟩).1 * γ.1) x)
                rw [(hcomp _ _).1, (hcomp _ _).2] at hxy
                have hrhs : ∃ z : A,
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ν.1) (consTuple (s :=
                        VarSort.elem) x (consTuple (s :=
                        VarSort.elem) z nilTuple))) ∧
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ρ) (consTuple (s := VarSort.elem) z
                        (consTuple (s := VarSort.elem) (singleColourPerm h.isTotalPreord i
                          ((enumOf i ⟨ρ, hρ⟩).1 * γ.1) x) nilTuple))) :=
                  ⟨singleColourPerm h.isTotalPreord i γ.1 x, (henumOf i ν _ _).mpr rfl,
                    (henumOf i ⟨ρ, hρ⟩ _ _).mpr (singleColourPerm_comp_apply _ _ _ _ _)⟩
                rcases hxy.mpr hrhs with ⟨z, hz1, hz2⟩
                rw [← (henumOf i ν z _).mp hz2, ← (henumOf i ⟨ρ, hρ⟩ x z).mp hz1,
                  singleColourPerm_comp_apply]
              · intro heq_mul (x : A) (y : A)
                rw [(hcomp x y).1, (hcomp x y).2]
                have hl : (∃ z : A,
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ρ) (consTuple (s :=
                        VarSort.elem) x (consTuple (s :=
                        VarSort.elem) z nilTuple))) ∧
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ν.1) (consTuple (s :=
                        VarSort.elem) z (consTuple (s :=
                        VarSort.elem) y nilTuple)))) ↔
                    singleColourPerm h.isTotalPreord i (γ.1 * (enumOf i ⟨ρ, hρ⟩).1) x = y := by
                  constructor
                  · rintro ⟨z, h1, h2⟩
                    rw [← (henumOf i ν z y).mp h2, ← (henumOf i ⟨ρ, hρ⟩ x z).mp h1,
                      singleColourPerm_comp_apply]
                  · rintro rfl
                    exact ⟨singleColourPerm h.isTotalPreord i (enumOf i ⟨ρ, hρ⟩).1 x,
                      (henumOf i ⟨ρ, hρ⟩ _ _).mpr rfl,
                      (henumOf i ν _ _).mpr (singleColourPerm_comp_apply _ _ _ _ _)⟩
                have hr : (∃ z : A,
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ν.1) (consTuple (s :=
                        VarSort.elem) x (consTuple (s :=
                        VarSort.elem) z nilTuple))) ∧
                    evalFormula A PredAssign.nil (phiStarFormula k)
                      (appendTuple (consTuple μ_i ρ) (consTuple (s :=
                        VarSort.elem) z (consTuple (s :=
                        VarSort.elem) y nilTuple)))) ↔
                    singleColourPerm h.isTotalPreord i ((enumOf i ⟨ρ, hρ⟩).1 * γ.1) x = y := by
                  constructor
                  · rintro ⟨z, h1, h2⟩
                    rw [← (henumOf i ⟨ρ, hρ⟩ z y).mp h2, ← (henumOf i ν x z).mp h1,
                      singleColourPerm_comp_apply]
                  · rintro rfl
                    exact ⟨singleColourPerm h.isTotalPreord i γ.1 x,
                      (henumOf i ν _ _).mpr rfl,
                      (henumOf i ⟨ρ, hρ⟩ _ _).mpr (singleColourPerm_comp_apply _ _ _ _ _)⟩
                rw [hl, hr, heq_mul]
            · simp only [hρ, IsEmpty.forall_iff, iff_true]
              intro (x : A) (y : A)
              rw [(hcomp x y).1, (hcomp x y).2]
              have hn1 : ∀ a b : A, ¬ evalFormula A PredAssign.nil (phiStarFormula k)
                  (appendTuple (consTuple μ_i ρ) (consTuple (s := VarSort.elem) a (consTuple (s :=
                    VarSort.elem) b nilTuple))) :=
                (hin i).1 ρ (Nat.le_of_not_lt hρ)
              simp only [hn1, false_and, and_false, exists_false]
          refine Iff.trans (forall_congr' hbody) ?_
          exact ⟨fun hall δ hδ ↦ by
              let ρ_sub := (enumOf i).symm ⟨δ, hδ⟩
              simpa [ρ_sub] using hall ρ_sub.1 ρ_sub.2,
            fun hcent ρ hρ ↦ hcent (enumOf i ⟨ρ, hρ⟩).1 (enumOf i ⟨ρ, hρ⟩).2⟩
        rw [zetaFormula, evalFormula_and, henumOf i ν s t, hcomm_iff, and_comm]
      have hdef_eq : definedPermSet (wp := List.replicate (k + 1) VarSort.numb) (wt :=
        [VarSort.elem])
          (evalFormula A PredAssign.nil (zetaFormula k)) =
          (elemSinglePermEquiv A).toMonoidHom ''
            {σ : Equiv.Perm A |
              ∃ (i : Fin m) (γ : Equiv.Perm ↥(colourClass k A i.val)),
                γ ∈ subgroupCentre (localPhiGroup k A i) ∧
                singleColourPerm h.isTotalPreord i γ = σ} := by
        ext τ; constructor
        · rintro ⟨p, hp⟩
          let μ : SortVal A VarSort.numb := p ⟨0, by simp⟩
          let ν : Tuple A wk := fun j ↦ p j.succ
          have hp_eq : p = consTuple μ ν := by ext ⟨j, hj⟩; cases j <;> rfl
          rw [hp_eq] at hp
          let b₀ := (τ (consTuple (s := VarSort.elem) a₀ nilTuple)) ⟨0, by decide⟩
          have hcons₀ : appendTuple (consTuple (s := VarSort.elem) a₀ nilTuple) (τ (consTuple (s :=
            VarSort.elem) a₀ nilTuple)) =
              consTuple (s := VarSort.elem) a₀ (consTuple (s := VarSort.elem) b₀ nilTuple) := by
            ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
          have hev₀ : evalFormula A PredAssign.nil (zetaFormula k)
              (appendTuple (consTuple μ ν) (consTuple (s := VarSort.elem) a₀ (consTuple (s :=
                VarSort.elem) b₀ nilTuple))) := by
            rw [← hcons₀]; exact (hp (consTuple (s := VarSort.elem) a₀ nilTuple) (τ (consTuple (s :=
              VarSort.elem) a₀ nilTuple))).mpr rfl
          have hμ_lt : (numbFin μ).val < m := by
            by_contra hge
            rw [zetaFormula, evalFormula_and] at hev₀
            exact hout μ ν (Nat.le_of_not_lt hge) a₀ b₀ hev₀.1
          let i : Fin m := ⟨(numbFin μ).val, hμ_lt⟩
          have hμ_eq : mkNumb ⟨i.val, lt_of_lt_of_le i.isLt
              ((numColours_le_card _).trans (Nat.le_succ _))⟩ = μ :=
            numbFin_injective (Fin.ext rfl)
          rw [← hμ_eq] at hev₀ hp
          have hν_lt : numbTupleVal ν < Nat.card (localPhiGroup k A i) := by
            by_contra hge
            rw [zetaFormula, evalFormula_and] at hev₀
            exact (hin i).1 ν (Nat.le_of_not_lt hge) a₀ b₀ hev₀.1
          have hcent := ((hzeta_in i ⟨ν, hν_lt⟩ a₀ b₀).mp hev₀).1
          refine ⟨singleColourPerm h.isTotalPreord i (enumOf i ⟨ν, hν_lt⟩).1,
            ⟨i, (enumOf i ⟨ν, hν_lt⟩).1, hcent, rfl⟩, ?_⟩
          apply isPermGraph_unique _ hp
          intro x y
          let sx : A := x ⟨0, by decide⟩; let sy : A := y ⟨0, by decide⟩
          have hx : x = consTuple (s := VarSort.elem) sx nilTuple := by
            ext ⟨j, hj⟩; match j with | 0 => rfl
          have hy : y = consTuple (s := VarSort.elem) sy nilTuple := by
            ext ⟨j, hj⟩; match j with | 0 => rfl
          have hxy : appendTuple x y = consTuple (s := VarSort.elem) sx (consTuple (s :=
            VarSort.elem) sy nilTuple) := by
            rw [hx, hy]; ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
          dsimp only
          rw [hxy, hzeta_in i ⟨ν, hν_lt⟩ sx sy, hx, hy]
          simp only [hcent, true_and]
          exact ⟨fun h1 ↦ by rw [← h1]; exact elemSinglePermEquiv_apply _ _,
            fun h1 ↦ congrArg (fun u : Tuple A [VarSort.elem] ↦ u ⟨0, by decide⟩)
              ((elemSinglePermEquiv_apply _ sx).symm.trans h1)⟩
        · rintro ⟨_, ⟨i, γ, hγ_cent, rfl⟩, rfl⟩
          let μ_i : SortVal A VarSort.numb :=
            mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
          let ν_sub := (enumOf i).symm ⟨γ, (mem_subgroupCentre_iff.mp hγ_cent).1⟩
          refine ⟨consTuple μ_i ν_sub.1, fun x y ↦ ?_⟩
          let sx : A := x ⟨0, by decide⟩; let sy : A := y ⟨0, by decide⟩
          have hx : x = consTuple (s := VarSort.elem) sx nilTuple := by
            ext ⟨j, hj⟩; match j with | 0 => rfl
          have hy : y = consTuple (s := VarSort.elem) sy nilTuple := by
            ext ⟨j, hj⟩; match j with | 0 => rfl
          have hxy : appendTuple x y = consTuple (s := VarSort.elem) sx (consTuple (s :=
            VarSort.elem) sy nilTuple) := by
            rw [hx, hy]; ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
          have henum_eq : (enumOf i ν_sub).1 = γ := by simp [ν_sub]
          dsimp only
          rw [hxy, hzeta_in i ν_sub sx sy, henum_eq, hx, hy]
          simp only [hγ_cent, true_and]
          exact ⟨fun h1 ↦ by rw [← h1]; exact elemSinglePermEquiv_apply _ _,
            fun h1 ↦ congrArg (fun u : Tuple A [VarSort.elem] ↦ u ⟨0, by decide⟩)
              ((elemSinglePermEquiv_apply _ sx).symm.trans h1)⟩
      rw [groupSpan_def, hdef_eq, ← MonoidHom.map_closure,
        closure_singleColourPerm_eq_prodLocalSubgroup h.isTotalPreord]
      rfl
    · exact subgroup_perm_eq_of_isEmpty (not_nonempty_iff.mp hA) _ _
  refine ⟨zetaFormula_isFPC k, hmain, k + 1, ⟨zetaFormula k, zetaFormula_isFPC k⟩,
    fun A _ _ hA ↦ by simp only [hA, ↓reduceDIte]; exact hmain A hA⟩

/-- **Proposition (`prop:wlog_abelian`, `ColouredAut.tex:196-205`)**: on any `A ∈ oPBCG_k`, the
family `(Z(Γ_i))_{i < m}` of local centres satisfies `Aut(A_i) ≤ Z(Γ_i) ≤ Sym(A_i)` and
`|Z(Γ_i)| < |A|^k`, and instantiating Babai's colour-pair tower at `(Z(Γ_i))` yields an abelian
base group `Z(A) = ∏_{i < m} Z(Γ_i)` containing `Aut(A)` and admitting an `FPC`-definable ordered
generating set (`zetaFormula k`). -/
theorem prop_wlog_abelian {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (h : IsOPBCG k A) :
    (∀ i : Fin (numColours (pbcgPreord k A)),
      localAutSubgroup k A i ≤ subgroupCentre (localPhiGroup k A i) ∧
      Nat.card (subgroupCentre (localPhiGroup k A i)) < (Fintype.card A) ^ k) ∧
    pbcgTower h.isTotalPreord (fun i ↦ subgroupCentre (localPhiGroup k A i)) 0 =
      pbcgCentreGroup h.isTotalPreord ∧
    (∀ σ ∈ pbcgCentreGroup h.isTotalPreord, ∀ τ ∈ pbcgCentreGroup h.isTotalPreord, Commute σ τ) ∧
    autSubgroup (pbcgSig k) A ≤ pbcgCentreGroup h.isTotalPreord ∧
    groupSpan (wp := List.replicate (k + 1) VarSort.numb) (wt := [VarSort.elem])
      (evalFormula A PredAssign.nil (zetaFormula k)) =
      (pbcgCentreGroup h.isTotalPreord).map (elemSinglePermEquiv A).toMonoidHom := by
  classical
  obtain ⟨hloc, haut_le, hglob_eq, _⟩ := corol_opbcg_abelian h
  refine ⟨fun i ↦ ⟨hloc i, ?_⟩,
    pbcgTower_zero h.isTotalPreord _,
    fun σ hσ τ hτ ↦ ?_,
    hglob_eq ▸ haut_le,
    (corol_centre_ordered k).2.1 A h⟩
  · exact lt_of_le_of_lt (Subgroup.card_le_of_le (subgroupCentre_le _)) (h.card_local_lt i)
  · rw [← hglob_eq] at hσ hτ
    exact commute_of_mem_subgroupCentre hσ (subgroupCentre_le _ hτ)

end CentreOrdered

/-! ### Babai Colour-Pair Accessibility and `thm:pbcg` (`ColouredAut.tex:211-236`) -/

section MainTheorem

mutual
  private def embedBaseSigTerm {sig : TypedRelSig.{v}} {w₀ : List VarSort}
      {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
      (t : FPOrdTerm sig Δ Γ s) : FPOrdTerm (sigExtendRel sig w₀) Δ Γ s :=
    match t with
    | .var i => .var i
    | .count φ => .count (embedBaseSigFormula φ)
  termination_by structural t

  private def embedBaseSigFormula {sig : TypedRelSig.{v}} {w₀ : List VarSort}
      {Δ : List (List VarSort)} {Γ : List VarSort}
      (φ : FPOrdFormula sig Δ Γ) : FPOrdFormula (sigExtendRel sig w₀) Δ Γ :=
    match φ with
    | .falsum => .falsum
    | .eq t₁ t₂ => .eq (embedBaseSigTerm t₁) (embedBaseSigTerm t₂)
    | .leNumb t₁ t₂ => .leNumb (embedBaseSigTerm t₁) (embedBaseSigTerm t₂)
    | .rel R ts => .rel (.inl R) (fun i ↦ embedBaseSigTerm (ts i))
    | .predVar j ts => .predVar j (fun i ↦ embedBaseSigTerm (ts i))
    | .not φ => .not (embedBaseSigFormula φ)
    | .and φ₁ φ₂ => .and (embedBaseSigFormula φ₁) (embedBaseSigFormula φ₂)
    | .or φ₁ φ₂ => .or (embedBaseSigFormula φ₁) (embedBaseSigFormula φ₂)
    | .imp φ₁ φ₂ => .imp (embedBaseSigFormula φ₁) (embedBaseSigFormula φ₂)
    | .all s φ => .all s (embedBaseSigFormula φ)
    | .ex s φ => .ex s (embedBaseSigFormula φ)
    | .ifp w step ts => .ifp w (embedBaseSigFormula step) (fun i ↦ embedBaseSigTerm (ts i))
    | .ord _ _ _ _ => .falsum
  termination_by structural φ
end

mutual
  private lemma embedBaseSigTerm_isFPC {sig : TypedRelSig.{v}} {w₀ : List VarSort}
      {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
      (t : FPOrdTerm sig Δ Γ s) (ht : IsTermFrag true true t) :
      IsTermFrag true true (embedBaseSigTerm (w₀ := w₀) t) := by
    match t with
    | .var _ => trivial
    | .count φ => exact ⟨ht.1, embedBaseSigFormula_isFPC φ ht.2⟩
  termination_by structural t

  private lemma embedBaseSigFormula_isFPC {sig : TypedRelSig.{v}} {w₀ : List VarSort}
      {Δ : List (List VarSort)} {Γ : List VarSort}
      (φ : FPOrdFormula sig Δ Γ) (hφ : IsFPC φ) :
      IsFPC (embedBaseSigFormula (w₀ := w₀) φ) := by
    match φ with
    | .falsum => trivial
    | .eq t₁ t₂ | .leNumb t₁ t₂ =>
      exact ⟨embedBaseSigTerm_isFPC t₁ hφ.1, embedBaseSigTerm_isFPC t₂ hφ.2⟩
    | .rel _ ts | .predVar _ ts => exact fun i ↦ embedBaseSigTerm_isFPC (ts i) (hφ i)
    | .not φ => exact embedBaseSigFormula_isFPC φ hφ
    | .and φ₁ φ₂ | .or φ₁ φ₂ | .imp φ₁ φ₂ =>
      exact ⟨embedBaseSigFormula_isFPC φ₁ hφ.1, embedBaseSigFormula_isFPC φ₂ hφ.2⟩
    | .all _ φ | .ex _ φ => exact embedBaseSigFormula_isFPC φ hφ
    | .ifp _ step ts =>
      exact ⟨hφ.1, embedBaseSigFormula_isFPC step hφ.2.1,
        fun i ↦ embedBaseSigTerm_isFPC (ts i) (hφ.2.2 i)⟩
    | .ord _ _ _ _ => exact False.elim hφ
  termination_by structural φ
end

mutual
  private lemma evalTerm_embedBaseSigTerm {sig : TypedRelSig.{v}} {w₀ : List VarSort}
      (A : Type u) [Fintype A] [TypedStructure sig A] (X : Tuple A w₀ → Prop)
      {Δ : List (List VarSort)} {Γ : List VarSort} {s : VarSort}
      (I : PredAssign A Δ) (t : FPOrdTerm sig Δ Γ s) (ht : IsTermFrag true true t)
      (v : Tuple A Γ) :
      @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ s I
        (embedBaseSigTerm t) v = evalTerm A I t v := by
    match t with
    | .var _ => rfl
    | .count φ =>
      classical
      apply numbFin_injective; apply Fin.ext
      rw [embedBaseSigTerm,
        @evalTerm_count (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ I
          (embedBaseSigFormula φ) v (Classical.decPred _),
        @evalTerm_count sig A _ _ Δ Γ I φ v (Classical.decPred _)]
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact evalFormula_embedBaseSigFormula A X I φ ht.2 (consTuple (s := VarSort.elem) a v)
  termination_by structural t

  private lemma evalFormula_embedBaseSigFormula {sig : TypedRelSig.{v}} {w₀ : List VarSort}
      (A : Type u) [Fintype A] [TypedStructure sig A] (X : Tuple A w₀ → Prop)
      {Δ : List (List VarSort)} {Γ : List VarSort}
      (I : PredAssign A Δ) (φ : FPOrdFormula sig Δ Γ) (hφ : IsFPC φ) (v : Tuple A Γ) :
      @evalFormula (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ I
        (embedBaseSigFormula φ) v ↔ evalFormula A I φ v := by
    match φ with
    | .falsum => exact Iff.rfl
    | .eq t₁ t₂ =>
      simp only [embedBaseSigFormula, evalFormula_eq,
        evalTerm_embedBaseSigTerm A X I t₁ hφ.1 v, evalTerm_embedBaseSigTerm A X I t₂ hφ.2 v]
    | .leNumb t₁ t₂ =>
      simp only [embedBaseSigFormula, evalFormula_leNumb,
        evalTerm_embedBaseSigTerm A X I t₁ hφ.1 v, evalTerm_embedBaseSigTerm A X I t₂ hφ.2 v]
    | .rel R ts =>
      simp only [embedBaseSigFormula, evalFormula_rel]
      change TypedStructure.interp (sig := sig) R _ ↔ TypedStructure.interp (sig := sig) R _
      apply iff_of_eq; congr 1; funext i
      exact evalTerm_embedBaseSigTerm A X I (ts i) (hφ i) v
    | .predVar j ts =>
      simp only [embedBaseSigFormula, evalFormula_predVar]
      apply iff_of_eq; congr 1; funext i
      exact evalTerm_embedBaseSigTerm A X I (ts i) (hφ i) v
    | .not φ =>
      simp only [embedBaseSigFormula, evalFormula_not]
      exact not_congr (evalFormula_embedBaseSigFormula A X I φ hφ v)
    | .and φ₁ φ₂ =>
      simp only [embedBaseSigFormula, evalFormula_and]
      exact and_congr (evalFormula_embedBaseSigFormula A X I φ₁ hφ.1 v)
        (evalFormula_embedBaseSigFormula A X I φ₂ hφ.2 v)
    | .or φ₁ φ₂ =>
      simp only [embedBaseSigFormula, evalFormula_or]
      exact or_congr (evalFormula_embedBaseSigFormula A X I φ₁ hφ.1 v)
        (evalFormula_embedBaseSigFormula A X I φ₂ hφ.2 v)
    | .imp φ₁ φ₂ =>
      simp only [embedBaseSigFormula, evalFormula_imp]
      exact imp_congr (evalFormula_embedBaseSigFormula A X I φ₁ hφ.1 v)
        (evalFormula_embedBaseSigFormula A X I φ₂ hφ.2 v)
    | .all s φ =>
      simp only [embedBaseSigFormula, evalFormula_all]
      exact forall_congr' fun a ↦ evalFormula_embedBaseSigFormula A X I φ hφ (consTuple a v)
    | .ex s φ =>
      simp only [embedBaseSigFormula, evalFormula_ex]
      exact exists_congr fun a ↦ evalFormula_embedBaseSigFormula A X I φ hφ (consTuple a v)
    | .ifp w step ts =>
      simp only [embedBaseSigFormula, evalFormula_ifp]
      have hts : (fun i ↦ @evalTerm (sigExtendRel sig w₀) A _ (structExtendRel X) Δ Γ _ I
            (embedBaseSigTerm (ts i)) v) = fun i ↦ evalTerm A I (ts i) v :=
        funext fun i ↦ evalTerm_embedBaseSigTerm A X I (ts i) (hφ.2.2 i) v
      rw [hts]
      refine ifpIter_equiv (Equiv.refl _) _ _ (fun Y₁ Y₂ hY a ↦ ?_) _ _
      rw [show Y₂ = Y₁ from funext fun z ↦ propext (hY z)]
      exact evalFormula_embedBaseSigFormula A X (PredAssign.cons Y₁ I) step hφ.2.1 (appendTuple a v)
    | .ord _ _ _ _ => exact False.elim hφ
  termination_by structural φ
end

private def colourRankExtAt {k : ℕ} {Γ : List VarSort}
    (i_μ i_x : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb) (h_x : Γ[i_x] = VarSort.elem) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) [] Γ :=
  mapVarFormula (fun ⟨j, _⟩ ↦ match j with | 0 => i_μ | 1 => i_x)
    (fun ⟨j, _⟩ ↦ by match j with | 0 => exact h_μ | 1 => exact h_x)
    (embedBaseSigFormula (colourRankFormula k))

private lemma colourRankExtAt_isFPC {k : ℕ} {Γ : List VarSort}
    (i_μ i_x : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb) (h_x : Γ[i_x] = VarSort.elem) :
    IsFPC (colourRankExtAt (k := k) i_μ i_x h_μ h_x) :=
  mapVarFormula_isFPC _ _ (embedBaseSigFormula_isFPC _ (colourRankFormula_isFPC k))

private lemma eval_colourRankExtAt {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (X : Tuple A [VarSort.elem, VarSort.elem] → Prop) (hR : IsTotalPreorder (pbcgPreord k A))
    {Γ : List VarSort} (i_μ i_x : Fin Γ.length) (h_μ : Γ[i_μ] = VarSort.numb) (h_x : Γ[i_x] =
      VarSort.elem)
    (v : Tuple A Γ) (μ : SortVal A VarSort.numb) (x : A)
    (hμv : HEq (v i_μ) μ) (hxv : HEq (v i_x) x) :
    @evalFormula (sigExtendRel (pbcgSig k) [VarSort.elem,
      VarSort.elem]) A _ (structExtendRel X) [] Γ
      PredAssign.nil (colourRankExtAt (k := k) i_μ i_x h_μ h_x) v ↔
      (numbFin μ).val = colourRank (pbcgPreord k A) x := by
  let inst' := structExtendRel (sig := pbcgSig k) X
  refine Iff.trans ?_
    ((evalFormula_embedBaseSigFormula A X PredAssign.nil (colourRankFormula k)
      (colourRankFormula_isFPC k) (consTuple μ (consTuple (s := VarSort.elem) x nilTuple))).trans
      (evalFormula_colourRankFormula A PredAssign.nil hR μ x))
  exact @evalFormula_mapVarFormula_heq (sigExtendRel (pbcgSig k) [VarSort.elem,
    VarSort.elem]) [] A _ inst' _ _
    PredAssign.nil _ _ (consTuple μ (consTuple (s := VarSort.elem) x nilTuple)) v
    (fun ⟨j, _⟩ ↦ by match j with | 0 => exact hμv | 1 => exact hxv)
    (embedBaseSigFormula (colourRankFormula k))

private def pairLtPredFormula (k : ℕ) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) []
      (List.replicate 2 VarSort.numb ++ [VarSort.numb, VarSort.numb]) :=
  -- Context is [α, β, μ, ν] (length 4, all .numb)
  conjList [
    .ex VarSort.elem (colourRankExtAt (k := k) ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl),
    .ex VarSort.elem (colourRankExtAt (k := k) ⟨2, by decide⟩ ⟨0, by decide⟩ rfl rfl),
    .leNumb (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩),
    .or (ltNumb (.var ⟨0, by decide⟩) (.var ⟨2, by decide⟩))
      (.and (.eq (.var ⟨0, by decide⟩) (.var ⟨2, by decide⟩))
        (ltNumb (.var ⟨1, by decide⟩) (.var ⟨3, by decide⟩)))
  ]

private lemma pairLtPredFormula_isFPC (k : ℕ) : IsFPC (pairLtPredFormula k) :=
  conjList_isFPC fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · exact ex_isFPC (colourRankExtAt_isFPC _ _ _ _)
    · exact ex_isFPC (colourRankExtAt_isFPC _ _ _ _)
    · exact leNumb_isFrag (var_isFrag _) (var_isFrag _)
    · exact or_isFPC (ltNumb_isFrag (var_isFrag _) (var_isFrag _))
        (and_isFPC (eq_isFrag (var_isFrag _) (var_isFrag _))
          (ltNumb_isFrag (var_isFrag _) (var_isFrag _)))

private def pbcgCntMap (k : ℕ) :
    Fin (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb, VarSort.numb]).length →
      Fin ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb).length :=
  fun idx ↦
    if _ : idx.val < 2 * k then ⟨2 + idx.val, lt_len (by omega)⟩
    else if idx.val = 2 * k then ⟨1, lt_len (by omega)⟩
    else ⟨0, lt_len (by omega)⟩

private lemma pbcgCntMap_sort (k : ℕ)
    (idx : Fin (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb, VarSort.numb]).length) :
    ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)[pbcgCntMap k idx] =
      (List.replicate (2 * k) VarSort.numb ++ [VarSort.numb, VarSort.numb])[idx] :=
  (getElem_isAllNumb (pbcgCntMap k idx)).trans (getElem_isAllNumb idx).symm

/-- `FPC` antecedent subformula for `pbcgMemFormula` (`ColouredAut.tex:225-234`). -/
private def pbcgAntecedentF (k : ℕ) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) []
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb) :=
  conjList [
    .ex VarSort.elem (colourRankExtAt (k := k)
      ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl),
    .ex VarSort.elem (colourRankExtAt (k := k)
      ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl),
    .leNumb (varAt ⟨1, lt_len (by omega)⟩ rfl) (varAt ⟨0, lt_len (by omega)⟩ rfl),
    mapVarFormula (pbcgCntMap k) (pbcgCntMap_sort k)
      (countNumbTupleFormula 2 (2 * k) (pairLtPredFormula k))
  ]

private def pbcgRelRF (k : ℕ)
    (ia ib : Fin ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))).length)
    (ha : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ia] = VarSort.elem)
    (hb : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ib] = VarSort.elem) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) []
      ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
        ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))) :=
  .rel (w := [VarSort.elem, VarSort.elem]) (.inr ⟨⟨rfl⟩⟩) fun ⟨j, _⟩ ↦
    match j with | 0 => varAt ia ha | 1 => varAt ib hb

private def pbcgRelEF (k : ℕ)
    (ia ib : Fin ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))).length)
    (ha : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ia] = VarSort.elem)
    (hb : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ib] = VarSort.elem) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) []
      ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
        ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))) :=
  .rel (w := [VarSort.elem, VarSort.elem]) (.inl PBCGRel.edge) fun ⟨j, _⟩ ↦
    match j with | 0 => varAt ia ha | 1 => varAt ib hb

private lemma eval_pbcgRelRF {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (X : Tuple A [VarSort.elem, VarSort.elem] → Prop)
    (ia ib : Fin ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))).length)
    (ha : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ia] = VarSort.elem)
    (hb : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ib] = VarSort.elem)
    (v : Tuple A ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))))
    (a b : A) (hva : HEq (v ia) a) (hvb : HEq (v ib) b) :
    @evalFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) A _
      (structExtendRel (sig := pbcgSig k) X) [] _ PredAssign.nil
      (pbcgRelRF k ia ib ha hb) v ↔
      X (appendTuple (consTuple (s := VarSort.elem) a nilTuple)
        (consTuple (s := VarSort.elem) b nilTuple)) := by
  let inst' := structExtendRel (sig := pbcgSig k) X
  let ts : ∀ i : Fin ([VarSort.elem, VarSort.elem]).length,
      FPOrdTerm (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) [] _
        ([VarSort.elem, VarSort.elem][i]) :=
    fun ⟨j, _⟩ ↦ match j with | 0 => varAt ia ha | 1 => varAt ib hb
  change X (fun i ↦ @evalTerm _ A _ inst' [] _ _ PredAssign.nil (ts i) v) ↔
    X (appendTuple (consTuple (s := VarSort.elem) a nilTuple)
      (consTuple (s := VarSort.elem) b nilTuple))
  apply iff_of_eq; congr 1
  ext ⟨j, _⟩
  match j with
  | 0 => exact @evalTerm_varAt_heq _ A _ inst' [] _ PredAssign.nil ia _ ha v a hva
  | 1 => exact @evalTerm_varAt_heq _ A _ inst' [] _ PredAssign.nil ib _ hb v b hvb

private lemma eval_pbcgRelEF {k : ℕ} {A : Type u} [Fintype A] [TypedStructure (pbcgSig k) A]
    (X : Tuple A [VarSort.elem, VarSort.elem] → Prop)
    (ia ib : Fin ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))).length)
    (ha : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ia] = VarSort.elem)
    (hb : ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)))[ib] = VarSort.elem)
    (v : Tuple A ([VarSort.elem, VarSort.elem] ++ ([VarSort.elem, VarSort.elem] ++
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb))))
    (a b : A) (hva : HEq (v ia) a) (hvb : HEq (v ib) b) :
    @evalFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) A _
      (structExtendRel (sig := pbcgSig k) X) [] _ PredAssign.nil
      (pbcgRelEF k ia ib ha hb) v ↔
      pbcgEdge k A a b := by
  let inst' := structExtendRel (sig := pbcgSig k) X
  let ts : ∀ i : Fin ([VarSort.elem, VarSort.elem]).length,
      FPOrdTerm (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) [] _
        ([VarSort.elem, VarSort.elem][i]) :=
    fun ⟨j, _⟩ ↦ match j with | 0 => varAt ia ha | 1 => varAt ib hb
  change TypedStructure.interp (sig := pbcgSig k) PBCGRel.edge
      (fun i ↦ @evalTerm _ A _ inst' [] _ _ PredAssign.nil (ts i) v) ↔
    TypedStructure.interp (sig := pbcgSig k) PBCGRel.edge
      (consTuple (s := VarSort.elem) a (consTuple (s := VarSort.elem) b nilTuple))
  apply iff_of_eq; congr 1
  ext ⟨j, _⟩
  match j with
  | 0 => exact @evalTerm_varAt_heq _ A _ inst' [] _ PredAssign.nil ia _ ha v a hva
  | 1 => exact @evalTerm_varAt_heq _ A _ inst' [] _ PredAssign.nil ib _ hb v b hvb

private def pbcgEdgeInnerF (k : ℕ) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) []
      ([VarSort.elem, VarSort.elem] ++ ([VarSort.numb,
        VarSort.numb] ++ List.replicate (2 * k) VarSort.numb)) :=
  .ex VarSort.elem (.ex VarSort.elem
    (.and (.and
      (pbcgRelRF k ⟨3, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl)
      (pbcgRelRF k ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl))
      (iffFormula
        (pbcgRelEF k ⟨3, lt_len (by omega)⟩ ⟨2, lt_len (by omega)⟩ rfl rfl)
        (pbcgRelEF k ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl))))

private def pbcgEdgePresF (k : ℕ) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) []
      ([VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb) :=
  let Γ_νμ := [VarSort.numb, VarSort.numb] ++ List.replicate (2 * k) VarSort.numb
  let Γ_yx := [VarSort.elem, VarSort.elem] ++ Γ_νμ
  let inPairU : FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) [] Γ_yx :=
    .and
      (.or (colourRankExtAt (k := k) ⟨3, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl)
           (colourRankExtAt (k := k) ⟨2, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl))
      (.or (colourRankExtAt (k := k) ⟨3, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl)
           (colourRankExtAt (k := k) ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl))
  .all VarSort.elem (.all VarSort.elem (.imp inPairU (pbcgEdgeInnerF k)))

/-- `FPC` step-membership formula `φ_∈(vec_λ, R)` over `sigExtendRel (pbcgSig k) [.elem, .elem]`
testing whether `R` preserves the edge relation `E` on the `λ`-th unordered colour pair `A_μ ∪ A_ν`
(`ColouredAut.tex:225-234`). -/
def pbcgMemFormula (k : ℕ) :
    FPOrdFormula (sigExtendRel (pbcgSig k) [VarSort.elem,
      VarSort.elem]) [] (List.replicate (2 * k) VarSort.numb) :=
  .all VarSort.numb (.all VarSort.numb (.imp (pbcgAntecedentF k) (pbcgEdgePresF k)))

/-- `pbcgMemFormula k` belongs to the fragment `FPC`. -/
lemma pbcgMemFormula_isFPC (k : ℕ) : IsFPC (pbcgMemFormula k) := by
  refine all_isFPC (all_isFPC (imp_isFPC (conjList_isFPC fun ψ hψ ↦ ?_) ?_))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl
    · exact ex_isFPC (colourRankExtAt_isFPC _ _ _ _)
    · exact ex_isFPC (colourRankExtAt_isFPC _ _ _ _)
    · exact leNumb_isFrag (varAt_isFrag _ _) (varAt_isFrag _ _)
    · exact mapVarFormula_isFPC _ _
        (countNumbTupleFormula_isFPC 2 (2 * k) (pairLtPredFormula_isFPC k))
  · have hpair_frag : ∀ {R : (sigExtendRel (pbcgSig k) [VarSort.elem,
    VarSort.elem]).Rel [VarSort.elem, VarSort.elem]}
        {Γ_p : List VarSort} (ia ib : Fin Γ_p.length) (ha : Γ_p[ia] = VarSort.elem)
        (hb : Γ_p[ib] = VarSort.elem),
        IsFPC (.rel (sig := sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem]) (Δ := []) R
          (fun ⟨j, _⟩ ↦ match j with | 0 => varAt ia ha | 1 => varAt ib hb)) :=
      fun _ _ _ _ ↦ rel_isFrag _ fun ⟨j, _⟩ ↦ by
        match j with | 0 => exact varAt_isFrag _ _ | 1 => exact varAt_isFrag _ _
    exact all_isFPC (all_isFPC (imp_isFPC
      (and_isFPC (or_isFPC (colourRankExtAt_isFPC _ _ _ _) (colourRankExtAt_isFPC _ _ _ _))
        (or_isFPC (colourRankExtAt_isFPC _ _ _ _) (colourRankExtAt_isFPC _ _ _ _)))
      (ex_isFPC (ex_isFPC (and_isFPC
        (and_isFPC (hpair_frag _ _ _ _) (hpair_frag _ _ _ _))
        (iffFormula_isFPC (hpair_frag _ _ _ _) (hpair_frag _ _ _ _)))))))

private lemma relIndex_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H₁ H₀ : Subgroup G₁) :
    (H₁.map e.toMonoidHom).relIndex (H₀.map e.toMonoidHom) = H₁.relIndex H₀ := by
  let H₀' := H₀.map e.toMonoidHom
  let H₁' := H₁.map e.toMonoidHom
  let f : ↥H₀ ≃ ↥H₀' :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by rcases y.2 with ⟨x, hx, heq⟩; rw [← heq]; simpa using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  have hrel : ∀ a b : ↥H₀,
      (QuotientGroup.leftRel (H₁.subgroupOf H₀)) a b ↔
        (QuotientGroup.leftRel (H₁'.subgroupOf H₀')) (f a) (f b) := fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply,
      Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change a.1⁻¹ * b.1 ∈ H₁ ↔ (e a.1)⁻¹ * e b.1 ∈ H₁.map e.toMonoidHom
    rw [← map_inv, ← map_mul]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨x, hx, heq⟩ ↦ e.injective heq ▸ hx⟩
  let qEquiv : (↥H₀ ⧸ H₁.subgroupOf H₀) ≃ (↥H₀' ⧸ H₁'.subgroupOf H₀') :=
    { toFun := Quotient.lift (fun a ↦ Quotient.mk'' (f a))
        (fun a b hab ↦ Quotient.sound' ((hrel a b).mp hab))
      invFun := Quotient.lift (fun a' ↦ Quotient.mk'' (f.symm a'))
        (fun a' b' hab' ↦ Quotient.sound'
          ((hrel (f.symm a') (f.symm b')).mpr (by simpa using hab')))
      left_inv := Quotient.ind fun a ↦ by simp
      right_inv := Quotient.ind fun a' ↦ by simp }
  exact (Nat.card_congr qEquiv).symm

/-- For `1 ≤ k`, `pbcgMemFormula k` witnesses `(2 * k)`-accessibility of `Aut(A)` from `Z(A)` in
`fpcLogic` across `oPBCG_k` (`ColouredAut.tex:216-235`). -/
theorem pbcg_witnessesAccessibility {k : ℕ} (hk : 1 ≤ k) :
    WitnessesAccessibility fpcLogic.{u, 0} (IsOPBCG k) (2 * k) [VarSort.elem]
      (fun A _ _ ↦ by
        classical
        exact if h : IsOPBCG k A then
          (pbcgCentreGroup h.isTotalPreord).map (elemSinglePermEquiv A).toMonoidHom
        else ⊥)
      (fun A _ _ ↦ autTupleSubgroup (pbcgSig k) A) := by
  refine ⟨⟨pbcgMemFormula k, pbcgMemFormula_isFPC k⟩, fun A _ _ h ↦ ?_⟩
  classical
  let n := Fintype.card A
  let m := numColours (pbcgPreord k A)
  let Z_loc : ∀ i : Fin m, Subgroup (Equiv.Perm ↥(colourClass k A i.val)) :=
    fun i ↦ subgroupCentre (localPhiGroup k A i)
  let C : Fin (n ^ (2 * k) + 1) → Subgroup (Equiv.Perm (Tuple A [VarSort.elem])) := fun lam ↦
    (pbcgTower h.isTotalPreord Z_loc lam.val).map (elemSinglePermEquiv A).toMonoidHom
  have hvalidCol : ∀ (X : Tuple A [VarSort.elem, VarSort.elem] → Prop) (μ : SortVal A VarSort.numb),
      (∃ x : A, (numbFin μ).val = colourRank (pbcgPreord k A) x) ↔ (numbFin μ).val < m :=
    fun _ μ ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ colourRank_lt_numColours h.isTotalPreord x,
      fun hlt ↦ let ⟨x, hx⟩ := exists_colourRank_eq h.isTotalPreord hlt; ⟨x, hx.symm⟩⟩
  have hpairCard : ∀ (X : Tuple A [VarSort.elem, VarSort.elem] → Prop) (i j : Fin m),
      let μ_i : SortVal A VarSort.numb :=
        mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
      let μ_j : SortVal A VarSort.numb :=
        mkNumb ⟨j.val, lt_of_lt_of_le j.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
      (Finset.univ.filter fun p : Tuple A (List.replicate 2 VarSort.numb) ↦
        @evalFormula (sigExtendRel (pbcgSig k) [VarSort.elem,
          VarSort.elem]) A _ (structExtendRel X) [] _
          PredAssign.nil (pairLtPredFormula k)
          (appendTuple p (consTuple μ_i (consTuple μ_j nilTuple)))).card =
        colourPairIdx i j := by
    intro X i j μ_i μ_j
    let inst' := structExtendRel (sig := pbcgSig k) X
    let S₁ := Finset.univ.filter fun p : Tuple A (List.replicate 2 VarSort.numb) ↦
      @evalFormula (sigExtendRel (pbcgSig k) [VarSort.elem,
        VarSort.elem]) A _ inst' [] _ PredAssign.nil
        (pairLtPredFormula k) (appendTuple p (consTuple μ_i (consTuple μ_j nilTuple)))
    let S₂ := Finset.univ.filter fun q : Fin m × Fin m ↦
      q.1 ≤ q.2 ∧ (q.1 < i ∨ (q.1 = i ∧ q.2 < j))
    have hp_iff : ∀ p : Tuple A (List.replicate 2 VarSort.numb),
        p ∈ S₁ ↔
          (numbFin (p ⟨0, by decide⟩)).val < m ∧
          (numbFin (p ⟨1, by decide⟩)).val < m ∧
          (numbFin (p ⟨0, by decide⟩)).val ≤ (numbFin (p ⟨1, by decide⟩)).val ∧
          ((numbFin (p ⟨0, by decide⟩)).val < i.val ∨
            ((numbFin (p ⟨0, by decide⟩)).val = i.val ∧
              (numbFin (p ⟨1, by decide⟩)).val < j.val)) := fun p ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, pairLtPredFormula,
        evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, evalFormula_ex, evalFormula_leNumb, evalFormula_or, evalFormula_and,
        evalFormula_ltNumb, evalFormula_eq, evalTerm_var]
      let u := appendTuple p (consTuple μ_i (consTuple μ_j nilTuple))
      have hpu0 : HEq (u ⟨0, by decide⟩) (p ⟨0, by decide⟩) :=
        appendTuple_get_left_heq p _ (j := ⟨0, by decide⟩) rfl
      have hpu1 : HEq (u ⟨1, by decide⟩) (p ⟨1, by decide⟩) :=
        appendTuple_get_left_heq p _ (j := ⟨1, by decide⟩) rfl
      have hu0 : u ⟨0, by decide⟩ = p ⟨0, by decide⟩ := eq_of_heq hpu0
      have hu1 : u ⟨1, by decide⟩ = p ⟨1, by decide⟩ := eq_of_heq hpu1
      have hu2 : u ⟨2, by decide⟩ = μ_i :=
        eq_of_heq (appendTuple_get_right_heq p _ (j := ⟨0, by decide⟩) rfl)
      have hu3 : u ⟨3, by decide⟩ = μ_j :=
        eq_of_heq (appendTuple_get_right_heq p _ (j := ⟨1, by decide⟩) rfl)
      have hc0 : (∃ x : A, @evalFormula _ A _ inst' [] _ PredAssign.nil
          (colourRankExtAt ⟨1, by decide⟩ ⟨0, by decide⟩ rfl rfl)
          (consTuple (s := VarSort.elem) x u)) ↔
          (numbFin (p ⟨0, by decide⟩)).val < m := by
        refine Iff.trans (exists_congr fun x ↦ ?_) (hvalidCol X _)
        exact eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _
          (consTuple (s := VarSort.elem) x u) (p ⟨0, by decide⟩) x hpu0 HEq.rfl
      have hc1 : (∃ x : A, @evalFormula _ A _ inst' [] _ PredAssign.nil
          (colourRankExtAt ⟨2, by decide⟩ ⟨0, by decide⟩ rfl rfl)
          (consTuple (s := VarSort.elem) x u)) ↔
          (numbFin (p ⟨1, by decide⟩)).val < m := by
        refine Iff.trans (exists_congr fun x ↦ ?_) (hvalidCol X _)
        exact eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _
          (consTuple (s := VarSort.elem) x u) (p ⟨1, by decide⟩) x hpu1 HEq.rfl
      have hu0' : (numbFin (u ⟨0, by decide⟩)).val = (numbFin (p ⟨0, by decide⟩)).val :=
        congrArg (fun z ↦ (numbFin z).val) hu0
      have hu1' : (numbFin (u ⟨1, by decide⟩)).val = (numbFin (p ⟨1, by decide⟩)).val :=
        congrArg (fun z ↦ (numbFin z).val) hu1
      have hu2' : (numbFin (u ⟨2, by decide⟩)).val = i.val := by rw [hu2]; rfl
      have hu3' : (numbFin (u ⟨3, by decide⟩)).val = j.val := by rw [hu3]; rfl
      have hu02_eq : (u ⟨0, by decide⟩ = u ⟨2, by decide⟩) ↔
          (numbFin (p ⟨0, by decide⟩)).val = i.val := by
        rw [hu0, hu2]
        exact ⟨fun h1 ↦ by rw [h1]; rfl, fun h1 ↦ numbFin_injective (Fin.ext h1)⟩
      refine and_congr hc0 (and_congr hc1 (and_congr ?_ ?_))
      · change (numbFin (u ⟨0, by decide⟩)).val ≤ (numbFin (u ⟨1, by decide⟩)).val ↔ _
        rw [hu0', hu1']
      · change ((numbFin (u ⟨0, by decide⟩)).val < (numbFin (u ⟨2, by decide⟩)).val ∨
            (u ⟨0, by decide⟩ = u ⟨2, by decide⟩ ∧
              (numbFin (u ⟨1, by decide⟩)).val < (numbFin (u ⟨3, by decide⟩)).val)) ↔ _
        rw [hu0', hu1', hu2', hu3', hu02_eq]
    let bij : ↥S₁ ≃ ↥S₂ :=
      { toFun := fun ⟨p, hp⟩ ↦
          let hp' := (hp_iff p).mp hp
          ⟨(⟨(numbFin (p ⟨0, by decide⟩)).val, hp'.1⟩,
            ⟨(numbFin (p ⟨1, by decide⟩)).val, hp'.2.1⟩),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2.2.1,
             hp'.2.2.2.imp id fun ⟨h1, h2⟩ ↦ ⟨Fin.ext h1, h2⟩⟩⟩
        invFun := fun ⟨q, hq⟩ ↦
          let hq' := (Finset.mem_filter.mp hq).2
          let α : SortVal A VarSort.numb := mkNumb ⟨q.1.val,
            lt_of_lt_of_le q.1.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
          let β : SortVal A VarSort.numb := mkNumb ⟨q.2.val,
            lt_of_lt_of_le q.2.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
          ⟨consTuple α (consTuple β nilTuple),
           (hp_iff _).mpr ⟨q.1.isLt, q.2.isLt, hq'.1,
             hq'.2.imp id fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1, h2⟩⟩⟩
        left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by
          ext ⟨idx, hidx⟩
          match idx with
          | 0 => exact numbFin_injective (Fin.ext rfl)
          | 1 => exact numbFin_injective (Fin.ext rfl))
        right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) }
    rw [colourPairIdx_eq_card]
    exact (Fintype.card_coe S₁).symm.trans
      ((Fintype.card_congr bij).trans (Fintype.card_coe S₂))
  have heval_mem : ∀ (lam : Fin (n ^ (2 * k))) (σ : Equiv.Perm A),
      @TypedLogic.Realize fpcLogic (sigExtendRel (pbcgSig k) [VarSort.elem, VarSort.elem])
        (List.replicate (2 * k) VarSort.numb) A _
        (structExtendRel (permGraphTuple (elemSinglePermEquiv A σ)))
        ⟨pbcgMemFormula k, pbcgMemFormula_isFPC k⟩ (natToNumbTuple A (2 * k) lam.val) ↔
      (∀ i j : Fin m, i ≤ j → colourPairIdx i j = lam.val → respectsEdgeOnPair i j σ) := by
    intro lam σ
    let X := permGraphTuple (elemSinglePermEquiv A σ)
    let inst' := structExtendRel (sig := pbcgSig k) X
    let vec_lam := natToNumbTuple A (2 * k) lam.val
    have hlam_pow1 : lam.val < (n + 1) ^ (2 * k) :=
      lt_trans lam.isLt (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega))
    have hvec_val : numbTupleVal vec_lam = lam.val := numbTupleVal_natToNumbTuple hlam_pow1
    change @evalFormula _ A _ inst' [] _ PredAssign.nil (pbcgMemFormula k) vec_lam ↔ _
    dsimp only [pbcgMemFormula]
    rw [evalFormula_all]; simp only [evalFormula_all, evalFormula_imp]
    have hinner : ∀ (μ ν : SortVal A VarSort.numb),
        (@evalFormula _ A _ inst' [] _ PredAssign.nil (pbcgAntecedentF k)
          (consTuple ν (consTuple μ vec_lam)) ↔
          ∃ (hμ : (numbFin μ).val < m) (hν : (numbFin ν).val < m),
            (⟨(numbFin μ).val, hμ⟩ : Fin m) ≤ ⟨(numbFin ν).val, hν⟩ ∧
            colourPairIdx ⟨(numbFin μ).val, hμ⟩ ⟨(numbFin ν).val, hν⟩ = lam.val) ∧
        (@evalFormula _ A _ inst' [] _ PredAssign.nil (pbcgEdgePresF k)
          (consTuple ν (consTuple μ vec_lam)) ↔
          ∀ x y : A,
            ((numbFin μ).val = colourRank (pbcgPreord k A) x ∨
              (numbFin ν).val = colourRank (pbcgPreord k A) x) →
            ((numbFin μ).val = colourRank (pbcgPreord k A) y ∨
              (numbFin ν).val = colourRank (pbcgPreord k A) y) →
            (pbcgEdge k A (σ x) (σ y) ↔ pbcgEdge k A x y)) := by
      intro μ ν
      let u₀ := consTuple ν (consTuple μ vec_lam)
      constructor
      · have hant : (@evalFormula _ A _ inst' [] _ PredAssign.nil (pbcgAntecedentF k) u₀) ↔
            ((numbFin μ).val < m ∧ (numbFin ν).val < m ∧
              (numbFin μ).val ≤ (numbFin ν).val ∧
              lam.val = (Finset.univ.filter fun p : Tuple A (List.replicate 2 VarSort.numb) ↦
                @evalFormula _ A _ inst' [] _ PredAssign.nil (pairLtPredFormula k)
                  (appendTuple p (consTuple μ (consTuple ν nilTuple)))).card) := by
          rw [pbcgAntecedentF]
          simp only [evalFormula_conjList, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, evalFormula_ex, evalFormula_leNumb]
          refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
          · refine Iff.trans (exists_congr fun x ↦ ?_) (hvalidCol X μ)
            exact eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _
              (consTuple (s := VarSort.elem) x u₀) μ x HEq.rfl HEq.rfl
          · refine Iff.trans (exists_congr fun x ↦ ?_) (hvalidCol X ν)
            exact eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _
              (consTuple (s := VarSort.elem) x u₀) ν x HEq.rfl HEq.rfl
          · rw [@evalTerm_varAt_heq _ A _ inst' [] _ PredAssign.nil
                ⟨1, lt_len (by omega)⟩ _ rfl u₀ μ HEq.rfl,
              @evalTerm_varAt_heq _ A _ inst' [] _ PredAssign.nil
                ⟨0, lt_len (by omega)⟩ _ rfl u₀ ν HEq.rfl]
          · rw [← hvec_val]
            refine Iff.trans ?_
              (@evalFormula_countNumbTupleFormula _ [] A _ inst' PredAssign.nil 2 (2 * k) _
                (pairLtPredFormula k) vec_lam (consTuple μ (consTuple ν nilTuple)) _)
            exact @evalFormula_mapVarFormula_heq _ [] A _ inst' _ _ PredAssign.nil _ _
              (appendTuple vec_lam (consTuple μ (consTuple ν nilTuple))) u₀ (fun idx ↦ by
                by_cases h1 : idx.val < 2 * k
                · exact (tuple_get_heq u₀
                    (j := ⟨idx.val + 2, lt_len (by omega)⟩)
                    (by simp only [pbcgCntMap, h1, ↓reduceDIte]; omega)).trans
                    (appendTuple_get_left_heq vec_lam (consTuple μ (consTuple ν nilTuple))
                      (i := idx) (j := ⟨idx.val, lt_len h1⟩) rfl).symm
                · by_cases h2 : idx.val = 2 * k
                  · exact (tuple_get_heq u₀ (j := ⟨1, lt_len (by omega)⟩)
                      (by simp only [pbcgCntMap, h1, ↓reduceDIte]; simp only [h2,
                        ↓reduceIte])).trans
                      (appendTuple_get_right_heq vec_lam (consTuple μ (consTuple ν nilTuple))
                        (i := idx) (j := ⟨0, by decide⟩) (by simp [h2])).symm
                  · have h3 : idx.val = 2 * k + 1 := by
                      have := fin_lt_len idx; omega
                    exact (tuple_get_heq u₀ (j := ⟨0, lt_len (by omega)⟩)
                      (by simp only [pbcgCntMap, h1, ↓reduceDIte]; simp only [h2,
                        ↓reduceIte])).trans
                      (appendTuple_get_right_heq vec_lam (consTuple μ (consTuple ν nilTuple))
                        (i := idx) (j := ⟨1, by decide⟩) (by simp [h3])).symm)
              (countNumbTupleFormula 2 (2 * k) (pairLtPredFormula k))
        rw [hant]
        constructor
        · rintro ⟨hμ, hν, hle, hcard⟩
          let i : Fin m := ⟨(numbFin μ).val, hμ⟩
          let j : Fin m := ⟨(numbFin ν).val, hν⟩
          have hμ_eq : mkNumb ⟨i.val, lt_of_lt_of_le i.isLt
              ((numColours_le_card _).trans (Nat.le_succ _))⟩ = μ :=
            numbFin_injective (Fin.ext rfl)
          have hν_eq : mkNumb ⟨j.val, lt_of_lt_of_le j.isLt
              ((numColours_le_card _).trans (Nat.le_succ _))⟩ = ν :=
            numbFin_injective (Fin.ext rfl)
          refine ⟨hμ, hν, hle, ?_⟩
          have hpc := hpairCard X i j
          dsimp only at hpc
          rw [hμ_eq, hν_eq] at hpc
          exact hpc.symm.trans hcard.symm
        · rintro ⟨hμ, hν, hle, hidx_eq⟩
          let i : Fin m := ⟨(numbFin μ).val, hμ⟩
          let j : Fin m := ⟨(numbFin ν).val, hν⟩
          have hμ_eq : mkNumb ⟨i.val, lt_of_lt_of_le i.isLt
              ((numColours_le_card _).trans (Nat.le_succ _))⟩ = μ :=
            numbFin_injective (Fin.ext rfl)
          have hν_eq : mkNumb ⟨j.val, lt_of_lt_of_le j.isLt
              ((numColours_le_card _).trans (Nat.le_succ _))⟩ = ν :=
            numbFin_injective (Fin.ext rfl)
          refine ⟨hμ, hν, hle, ?_⟩
          have hpc := hpairCard X i j
          dsimp only at hpc
          rw [hμ_eq, hν_eq] at hpc
          exact hidx_eq.symm.trans hpc.symm
      · rw [pbcgEdgePresF, evalFormula_all]; refine forall_congr' fun (x : A) ↦ ?_
        rw [evalFormula_all]; refine forall_congr' fun (y : A) ↦ ?_
        let u₂ := consTuple (s := VarSort.elem) y (consTuple (s := VarSort.elem) x u₀)
        rw [evalFormula_imp, evalFormula_and, evalFormula_or, evalFormula_or]
        have hrhs_iff : @evalFormula _ A _ inst' [] _ PredAssign.nil (pbcgEdgeInnerF k) u₂ ↔
            (pbcgEdge k A (σ x) (σ y) ↔ pbcgEdge k A x y) := by
          rw [pbcgEdgeInnerF, evalFormula_ex]
          simp only [evalFormula_ex, evalFormula_and, evalFormula_iff]
          have hX_iff : ∀ a b : A,
              X (appendTuple (consTuple (s := VarSort.elem) a nilTuple)
                (consTuple (s := VarSort.elem) b nilTuple)) ↔ σ a = b := fun a b ↦ by
            dsimp only [X]
            rw [permGraphTuple_append, elemSinglePermEquiv_apply]
            exact ⟨fun h1 ↦ congrArg (fun z : Tuple A [VarSort.elem] ↦ z ⟨0, by decide⟩) h1,
              fun h1 ↦ by rw [h1]⟩
          have hstep : ∀ x' y' : A,
              (let u₄ := consTuple (s := VarSort.elem) y' (consTuple (s := VarSort.elem) x' u₂)
               (@evalFormula _ A _ inst' [] _ PredAssign.nil
                 (pbcgRelRF k ⟨3, lt_len (by omega)⟩ ⟨1, lt_len (by omega)⟩ rfl rfl) u₄ ↔
                   σ x = x') ∧
               (@evalFormula _ A _ inst' [] _ PredAssign.nil
                 (pbcgRelRF k ⟨2, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl) u₄ ↔
                   σ y = y') ∧
               (@evalFormula _ A _ inst' [] _ PredAssign.nil
                 (pbcgRelEF k ⟨3, lt_len (by omega)⟩ ⟨2, lt_len (by omega)⟩ rfl rfl) u₄ ↔
                   pbcgEdge k A x y) ∧
               (@evalFormula _ A _ inst' [] _ PredAssign.nil
                 (pbcgRelEF k ⟨1, lt_len (by omega)⟩ ⟨0, lt_len (by omega)⟩ rfl rfl) u₄ ↔
                   pbcgEdge k A x' y')) :=
            fun x' y' ↦ by
              let u₄ := consTuple (s := VarSort.elem) y' (consTuple (s := VarSort.elem) x' u₂)
              exact ⟨(eval_pbcgRelRF X _ _ _ _ u₄ x x' HEq.rfl HEq.rfl).trans (hX_iff x x'),
                (eval_pbcgRelRF X _ _ _ _ u₄ y y' HEq.rfl HEq.rfl).trans (hX_iff y y'),
                eval_pbcgRelEF X _ _ _ _ u₄ x y HEq.rfl HEq.rfl,
                eval_pbcgRelEF X _ _ _ _ u₄ x' y' HEq.rfl HEq.rfl⟩
          constructor
          · rintro ⟨x', y', ⟨hr1, hr2⟩, heiff⟩
            obtain ⟨h1, h2, h3, h4⟩ := hstep x' y'
            rw [h1] at hr1; rw [h2] at hr2; rw [h3, h4, ← hr1, ← hr2] at heiff
            exact heiff.symm
          · intro heiff
            obtain ⟨h1, h2, h3, h4⟩ := hstep (σ x) (σ y)
            refine ⟨σ x, σ y, ⟨h1.mpr rfl, h2.mpr rfl⟩, ?_⟩
            rw [h3, h4]; exact heiff.symm
        refine Iff.trans (imp_congr
          (and_congr
            (or_congr
              (eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _ u₂ μ x HEq.rfl HEq.rfl)
              (eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _ u₂ ν x HEq.rfl HEq.rfl))
            (or_congr
              (eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _ u₂ μ y HEq.rfl HEq.rfl)
              (eval_colourRankExtAt (k := k) X h.isTotalPreord _ _ _ _ u₂ ν y HEq.rfl HEq.rfl)))
          hrhs_iff) and_imp
    constructor
    · intro hall i j hij hidx x y hx hy
      let μ_i : SortVal A VarSort.numb :=
        mkNumb ⟨i.val, lt_of_lt_of_le i.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
      let μ_j : SortVal A VarSort.numb :=
        mkNumb ⟨j.val, lt_of_lt_of_le j.isLt ((numColours_le_card _).trans (Nat.le_succ _))⟩
      have h1 := hall μ_i μ_j ((hinner μ_i μ_j).1.mpr ⟨i.isLt, j.isLt, hij, hidx⟩)
      exact (hinner μ_i μ_j).2.mp h1 x y
        (hx.imp Eq.symm Eq.symm) (hy.imp Eq.symm Eq.symm)
    · intro hresp μ ν hant
      obtain ⟨hμ, hν, hij, hidx⟩ := (hinner μ ν).1.mp hant
      refine (hinner μ ν).2.mpr fun x y hx hy ↦
        hresp ⟨(numbFin μ).val, hμ⟩ ⟨(numbFin ν).val, hν⟩ hij hidx x y
          (hx.imp Eq.symm Eq.symm) (hy.imp Eq.symm Eq.symm)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · dsimp only [C]; simp only [h, ↓reduceDIte]
    exact congrArg (Subgroup.map (elemSinglePermEquiv A).toMonoidHom)
      (pbcgTower_zero h.isTotalPreord Z_loc)
  · intro lam
    ext τ
    dsimp only [C]
    constructor
    · rintro ⟨σ, hσ1, rfl⟩
      refine ⟨⟨σ, ⟨hσ1.1, fun i j hij hlt ↦ hσ1.2 i j hij (Nat.lt_succ_of_lt hlt)⟩, rfl⟩,
        (heval_mem lam σ).mpr fun i j hij heq ↦ hσ1.2 i j hij (heq ▸ Nat.lt_succ_self _)⟩
    · rintro ⟨⟨σ, hσ0, rfl⟩, hreal⟩
      have hresp := (heval_mem lam σ).mp hreal
      refine ⟨σ, ⟨hσ0.1, fun i j hij hlt ↦ ?_⟩, rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq
      · exact hσ0.2 i j hij hlt'
      · exact hresp i j hij heq
  · dsimp only [C]; rw [autTupleSubgroup_eq]
    congr 1
    ext σ
    rw [mem_autSubgroup_pbcg_iff h]
    have hcard_le : (colourPairFinset m).card ≤ n ^ (2 * k) := by
      have hp1 := (lem_pbcg_poly_index h.isTotalPreord Z_loc
        (fun i ↦ ((prop_wlog_abelian h).1 i).2)).1
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have h0 : (Fintype.card A) ^ 2 = 0 := by change n ^ 2 = 0; simp [hn0]
        have hc0 : (colourPairFinset m).card ≤ 0 := h0 ▸ hp1
        omega
      · exact hp1.trans (Nat.pow_le_pow_right hn_pos (by omega))
    exact ⟨fun ⟨hZ, hall⟩ ↦ ⟨hZ, fun i j hij ↦
        hall i j hij (lt_of_lt_of_le (colourPairIdx_lt_card hij) hcard_le)⟩,
      fun ⟨hZ, hall⟩ ↦ ⟨hZ, fun i j hij _ ↦ hall i j hij⟩⟩
  · intro lam
    dsimp only [C]
    rw [relIndex_map_mulEquiv (elemSinglePermEquiv A)]
    by_cases hlt : lam.val < (colourPairFinset m).card
    · exact le_of_lt ((lem_pbcg_poly_index h.isTotalPreord Z_loc
        (fun i ↦ ((prop_wlog_abelian h).1 i).2)).2 lam.val hlt)
    · have heq : pbcgTower h.isTotalPreord Z_loc (lam.val + 1) =
          pbcgTower h.isTotalPreord Z_loc lam.val := by
        ext σ
        refine ⟨fun ⟨hZ, h1⟩ ↦ ⟨hZ, fun i j hij hl ↦ h1 i j hij (Nat.lt_succ_of_lt hl)⟩,
          fun ⟨hZ, h1⟩ ↦ ⟨hZ, fun i j hij _ ↦
            h1 i j hij (lt_of_lt_of_le (colourPairIdx_lt_card hij) (Nat.le_of_not_lt hlt))⟩⟩
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [heq, Subgroup.relIndex_self]
      exact Nat.pos_of_ne_zero fun h0 ↦ by have := lam.isLt; omega

/-- **Theorem (`thm:pbcg`, `ColouredAut.tex:211-236`)**: `FPC` defines an ordered generating set
for the automorphism group `Aut(A)` across the class `oPBCG_k` for every `k : ℕ`. -/
theorem thm_pbcg (k : ℕ) :
    DefinesOrderedGenSet fpcLogic.{u, 0} (IsOPBCG k) [VarSort.elem]
      (fun A _ _ ↦ autTupleSubgroup (pbcgSig k) A) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨0, ⟨.falsum, falsum_isFrag⟩, fun A _ _ h ↦ ?_⟩
    have hempty : IsEmpty A := by
      refine ⟨fun x₀ ↦ ?_⟩
      let i₀ : Fin (numColours (pbcgPreord 0 A)) :=
        ⟨colourRank (pbcgPreord 0 A) x₀, colourRank_lt_numColours h.isTotalPreord x₀⟩
      have hpos : 0 < Nat.card (localPhiGroup 0 A i₀) := Nat.card_pos
      have hlt := h.card_local_lt i₀
      simp at hlt; omega
    exact subgroup_perm_eq_of_isEmpty hempty _ _
  · refine corol_use_of_ord_op _ _ _ _ _ (corol_centre_ordered k).2.2
      (pbcg_witnessesAccessibility hk_pos) fun A _ _ h x hx y hy ↦ ?_
    simp only [h, ↓reduceDIte] at hx hy
    rcases hx with ⟨σ, hσ, rfl⟩; rcases hy with ⟨τ, hτ, rfl⟩
    exact ((prop_wlog_abelian h).2.2.1 σ hσ τ hτ).map (elemSinglePermEquiv A).toMonoidHom

end MainTheorem

end Papers.arxiv_2609_00499
