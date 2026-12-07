module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.ArgCombinators

/-!
# Proof-to-Term Transformers

This module formalizes the recursive proof-to-term-transformer construction of Section 4.2 of
Sebastian Enqvist-Pyk, *From Herbrand schemes to functional interpretation*
(`arXiv:2603.14933`, `main.tex:972-1255`):

- `termTransformer` (`F^p_i`, `main.tex:972-1254`): recursive extraction of term transformers for
  every rule of `OneSidedProof` (using the `cut` indices `i - k` and `m + 1` matching Section 5.2,
  `main.tex:1349-1368`).
- `termTransformer_cast`, `termTransformer_freeIndVars_subset`, and `termTransformer_conv`,
  together with constructor equation lemmas for every `OneSidedProof` rule.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Proof-to-Term Transformer Extraction `F^p_i` (`main.tex:972-1254`) -/

/-- Recursive extraction of the term transformer `F^p_i` for every proof `p : OneSidedProof L Γ`
and index `i : Fin Γ.length` (`main.tex:972-1254`), parameterized by an arbitrary language constant
`c : L.Constants` providing closed inhabitants `E_A` via Proposition 1. -/
@[expose]
def termTransformer (c : L.Constants) {Γ : List (Formula L [])} :
    (p : OneSidedProof L Γ) → {Δ : List Ty} →
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])) →
    (i : Fin Γ.length) → Term L Δ (evidenceTy Γ[i])
  | .lem A, _, u, i =>
      let u0 : Term L _ (counterEvidenceTy A.not) := (u ⟨0, by simp⟩).castTy rfl
      let u1 : Term L _ (counterEvidenceTy A) := (u ⟨1, by simp⟩).castTy rfl
      if h0 : i.val = 0 then
        (Term.lam (U := counterEvidenceTy A.not) u1.weaken).castTy (by simp [h0]; rfl)
      else
        (u0.app u1).castTy (by
          have h1 : i.val = 1 := by
            have := i.isLt
            simp only [List.length_cons, List.length_nil] at this
            omega
          simp [h1])
  | @OneSidedProof.weak _ Γ A p0, _, u, i =>
      if h : i.val < Γ.length then
        (termTransformer c p0 (prefixArgs u) ⟨i.val, h⟩).castTy
          (by simp [List.getElem_append_left h])
      else
        (Term.inhabitant c (evidenceTy A)).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq])
  | @OneSidedProof.cut _ Γ Δ A p1 p2, _, u, i =>
      let u1 := leftArgs u
      let u2 := rightArgs u
      let h : Term L _ (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p1
          (snocArgs (fun j ↦ (u1 j).weaken) (.bvar .vz)) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp))
      let p2Last : Term L _ (evidenceTy A.not) :=
        (termTransformer c p2 (snocArgs u2 h) (lastIdx Δ A.not)).castTy
          (V := evidenceTy A.not) (by simp)
      if hi : i.val < Γ.length then
        (termTransformer c p1 (snocArgs u1 (p2Last.app h)) ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left hi])
      else
        have hj : i.val - Γ.length < Δ.length := by have := i.isLt; simp at this; omega
        (termTransformer c p2 (snocArgs u2 h) ⟨i.val - Γ.length, by simp; omega⟩).castTy (by
          have hge : Γ.length ≤ i.val := Nat.le_of_not_lt hi
          simp [List.getElem_append_right hge, List.getElem_append_left hj])
  | @OneSidedProof.contr _ Γ A p0, _, u, i =>
      let u0 := prefixArgs u
      let v := lastArg u
      let args := snoc2Args u0 v v
      if hi : i.val < Γ.length then
        (termTransformer c p0 args ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left hi])
      else
        let a1 : Term L _ (evidenceTy A) :=
          (termTransformer c p0 args ⟨Γ.length, by simp⟩).castTy (V := evidenceTy A) (by simp)
        let a2 : Term L _ (evidenceTy A) :=
          (termTransformer c p0 args ⟨Γ.length + 1, by simp⟩).castTy (V := evidenceTy A) (by simp)
        let W := winForm A a1 v
        (Term.ite W a1 a2).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq])
  | @OneSidedProof.ex _ Γ A t p0, _, u, i =>
      let u0 := prefixArgs u
      let v := lastArg u
      let h : Term L _ (counterEvidenceTy A.not) :=
        .lam (((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken)
            ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
          (lastIdx Γ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
          (by simp)).castTy (evidenceTy_subst0 A t))
      let wp : Term L _ (evidenceTy A.ex) := .pair t.liftClosed h
      if hi : i.val < Γ.length then
        let arg : Term L _ (counterEvidenceTy (A.subst0 t)) :=
          ((v.app wp).app h).castTy (counterEvidenceTy_subst0 A t).symm
        (termTransformer c p0 (snocArgs u0 arg) ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left hi])
      else
        wp.castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq])
  | @OneSidedProof.notEx _ Γ A α _ _ p0, _, u, i =>
      let u0 := prefixArgs u
      let v := lastArg u
      have hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
        simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      have hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
        simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      let y : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex) := .bvar .vz
      let body : Term L (evidenceTy A.ex :: _) (evidenceTy A.not) :=
        ((termTransformer c p0 (snocArgs (fun j ↦ (u0 j).weaken) (y.snd.castTy hCE))
          (lastIdx Γ (A.subst0 (.fvar α)).not)).castTy
          (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE
      let h : Term L _ (counterEvidenceTy A.ex) := .lam (body.substInd y.fst α)
      if hi : i.val < Γ.length then
        let vh := v.app h
        ((termTransformer c p0 (snocArgs u0 (vh.snd.castTy hCE))
          ⟨i.val, by simp; omega⟩).substInd vh.fst α).castTy
          (by simp [List.getElem_append_left hi])
      else
        (Term.lam (U := counterEvidenceTy A.ex.not) h.weaken).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]; rfl)
  | @OneSidedProof.or₁ _ Γ A B p0, _, u, i =>
      let u0 := prefixArgs u
      let v := lastArg u
      let q1 : Term L _ (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz)) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp))
      let q2 : Term L _ (counterEvidenceTy B.not) :=
        .lam (Term.inhabitant c (evidenceTy B))
      let q : Term L _ (evidenceTy (A.or B)) := .pair q1 q2
      if hi : i.val < Γ.length then
        (termTransformer c p0 (snocArgs u0 ((v.fst.app q.fst).app q.fst))
          ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left hi])
      else
        q.castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq])
  | @OneSidedProof.or₂ _ Γ A B p0, _, u, i =>
      let u0 := prefixArgs u
      let v := lastArg u
      let q1 : Term L _ (counterEvidenceTy A.not) :=
        .lam (Term.inhabitant c (evidenceTy A))
      let q2 : Term L _ (counterEvidenceTy B.not) :=
        .lam ((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz)) (lastIdx Γ B)).castTy
          (V := evidenceTy B) (by simp))
      let q : Term L _ (evidenceTy (A.or B)) := .pair q1 q2
      if hi : i.val < Γ.length then
        (termTransformer c p0 (snocArgs u0 ((v.snd.app q.snd).app q.snd))
          ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left hi])
      else
        q.castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq])
  | @OneSidedProof.notOr _ Γ Δ A B p1 p2, _, u, i =>
      let u1 := left3Args u
      let u2 := mid3Args u
      let w := last3Arg u
      let q1 : Term L _ (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
        .lam ((termTransformer c p1
          (snocArgs (fun j ↦ (u1 j).weaken) (.bvar .vz)) (lastIdx Γ A.not)).castTy
          (V := evidenceTy A.not) (by simp))
      let q2 : Term L _ (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
        .lam ((termTransformer c p2
          (snocArgs (fun j ↦ (u2 j).weaken) (.bvar .vz)) (lastIdx Δ B.not)).castTy
          (V := evidenceTy B.not) (by simp))
      let q : Term L _ (evidenceTy (A.or B).not) := .lam (.pair q1.weaken q2.weaken)
      let wqw : Term L _ (evidenceTy (A.or B)) := w.app (q.app w)
      if hi1 : i.val < Γ.length then
        (termTransformer c p1 (snocArgs u1 wqw.fst) ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.append_assoc, List.getElem_append_left hi1])
      else if hi2 : i.val < Γ.length + Δ.length then
        have hj : i.val - Γ.length < Δ.length := by omega
        (termTransformer c p2 (snocArgs u2 wqw.snd) ⟨i.val - Γ.length, by simp; omega⟩).castTy (by
          have hge : Γ.length ≤ i.val := Nat.le_of_not_lt hi1
          simp [List.getElem_append_right hge, List.getElem_append_left hj])
      else
        q.castTy (by
          have heq : i.val = Γ.length + Δ.length := by have := i.isLt; simp at this; omega
          simp [heq])
  | @OneSidedProof.notNot _ Γ A p0, _, u, i =>
      let u0 := prefixArgs u
      let v := lastArg u
      let q : Term L _ (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz)) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp))
      if hi : i.val < Γ.length then
        (termTransformer c p0 (snocArgs u0 ((v.app q).app q))
          ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left hi])
      else
        (Term.lam (U := counterEvidenceTy A.not.not) q.weaken).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]; rfl)
  | @OneSidedProof.exch _ Γ Δ σ hσ p0, _, u, i =>
      let u0 : ∀ j : Fin Γ.length, Term L _ (counterEvidenceTy Γ[j]) :=
        fun j ↦ (u (σ j)).castTy (by rw [hσ j])
      (termTransformer c p0 u0 (σ.symm i)).castTy (by
        have h := hσ (σ.symm i)
        simp only [σ.apply_symm_apply] at h
        rw [h])

/-! ### Cast, Free-Variable Bound, and `Conv`-Congruence of `termTransformer` -/

/-- `termTransformer` commutes with `OneSidedProof.cast`. -/
theorem termTransformer_cast (c : L.Constants) {Γ Δ : List (Formula L [])} (h : Γ = Δ)
    (p : OneSidedProof L Γ) {Ω : List Ty}
    (u : ∀ j : Fin Δ.length, Term L Ω (counterEvidenceTy Δ[j])) (i : Fin Δ.length) :
    termTransformer c (p.cast h) u i =
      (termTransformer c p (castArgs h.symm u) ⟨i.val, by rw [h]; exact i.isLt⟩).castTy
        (by cases h; rfl) := by
  cases h; rfl

private theorem lamLast_freeIndVars_of_ih {c : L.Constants} {Γ : List (Formula L [])}
    {A : Formula L []} {p : OneSidedProof L (Γ ++ [A])} {Δ : List Ty}
    (ih : ∀ {Ω} (w : ∀ j : Fin (Γ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ [A])[j]))
      (i : Fin (Γ ++ [A]).length),
      (termTransformer c p w i).freeIndVars ⊆
        p.freeVars ∪ Finset.univ.biUnion (fun j ↦ (w j).freeIndVars))
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])) :
    (Term.lam ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))).freeIndVars ⊆
      p.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := by
  intro x hx
  simp only [Term.freeIndVars, Term.castTy_freeIndVars] at hx
  rcases Finset.mem_union.mp (ih _ _ hx) with hp | hu
  · exact Finset.mem_union_left _ hp
  · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
    · rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨j, _, hj⟩
      rw [Term.freeIndVars_weaken] at hj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
    · simp [Term.freeIndVars] at hb

private theorem mem_freeIndVars_castTy {Γ : List Ty} {U V : Ty} {h : U = V} {t : Term L Γ U}
    {x : ℕ} (hx : x ∈ (t.castTy h).freeIndVars) : x ∈ t.freeIndVars :=
  Eq.mp (congrArg (x ∈ ·) (Term.castTy_freeIndVars h t)) hx

private theorem mem_freeIndVars_lam {Γ : List Ty} {U V : Ty} {t : Term L (U :: Γ) V}
    {x : ℕ} (hx : x ∈ (Term.lam t).freeIndVars) : x ∈ t.freeIndVars :=
  hx

private theorem mem_freeIndVars_weaken {Γ : List Ty} {W U : Ty} {t : Term L Γ U}
    {x : ℕ} (hx : x ∈ (t.weaken (W := W)).freeIndVars) : x ∈ t.freeIndVars :=
  Eq.mp (congrArg (x ∈ ·) (Term.freeIndVars_weaken t)) hx

/-- Free individual variables of `termTransformer c p u i` are bounded by `p.freeVars` and the
free variables of `u` (Condition (1) of Definition 1 when `p.freeVars = ∅`). -/
theorem termTransformer_freeIndVars_subset (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) {Δ : List Ty}
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])) (i : Fin Γ.length) :
    (termTransformer c p u i).freeIndVars ⊆
      p.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := by
  induction p generalizing Δ with
  | lem A =>
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨1, by simp⟩, Finset.mem_univ _,
          mem_freeIndVars_castTy
            (mem_freeIndVars_weaken (mem_freeIndVars_lam (mem_freeIndVars_castTy hx)))⟩)
    · have hx' := mem_freeIndVars_castTy hx
      rcases Finset.mem_union.mp hx' with h0 | h1
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨0, by simp⟩, Finset.mem_univ _, mem_freeIndVars_castTy h0⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨1, by simp⟩, Finset.mem_univ _, mem_freeIndVars_castTy h1⟩)
  | weak A p0 ih =>
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih (prefixArgs u) _ hx) with hp | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u hu)
    · simp [Term.freeIndVars_inhabitant] at hx
  | cut A p1 p2 ih1 ih2 =>
    let h : Term L Δ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p1
        (snocArgs (fun j ↦ (leftArgs u j).weaken) (.bvar .vz)) (lastIdx _ A)).castTy
        (V := evidenceTy A) (by simp))
    have hh : ∀ x ∈ h.freeIndVars,
        x ∈ p1.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := fun x hx ↦ by
      rcases Finset.mem_union.mp (lamLast_freeIndVars_of_ih ih1 (leftArgs u) hx) with h1 | hu
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (biUnion_leftArgs_subset u hu)
    have hp2 : ∀ j x, x ∈ (termTransformer c p2 (snocArgs (rightArgs u) h) j).freeIndVars →
        x ∈ p1.freeVars ∪ p2.freeVars ∪ Finset.univ.biUnion (fun k ↦ (u k).freeIndVars) := by
      intro j x hx
      rcases Finset.mem_union.mp (ih2 _ j hx) with h2 | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with h1 | h2
        · exact Finset.mem_union_right _ (biUnion_rightArgs_subset u h1)
        · rcases Finset.mem_union.mp (hh x h2) with ha | hb
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
          · exact Finset.mem_union_right _ hb
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih1 _ _ hx) with h1 | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
        · exact Finset.mem_union_right _ (biUnion_leftArgs_subset u ha)
        · rcases Finset.mem_union.mp hb with hb1 | hb2
          · rcases Finset.mem_union.mp (hp2 _ x (mem_freeIndVars_castTy hb1)) with h12 | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ h12)
            · exact Finset.mem_union_right _ hu'
          · rcases Finset.mem_union.mp (hh x hb2) with h1 | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
            · exact Finset.mem_union_right _ hu'
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (hp2 _ x hx) with h12 | hu'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h12)
      · exact Finset.mem_union_right _ hu'
  | contr A p0 ih =>
    have hsnoc : ∀ j x, x ∈ (termTransformer c p0
        (snoc2Args (prefixArgs u) (lastArg u) (lastArg u)) j).freeIndVars →
        x ∈ p0.freeVars ∪ Finset.univ.biUnion (fun k ↦ (u k).freeIndVars) := by
      intro j x hx
      rcases Finset.mem_union.mp (ih _ j hx) with hp | hu
      · exact Finset.mem_union_left _ hp
      · rcases Finset.mem_union.mp (biUnion_snoc2Args_subset _ _ _ hu) with h1 | h2
        · rcases Finset.mem_union.mp h1 with ha | hb
          · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u ha)
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hb)
        · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u h2)
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (hsnoc _ x hx) with hp | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · exact Finset.mem_union_right _ hu
    · simp only [Term.castTy_freeIndVars, Term.freeIndVars, Finset.mem_union] at hx
      rcases hx with (hW | ha1) | ha2
      · have hW' := winForm_freeIndVars_subset A _ (lastArg u) hW
        simp only [Term.castTy_freeIndVars, Finset.mem_union] at hW'
        rcases hW' with (hA | ha1) | hv
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hA)
        · rcases Finset.mem_union.mp (hsnoc _ x ha1) with hp | hu
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
          · exact Finset.mem_union_right _ hu
        · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hv)
      · rcases Finset.mem_union.mp (hsnoc _ x ha1) with hp | hu
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
        · exact Finset.mem_union_right _ hu
      · rcases Finset.mem_union.mp (hsnoc _ x ha2) with hp | hu
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
        · exact Finset.mem_union_right _ hu
  | ex A t p0 ih =>
    have hh : ∀ x ∈ (termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
        (lastIdx _ (A.subst0 t))).freeIndVars,
        x ∈ p0.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := by
      intro x hx
      rcases Finset.mem_union.mp (ih _ _ hx) with hp | hu
      · exact Finset.mem_union_left _ hp
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with h1 | h2
        · rw [Finset.mem_biUnion] at h1
          rcases h1 with ⟨j, _, hj⟩
          rw [Term.freeIndVars_weaken] at hj
          exact Finset.mem_union_right _
            (biUnion_prefixArgs_subset u (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩))
        · simp [Term.castTy_freeIndVars, Term.freeIndVars] at h2
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih _ _ hx) with hp | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
        · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u ha)
        · simp only [Term.castTy_freeIndVars, Term.freeIndVars, Term.freeIndVars_liftClosed,
            Finset.mem_union] at hb
          rcases hb with (hv | (ht | hh1)) | hh2
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hv)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)
          · rcases Finset.mem_union.mp (hh x hh1) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
            · exact Finset.mem_union_right _ hu'
          · rcases Finset.mem_union.mp (hh x hh2) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
            · exact Finset.mem_union_right _ hu'
    · rcases Finset.mem_union.mp (mem_freeIndVars_castTy hx) with ht | hh1
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Eq.mp (congrArg (x ∈ ·) (Term.freeIndVars_liftClosed _)) ht))
      · rcases Finset.mem_union.mp (hh x (mem_freeIndVars_castTy (mem_freeIndVars_castTy hh1))) with
          hp | hu'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
        · exact Finset.mem_union_right _ hu'
  | notEx A α _ _ p0 ih =>
    have hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
      simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
      simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hh : ∀ x ∈ ((((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          (((Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).snd).castTy hCE))
        (lastIdx _ (A.subst0 (.fvar α)).not)).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE).substInd
        (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α).freeIndVars,
        x ∈ p0.freeVars.erase α ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := by
      intro x hx
      rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset _ _ α hx) with h1 | h2
      · rw [Finset.mem_erase] at h1
        simp only [Term.castTy_freeIndVars] at h1
        rcases Finset.mem_union.mp (ih _ _ h1.2) with hp | hu
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, hp⟩)
        · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
          · rw [Finset.mem_biUnion] at ha
            rcases ha with ⟨j, _, hj⟩
            rw [Term.freeIndVars_weaken] at hj
            exact Finset.mem_union_right _
              (biUnion_prefixArgs_subset u (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩))
          · exact False.elim (Finset.notMem_empty x (mem_freeIndVars_castTy hb))
      · exact False.elim (Finset.notMem_empty x h2)
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · have hx' := mem_freeIndVars_castTy hx
      rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset _ _ α hx') with h1 | h2
      · rw [Finset.mem_erase] at h1
        rcases Finset.mem_union.mp (ih _ _ h1.2) with hp | hu
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1.1, hp⟩))
        · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
          · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u ha)
          · rcases Finset.mem_union.mp (mem_freeIndVars_castTy hb) with hv | hh1
            · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hv)
            · rcases Finset.mem_union.mp (hh x hh1) with hp | hu'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
              · exact Finset.mem_union_right _ hu'
      · rcases Finset.mem_union.mp h2 with hv | hh1
        · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hv)
        · rcases Finset.mem_union.mp (hh x hh1) with hp | hu'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
          · exact Finset.mem_union_right _ hu'
    · rcases Finset.mem_union.mp
        (hh x (mem_freeIndVars_lam
          (mem_freeIndVars_weaken (mem_freeIndVars_lam (mem_freeIndVars_castTy hx))))) with
        hp | hu'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · exact Finset.mem_union_right _ hu'
  | or₁ A B p0 ih =>
    have hq : ∀ x ∈ (Term.lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz)) (lastIdx _ A)).castTy
        (V := evidenceTy A) (by simp))).freeIndVars,
        x ∈ p0.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := fun x hx ↦ by
      rcases Finset.mem_union.mp (lamLast_freeIndVars_of_ih ih (prefixArgs u) hx) with hp | hu
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u hu)
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih _ _ hx) with hp | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
        · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u ha)
        · simp only [Term.freeIndVars, Term.freeIndVars_inhabitant, Finset.union_empty,
            Finset.mem_union] at hb
          rcases hb with (hv | hq1) | hq2
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hv)
          · rcases Finset.mem_union.mp (hq x hq1) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
            · exact Finset.mem_union_right _ hu'
          · rcases Finset.mem_union.mp (hq x hq2) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
            · exact Finset.mem_union_right _ hu'
    · rcases Finset.mem_union.mp (mem_freeIndVars_castTy hx) with hq1 | hq2
      · rcases Finset.mem_union.mp (hq x hq1) with hp | hu'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
        · exact Finset.mem_union_right _ hu'
      · simp [Term.freeIndVars, Term.freeIndVars_inhabitant] at hq2
  | or₂ A B p0 ih =>
    have hq : ∀ x ∈ (Term.lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz)) (lastIdx _ B)).castTy
        (V := evidenceTy B) (by simp))).freeIndVars,
        x ∈ p0.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := fun x hx ↦ by
      rcases Finset.mem_union.mp (lamLast_freeIndVars_of_ih ih (prefixArgs u) hx) with hp | hu
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u hu)
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih _ _ hx) with hp | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
        · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u ha)
        · simp only [Term.freeIndVars, Term.freeIndVars_inhabitant, Finset.empty_union,
            Finset.mem_union] at hb
          rcases hb with (hv | hq1) | hq2
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hv)
          · rcases Finset.mem_union.mp (hq x hq1) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
            · exact Finset.mem_union_right _ hu'
          · rcases Finset.mem_union.mp (hq x hq2) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
            · exact Finset.mem_union_right _ hu'
    · rcases Finset.mem_union.mp (mem_freeIndVars_castTy hx) with hq1 | hq2
      · simp [Term.freeIndVars, Term.freeIndVars_inhabitant] at hq1
      · rcases Finset.mem_union.mp (hq x hq2) with hp | hu'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
        · exact Finset.mem_union_right _ hu'
  | notOr A B p1 p2 ih1 ih2 =>
    have hq1 : ∀ x ∈ (Term.lam ((termTransformer c p1
        (snocArgs (fun j ↦ (left3Args u j).weaken) (.bvar .vz)) (lastIdx _ A.not)).castTy
        (V := evidenceTy A.not) (by simp))).freeIndVars,
        x ∈ p1.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := fun x hx ↦ by
      rcases Finset.mem_union.mp (lamLast_freeIndVars_of_ih ih1 (left3Args u) hx) with hp | hu
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _
          (biUnion_prefixArgs_subset u (biUnion_leftArgs_subset (prefixArgs u) hu))
    have hq2 : ∀ x ∈ (Term.lam ((termTransformer c p2
        (snocArgs (fun j ↦ (mid3Args u j).weaken) (.bvar .vz)) (lastIdx _ B.not)).castTy
        (V := evidenceTy B.not) (by simp))).freeIndVars,
        x ∈ p2.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := fun x hx ↦ by
      rcases Finset.mem_union.mp (lamLast_freeIndVars_of_ih ih2 (mid3Args u) hx) with hp | hu
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _
          (biUnion_prefixArgs_subset u (biUnion_rightArgs_subset (prefixArgs u) hu))
    have hq : ∀ x,
        (x ∈ ((Term.lam ((termTransformer c p1
          (snocArgs (fun j ↦ (left3Args u j).weaken) (.bvar .vz)) (lastIdx _ A.not)).castTy
          (V := evidenceTy A.not) (by simp))).weaken
          (W := counterEvidenceTy (A.or B).not)).freeIndVars ∨
         x ∈ ((Term.lam ((termTransformer c p2
          (snocArgs (fun j ↦ (mid3Args u j).weaken) (.bvar .vz)) (lastIdx _ B.not)).castTy
          (V := evidenceTy B.not) (by simp))).weaken
          (W := counterEvidenceTy (A.or B).not)).freeIndVars) →
        x ∈ p1.freeVars ∪ p2.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := by
      intro x hx
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (hq1 x (mem_freeIndVars_weaken h1)) with hp | hu
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
        · exact Finset.mem_union_right _ hu
      · rcases Finset.mem_union.mp (hq2 x (mem_freeIndVars_weaken h2)) with hp | hu
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
        · exact Finset.mem_union_right _ hu
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih1 _ _ hx) with hp | hu
      · simp [hp]
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
        · exact Finset.mem_union_right _
            (biUnion_prefixArgs_subset u (biUnion_leftArgs_subset (prefixArgs u) ha))
        · simp only [Term.freeIndVars, Finset.mem_union] at hb
          rcases hb with hw | (hq' | hw2)
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hw)
          · rcases Finset.mem_union.mp (hq x hq') with h12 | hu'
            · simp [Finset.mem_union] at h12 ⊢; tauto
            · exact Finset.mem_union_right _ hu'
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hw2)
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih2 _ _ hx) with hp | hu
      · simp [hp]
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
        · exact Finset.mem_union_right _
            (biUnion_prefixArgs_subset u (biUnion_rightArgs_subset (prefixArgs u) ha))
        · simp only [Term.freeIndVars, Finset.mem_union] at hb
          rcases hb with hw | (hq' | hw2)
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hw)
          · rcases Finset.mem_union.mp (hq x hq') with h12 | hu'
            · simp [Finset.mem_union] at h12 ⊢; tauto
            · exact Finset.mem_union_right _ hu'
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hw2)
    · rcases Finset.mem_union.mp (hq x (Finset.mem_union.mp (mem_freeIndVars_castTy hx))) with
        h12 | hu'
      · simp [Finset.mem_union] at h12 ⊢; tauto
      · exact Finset.mem_union_right _ hu'
  | notNot A p0 ih =>
    have hq : ∀ x ∈ (Term.lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz)) (lastIdx _ A)).castTy
        (V := evidenceTy A) (by simp))).freeIndVars,
        x ∈ p0.freeVars ∪ Finset.univ.biUnion (fun j ↦ (u j).freeIndVars) := fun x hx ↦ by
      rcases Finset.mem_union.mp (lamLast_freeIndVars_of_ih ih (prefixArgs u) hx) with hp | hu
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u hu)
    intro x hx
    simp only [termTransformer] at hx
    split_ifs at hx
    · simp only [Term.castTy_freeIndVars] at hx
      rcases Finset.mem_union.mp (ih _ _ hx) with hp | hu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu) with ha | hb
        · exact Finset.mem_union_right _ (biUnion_prefixArgs_subset u ha)
        · simp only [Term.freeIndVars, Finset.mem_union] at hb
          rcases hb with (hv | hq1) | hq2
          · exact Finset.mem_union_right _ (lastArg_freeIndVars_subset u hv)
          · rcases Finset.mem_union.mp (hq x hq1) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
            · exact Finset.mem_union_right _ hu'
          · rcases Finset.mem_union.mp (hq x hq2) with hp | hu'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
            · exact Finset.mem_union_right _ hu'
    · rcases Finset.mem_union.mp
        (hq x (mem_freeIndVars_weaken (mem_freeIndVars_lam (mem_freeIndVars_castTy hx)))) with
        hp | hu'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
      · exact Finset.mem_union_right _ hu'
  | exch σ hσ p0 ih =>
    intro x hx
    simp only [termTransformer, Term.castTy_freeIndVars] at hx
    rcases Finset.mem_union.mp (ih _ _ hx) with hp | hu
    · exact Finset.mem_union_left _ hp
    · rw [Finset.mem_biUnion] at hu
      rcases hu with ⟨j, _, hj⟩
      simp only [Term.castTy_freeIndVars] at hj
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ j, Finset.mem_univ _, hj⟩)

/-- Condition (2) of Definition 1: `termTransformer` respects `Conv` on all input arguments. -/
theorem termTransformer_conv (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) {Δ : List Ty}
    {u v : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])}
    (huv : ∀ j, Conv (u j) (v j)) (i : Fin Γ.length) :
    Conv (termTransformer c p u i) (termTransformer c p v i) := by
  induction p generalizing Δ with
  | lem A =>
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (Conv.lam (Conv.weaken (Conv.castTy _ (huv ⟨1, by simp⟩))))
    · exact Conv.castTy _ (Conv.app (Conv.castTy _ (huv ⟨0, by simp⟩))
        (Conv.castTy _ (huv ⟨1, by simp⟩)))
  | weak A p0 ih =>
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (ih (fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)) _)
    · exact .refl _
  | cut A p1 p2 ih1 ih2 =>
    have hu1 : ∀ j, Conv (leftArgs u j) (leftArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)
    have hu2 : ∀ j, Conv (rightArgs u j) (rightArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨_ + j.val, by simp⟩)
    have hh : Conv
        (Term.lam ((termTransformer c p1 (snocArgs (fun j ↦ (leftArgs u j).weaken) (.bvar .vz))
          (lastIdx _ A)).castTy (V := evidenceTy A) (by simp)))
        (Term.lam ((termTransformer c p1 (snocArgs (fun j ↦ (leftArgs v j).weaken) (.bvar .vz))
          (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))) :=
      Conv.lam (Conv.castTy (V := evidenceTy A) (by simp)
        (ih1 (snocArgs_conv (fun j ↦ Conv.weaken (hu1 j)) (.refl _)) (lastIdx _ A)))
    simp only [termTransformer]
    split_ifs
    · have hp2 := Conv.castTy (V := evidenceTy A.not) (by simp)
        (ih2 (snocArgs_conv hu2 hh) (lastIdx _ A.not))
      exact Conv.castTy _ (ih1 (snocArgs_conv hu1 (Conv.app hp2 hh)) _)
    · exact Conv.castTy _ (ih2 (snocArgs_conv hu2 hh) _)
  | @contr Γ A p0 ih =>
    have hu0 : ∀ j, Conv (prefixArgs u j) (prefixArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)
    have hlast : Conv (lastArg u) (lastArg v) := Conv.castTy _ (huv (lastIdx _ A))
    have hargs := snoc2Args_conv hu0 hlast hlast
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (ih hargs _)
    · have ha1 := Conv.castTy (V := evidenceTy A) (by simp) (ih hargs ⟨Γ.length, by simp⟩)
      have ha2 := Conv.castTy (V := evidenceTy A) (by simp) (ih hargs ⟨Γ.length + 1, by simp⟩)
      exact Conv.castTy _ (Conv.ite (propConv_winForm A ha1 hlast) ha1 ha2)
  | ex A t p0 ih =>
    have hu0 : ∀ j, Conv (prefixArgs u j) (prefixArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)
    have hlast : Conv (lastArg u) (lastArg v) := Conv.castTy _ (huv (lastIdx _ A.ex))
    have hh : Conv
        (Term.lam (((termTransformer c p0
          (snocArgs (fun j ↦ (prefixArgs u j).weaken)
            ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
          (lastIdx _ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
          (by simp)).castTy (evidenceTy_subst0 A t)))
        (Term.lam (((termTransformer c p0
          (snocArgs (fun j ↦ (prefixArgs v j).weaken)
            ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
          (lastIdx _ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
          (by simp)).castTy (evidenceTy_subst0 A t))) :=
      Conv.lam (Conv.castTy (evidenceTy_subst0 A t)
        (Conv.castTy (V := evidenceTy (A.subst0 t)) (by simp)
          (ih (snocArgs_conv (fun j ↦ Conv.weaken (hu0 j)) (.refl _)) (lastIdx _ (A.subst0 t)))))
    have hwp := Conv.pair (.refl t.liftClosed) hh
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (ih (snocArgs_conv hu0
        (Conv.castTy _ (Conv.app (Conv.app hlast hwp) hh))) _)
    · exact Conv.castTy _ hwp
  | notEx A α _ _ p0 ih =>
    have hu0 : ∀ j, Conv (prefixArgs u j) (prefixArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)
    have hlast : Conv (lastArg u) (lastArg v) := Conv.castTy _ (huv (lastIdx _ A.ex.not))
    have hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
      simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
      simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hh : Conv
        (Term.lam ((((termTransformer c p0
          (snocArgs (fun j ↦ (prefixArgs u j).weaken)
            (((Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).snd).castTy hCE))
          (lastIdx _ (A.subst0 (.fvar α)).not)).castTy
          (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE).substInd
          (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α))
        (Term.lam ((((termTransformer c p0
          (snocArgs (fun j ↦ (prefixArgs v j).weaken)
            (((Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).snd).castTy hCE))
          (lastIdx _ (A.subst0 (.fvar α)).not)).castTy
          (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE).substInd
          (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α)) :=
      Conv.lam (Conv.substInd
        (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α
        (Conv.castTy hE (Conv.castTy (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)
          (ih (snocArgs_conv (fun j ↦ Conv.weaken (hu0 j)) (.refl _))
            (lastIdx _ (A.subst0 (.fvar α)).not)))))
    simp only [termTransformer]
    split_ifs
    · have hvh := Conv.app hlast hh
      exact Conv.castTy _ (Conv.substInd_both α
        (ih (snocArgs_conv hu0 (Conv.castTy _ (Conv.snd hvh))) _) (Conv.fst hvh))
    · exact Conv.castTy _ (Conv.lam (Conv.weaken hh))
  | or₁ A B p0 ih =>
    have hu0 : ∀ j, Conv (prefixArgs u j) (prefixArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)
    have hlast : Conv (lastArg u) (lastArg v) := Conv.castTy _ (huv (lastIdx _ (A.or B)))
    have hq1 : Conv
        (Term.lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
          (lastIdx _ A)).castTy (V := evidenceTy A) (by simp)))
        (Term.lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs v j).weaken) (.bvar .vz))
          (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))) :=
      Conv.lam (Conv.castTy (V := evidenceTy A) (by simp)
        (ih (snocArgs_conv (fun j ↦ Conv.weaken (hu0 j)) (.refl _)) (lastIdx _ A)))
    have hq := Conv.pair hq1
      (.refl (Term.lam (U := counterEvidenceTy B) (Term.inhabitant c (evidenceTy B))))
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (ih (snocArgs_conv hu0
        (Conv.app (Conv.app (Conv.fst hlast) (Conv.fst hq)) (Conv.fst hq))) _)
    · exact Conv.castTy _ hq
  | or₂ A B p0 ih =>
    have hu0 : ∀ j, Conv (prefixArgs u j) (prefixArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)
    have hlast : Conv (lastArg u) (lastArg v) := Conv.castTy _ (huv (lastIdx _ (A.or B)))
    have hq2 : Conv
        (Term.lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
          (lastIdx _ B)).castTy (V := evidenceTy B) (by simp)))
        (Term.lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs v j).weaken) (.bvar .vz))
          (lastIdx _ B)).castTy (V := evidenceTy B) (by simp))) :=
      Conv.lam (Conv.castTy (V := evidenceTy B) (by simp)
        (ih (snocArgs_conv (fun j ↦ Conv.weaken (hu0 j)) (.refl _)) (lastIdx _ B)))
    have hq := Conv.pair
      (.refl (Term.lam (U := counterEvidenceTy A) (Term.inhabitant c (evidenceTy A)))) hq2
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (ih (snocArgs_conv hu0
        (Conv.app (Conv.app (Conv.snd hlast) (Conv.snd hq)) (Conv.snd hq))) _)
    · exact Conv.castTy _ hq
  | notOr A B p1 p2 ih1 ih2 =>
    have hu1 : ∀ j, Conv (left3Args u j) (left3Args v j) :=
      fun j ↦ Conv.castTy _ (Conv.castTy _ (huv ⟨j.val, by simp; omega⟩))
    have hu2 : ∀ j, Conv (mid3Args u j) (mid3Args v j) :=
      fun j ↦ Conv.castTy _ (Conv.castTy _ (huv ⟨_ + j.val, by simp; omega⟩))
    have hw : Conv (last3Arg u) (last3Arg v) := Conv.castTy _ (huv (lastIdx _ (A.or B).not))
    have hq1 : Conv
        (Term.lam ((termTransformer c p1 (snocArgs (fun j ↦ (left3Args u j).weaken) (.bvar .vz))
          (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp)))
        (Term.lam ((termTransformer c p1 (snocArgs (fun j ↦ (left3Args v j).weaken) (.bvar .vz))
          (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp))) :=
      Conv.lam (Conv.castTy (V := evidenceTy A.not) (by simp)
        (ih1 (snocArgs_conv (fun j ↦ Conv.weaken (hu1 j)) (.refl _)) (lastIdx _ A.not)))
    have hq2 : Conv
        (Term.lam ((termTransformer c p2 (snocArgs (fun j ↦ (mid3Args u j).weaken) (.bvar .vz))
          (lastIdx _ B.not)).castTy (V := evidenceTy B.not) (by simp)))
        (Term.lam ((termTransformer c p2 (snocArgs (fun j ↦ (mid3Args v j).weaken) (.bvar .vz))
          (lastIdx _ B.not)).castTy (V := evidenceTy B.not) (by simp))) :=
      Conv.lam (Conv.castTy (V := evidenceTy B.not) (by simp)
        (ih2 (snocArgs_conv (fun j ↦ Conv.weaken (hu2 j)) (.refl _)) (lastIdx _ B.not)))
    have hq := Conv.lam (Conv.pair
      (Conv.weaken (W := counterEvidenceTy (A.or B).not) hq1)
      (Conv.weaken (W := counterEvidenceTy (A.or B).not) hq2))
    have hwqw := Conv.app hw (Conv.app hq hw)
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (ih1 (snocArgs_conv hu1 (Conv.fst hwqw)) _)
    · exact Conv.castTy _ (ih2 (snocArgs_conv hu2 (Conv.snd hwqw)) _)
    · exact Conv.castTy _ hq
  | notNot A p0 ih =>
    have hu0 : ∀ j, Conv (prefixArgs u j) (prefixArgs v j) :=
      fun j ↦ Conv.castTy _ (huv ⟨j.val, by simp; omega⟩)
    have hlast : Conv (lastArg u) (lastArg v) := Conv.castTy _ (huv (lastIdx _ A.not.not))
    have hq : Conv
        (Term.lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
          (lastIdx _ A)).castTy (V := evidenceTy A) (by simp)))
        (Term.lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs v j).weaken) (.bvar .vz))
          (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))) :=
      Conv.lam (Conv.castTy (V := evidenceTy A) (by simp)
        (ih (snocArgs_conv (fun j ↦ Conv.weaken (hu0 j)) (.refl _)) (lastIdx _ A)))
    simp only [termTransformer]
    split_ifs
    · exact Conv.castTy _ (ih (snocArgs_conv hu0 (Conv.app (Conv.app hlast hq) hq)) _)
    · exact Conv.castTy _ (Conv.lam (Conv.weaken hq))
  | exch σ hσ p0 ih =>
    simp only [termTransformer]
    exact Conv.castTy _ (ih (fun j ↦ Conv.castTy _ (huv (σ j))) _)

/-! ### Constructor Equations for `termTransformer` -/

/-- Constructor equation of `termTransformer` on a `lem` axiom. -/
theorem termTransformer_lem (c : L.Constants) (A : Formula L []) {Δ : List Ty}
    (u : ∀ j : Fin [A.not, A].length, Term L Δ (counterEvidenceTy [A.not, A][j]))
    (i : Fin [A.not, A].length) :
    termTransformer c (.lem A) u i =
      let u0 : Term L Δ (counterEvidenceTy A.not) := (u ⟨0, by simp⟩).castTy rfl
      let u1 : Term L Δ (counterEvidenceTy A) := (u ⟨1, by simp⟩).castTy rfl
      if h0 : i.val = 0 then
        (Term.lam (U := counterEvidenceTy A.not) u1.weaken).castTy (by simp [h0]; rfl)
      else
        (u0.app u1).castTy (by
          have h1 : i.val = 1 := by
            have := i.isLt
            simp only [List.length_cons, List.length_nil] at this
            omega
          simp [h1]) := rfl

/-- Constructor equation of `termTransformer` on a `weak` rule. -/
theorem termTransformer_weak (c : L.Constants) {Γ : List (Formula L [])} (A : Formula L [])
    (p0 : OneSidedProof L Γ) {Δ : List Ty}
    (u : ∀ j : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[j]))
    (i : Fin (Γ ++ [A]).length) :
    termTransformer c (.weak A p0) u i =
      if h : i.val < Γ.length then
        (termTransformer c p0 (prefixArgs u) ⟨i.val, h⟩).castTy
          (by simp [List.getElem_append_left h])
      else
        (Term.inhabitant c (evidenceTy A)).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]) := rfl

/-- Constructor equation of `termTransformer` on a `cut` rule. -/
theorem termTransformer_cut (c : L.Constants) {Γ Δ : List (Formula L [])} (A : Formula L [])
    (p1 : OneSidedProof L (Γ ++ [A])) (p2 : OneSidedProof L (Δ ++ [A.not])) {Ω : List Ty}
    (u : ∀ j : Fin (Γ ++ Δ).length, Term L Ω (counterEvidenceTy (Γ ++ Δ)[j]))
    (i : Fin (Γ ++ Δ).length) :
    termTransformer c (.cut A p1 p2) u i =
      let u1 := leftArgs u
      let u2 := rightArgs u
      let h : Term L Ω (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p1
          (snocArgs (fun j ↦ (u1 j).weaken) (.bvar .vz)) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp))
      let p2Last : Term L Ω (evidenceTy A.not) :=
        (termTransformer c p2 (snocArgs u2 h) (lastIdx Δ A.not)).castTy
          (V := evidenceTy A.not) (by simp)
      if hi : i.val < Γ.length then
        (termTransformer c p1 (snocArgs u1 (p2Last.app h)) ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left hi])
      else
        have hj : i.val - Γ.length < Δ.length := by have := i.isLt; simp at this; omega
        (termTransformer c p2 (snocArgs u2 h) ⟨i.val - Γ.length, by simp; omega⟩).castTy (by
          have hge : Γ.length ≤ i.val := Nat.le_of_not_lt hi
          simp [List.getElem_append_right hge, List.getElem_append_left hj]) := rfl

/-- Constructor equation of `termTransformer` on a `contr` rule. -/
theorem termTransformer_contr (c : L.Constants) {Γ : List (Formula L [])} (A : Formula L [])
    (p0 : OneSidedProof L (Γ ++ [A, A])) {Δ : List Ty}
    (u : ∀ j : Fin (Γ ++ [A]).length, Term L Δ (counterEvidenceTy (Γ ++ [A])[j]))
    (i : Fin (Γ ++ [A]).length) :
    termTransformer c (.contr A p0) u i =
      let u0 := prefixArgs u
      let v := lastArg u
      let args := snoc2Args u0 v v
      if hi : i.val < Γ.length then
        (termTransformer c p0 args ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left hi])
      else
        let a1 : Term L Δ (evidenceTy A) :=
          (termTransformer c p0 args ⟨Γ.length, by simp⟩).castTy (V := evidenceTy A) (by simp)
        let a2 : Term L Δ (evidenceTy A) :=
          (termTransformer c p0 args ⟨Γ.length + 1, by simp⟩).castTy (V := evidenceTy A) (by simp)
        let W := winForm A a1 v
        (Term.ite W a1 a2).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]) := rfl

/-- Constructor equation of `termTransformer` on an `ex` rule. -/
theorem termTransformer_ex (c : L.Constants) {Γ : List (Formula L [])} (A : Formula L [.iota])
    (t : Term L [] .iota) (p0 : OneSidedProof L (Γ ++ [A.subst0 t])) {Δ : List Ty}
    (u : ∀ j : Fin (Γ ++ [A.ex]).length, Term L Δ (counterEvidenceTy (Γ ++ [A.ex])[j]))
    (i : Fin (Γ ++ [A.ex]).length) :
    termTransformer c (.ex A t p0) u i =
      let u0 := prefixArgs u
      let v := lastArg u
      let h : Term L Δ (counterEvidenceTy A.not) :=
        .lam (((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken)
            ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
          (lastIdx Γ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
          (by simp)).castTy (evidenceTy_subst0 A t))
      let wp : Term L Δ (evidenceTy A.ex) := .pair t.liftClosed h
      if hi : i.val < Γ.length then
        let arg : Term L Δ (counterEvidenceTy (A.subst0 t)) :=
          ((v.app wp).app h).castTy (counterEvidenceTy_subst0 A t).symm
        (termTransformer c p0 (snocArgs u0 arg) ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.getElem_append_left hi])
      else
        wp.castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]) := rfl

/-- Constructor equation of `termTransformer` on a `notEx` rule. -/
theorem termTransformer_notEx (c : L.Constants) {Γ : List (Formula L [])} (A : Formula L [.iota])
    (α : ℕ) (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p0 : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not])) {Δ : List Ty}
    (u : ∀ j : Fin (Γ ++ [A.ex.not]).length, Term L Δ (counterEvidenceTy (Γ ++ [A.ex.not])[j]))
    (i : Fin (Γ ++ [A.ex.not]).length) :
    termTransformer c (.notEx A α hΓ hA p0) u i =
      let u0 := prefixArgs u
      let v := lastArg u
      have hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
        simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      have hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
        simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
      let y : Term L (evidenceTy A.ex :: Δ) (evidenceTy A.ex) := .bvar .vz
      let body : Term L (evidenceTy A.ex :: Δ) (evidenceTy A.not) :=
        ((termTransformer c p0 (snocArgs (fun j ↦ (u0 j).weaken) (y.snd.castTy hCE))
          (lastIdx Γ (A.subst0 (.fvar α)).not)).castTy
          (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE
      let h : Term L Δ (counterEvidenceTy A.ex) := .lam (body.substInd y.fst α)
      if hi : i.val < Γ.length then
        let vh := v.app h
        ((termTransformer c p0 (snocArgs u0 (vh.snd.castTy hCE))
          ⟨i.val, by simp; omega⟩).substInd vh.fst α).castTy
          (by simp [List.getElem_append_left hi])
      else
        (Term.lam (U := counterEvidenceTy A.ex.not) h.weaken).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]; rfl) := rfl

/-- Constructor equation of `termTransformer` on an `or₁` rule. -/
theorem termTransformer_or₁ (c : L.Constants) {Γ : List (Formula L [])} (A B : Formula L [])
    (p0 : OneSidedProof L (Γ ++ [A])) {Δ : List Ty}
    (u : ∀ j : Fin (Γ ++ [A.or B]).length, Term L Δ (counterEvidenceTy (Γ ++ [A.or B])[j]))
    (i : Fin (Γ ++ [A.or B]).length) :
    termTransformer c (.or₁ A B p0) u i =
      let u0 := prefixArgs u
      let v := lastArg u
      let q1 : Term L Δ (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz)) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp))
      let q2 : Term L Δ (counterEvidenceTy B.not) :=
        .lam (Term.inhabitant c (evidenceTy B))
      let q : Term L Δ (evidenceTy (A.or B)) := .pair q1 q2
      if hi : i.val < Γ.length then
        (termTransformer c p0 (snocArgs u0 ((v.fst.app q.fst).app q.fst))
          ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left hi])
      else
        q.castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]) := rfl

/-- Constructor equation of `termTransformer` on an `or₂` rule. -/
theorem termTransformer_or₂ (c : L.Constants) {Γ : List (Formula L [])} (A B : Formula L [])
    (p0 : OneSidedProof L (Γ ++ [B])) {Δ : List Ty}
    (u : ∀ j : Fin (Γ ++ [A.or B]).length, Term L Δ (counterEvidenceTy (Γ ++ [A.or B])[j]))
    (i : Fin (Γ ++ [A.or B]).length) :
    termTransformer c (.or₂ A B p0) u i =
      let u0 := prefixArgs u
      let v := lastArg u
      let q1 : Term L Δ (counterEvidenceTy A.not) :=
        .lam (Term.inhabitant c (evidenceTy A))
      let q2 : Term L Δ (counterEvidenceTy B.not) :=
        .lam ((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz)) (lastIdx Γ B)).castTy
          (V := evidenceTy B) (by simp))
      let q : Term L Δ (evidenceTy (A.or B)) := .pair q1 q2
      if hi : i.val < Γ.length then
        (termTransformer c p0 (snocArgs u0 ((v.snd.app q.snd).app q.snd))
          ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left hi])
      else
        q.castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]) := rfl

/-- Constructor equation of `termTransformer` on a `notOr` rule. -/
theorem termTransformer_notOr (c : L.Constants) {Γ Δ : List (Formula L [])} (A B : Formula L [])
    (p1 : OneSidedProof L (Γ ++ [A.not])) (p2 : OneSidedProof L (Δ ++ [B.not])) {Ω : List Ty}
    (u : ∀ j : Fin (Γ ++ Δ ++ [(A.or B).not]).length,
      Term L Ω (counterEvidenceTy (Γ ++ Δ ++ [(A.or B).not])[j]))
    (i : Fin (Γ ++ Δ ++ [(A.or B).not]).length) :
    termTransformer c (.notOr A B p1 p2) u i =
      let u1 := left3Args u
      let u2 := mid3Args u
      let w := last3Arg u
      let q1 : Term L Ω (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
        .lam ((termTransformer c p1
          (snocArgs (fun j ↦ (u1 j).weaken) (.bvar .vz)) (lastIdx Γ A.not)).castTy
          (V := evidenceTy A.not) (by simp))
      let q2 : Term L Ω (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
        .lam ((termTransformer c p2
          (snocArgs (fun j ↦ (u2 j).weaken) (.bvar .vz)) (lastIdx Δ B.not)).castTy
          (V := evidenceTy B.not) (by simp))
      let q : Term L Ω (evidenceTy (A.or B).not) := .lam (.pair q1.weaken q2.weaken)
      let wqw : Term L Ω (evidenceTy (A.or B)) := w.app (q.app w)
      if hi1 : i.val < Γ.length then
        (termTransformer c p1 (snocArgs u1 wqw.fst) ⟨i.val, by simp; omega⟩).castTy
          (by simp [List.append_assoc, List.getElem_append_left hi1])
      else if hi2 : i.val < Γ.length + Δ.length then
        have hj : i.val - Γ.length < Δ.length := by omega
        (termTransformer c p2 (snocArgs u2 wqw.snd) ⟨i.val - Γ.length, by simp; omega⟩).castTy (by
          have hge : Γ.length ≤ i.val := Nat.le_of_not_lt hi1
          simp [List.getElem_append_right hge, List.getElem_append_left hj])
      else
        q.castTy (by
          have heq : i.val = Γ.length + Δ.length := by have := i.isLt; simp at this; omega
          simp [heq]) := rfl

/-- Constructor equation of `termTransformer` on a `notNot` rule. -/
theorem termTransformer_notNot (c : L.Constants) {Γ : List (Formula L [])} (A : Formula L [])
    (p0 : OneSidedProof L (Γ ++ [A])) {Δ : List Ty}
    (u : ∀ j : Fin (Γ ++ [A.not.not]).length, Term L Δ (counterEvidenceTy (Γ ++ [A.not.not])[j]))
    (i : Fin (Γ ++ [A.not.not]).length) :
    termTransformer c (.notNot A p0) u i =
      let u0 := prefixArgs u
      let v := lastArg u
      let q : Term L Δ (counterEvidenceTy A.not) :=
        .lam ((termTransformer c p0
          (snocArgs (fun j ↦ (u0 j).weaken) (.bvar .vz)) (lastIdx Γ A)).castTy
          (V := evidenceTy A) (by simp))
      if hi : i.val < Γ.length then
        (termTransformer c p0 (snocArgs u0 ((v.app q).app q))
          ⟨i.val, by simp; omega⟩).castTy (by simp [List.getElem_append_left hi])
      else
        (Term.lam (U := counterEvidenceTy A.not.not) q.weaken).castTy (by
          have heq : i.val = Γ.length := by have := i.isLt; simp at this; omega
          simp [heq]; rfl) := rfl

/-- Constructor equation of `termTransformer` on an `exch` rule. -/
theorem termTransformer_exch (c : L.Constants) {Γ Δ : List (Formula L [])}
    (σ : Fin Γ.length ≃ Fin Δ.length) (hσ : ∀ i : Fin Γ.length, Δ[σ i] = Γ[i])
    (p0 : OneSidedProof L Γ) {Ω : List Ty}
    (u : ∀ j : Fin Δ.length, Term L Ω (counterEvidenceTy Δ[j])) (i : Fin Δ.length) :
    termTransformer c (.exch σ hσ p0) u i =
      let u0 : ∀ j : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[j]) :=
        fun j ↦ (u (σ j)).castTy (by rw [hσ j])
      (termTransformer c p0 u0 (σ.symm i)).castTy (by
        have h := hσ (σ.symm i)
        simp only [σ.apply_symm_apply] at h
        rw [h]) := rfl

end Papers.arxiv_2603_14933
