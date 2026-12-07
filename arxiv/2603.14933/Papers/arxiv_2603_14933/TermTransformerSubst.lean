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

public import Papers.arxiv_2603_14933.TermTransformer

/-!
# De Bruijn Renaming and Substitution for Term Transformers

This module establishes commutation of `termTransformer` with de Bruijn variable renamings
(`termTransformer_ren`, yielding `proofTermTransformer` as a full `TermTransformer` with
renaming naturality) and simultaneous/single substitutions (`termTransformer_subst`,
`termTransformer_subst0`), supporting the soundness proof in Section 5 of Sebastian Enqvist-Pyk,
*From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`).
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

private theorem liftSubst_freeIndVars {Δ₁ Δ₂ : List Ty} {W : Ty}
    {σ : ∀ {T}, Var Δ₁ T → Term L Δ₂ T} {α : ℕ}
    (hσ : ∀ {T} (x : Var Δ₁ T), α ∉ (σ x).freeIndVars) :
    ∀ {T} (x : Var (W :: Δ₁) T), α ∉ (liftSubst σ x).freeIndVars := by
  intro T x
  cases x with
  | vz => simp [Term.freeIndVars]
  | vs y => simpa using hσ y

private theorem lamLast_ren_of_ih {c : L.Constants} {Γ : List (Formula L [])} {A : Formula L []}
    (p : OneSidedProof L (Γ ++ [A])) {Δ₁ Δ₂ : List Ty} (ρ : ∀ {W}, Var Δ₁ W → Var Δ₂ W)
    (ih : ∀ {Ω₁ Ω₂} (ρ' : ∀ {W}, Var Ω₁ W → Var Ω₂ W) (w) (i),
      (termTransformer c p w i).ren ρ' = termTransformer c p (fun j ↦ (w j).ren ρ') i)
    (u : ∀ j : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[j])) :
    (Term.lam ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))).ren ρ =
    Term.lam ((termTransformer c p (snocArgs (fun j ↦ ((u j).ren ρ).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp)) := by
  refine congrArg Term.lam ((Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) ?_))
  rw [ih (liftRen ρ)]
  exact congrArg (fun w ↦ termTransformer c p w _) (by
    funext j; rw [snocArgs_ren]
    congr 1; funext k; exact Term.ren_liftRen_weaken ρ (u k))

private theorem lamLast_subst_of_ih {c : L.Constants} {Γ : List (Formula L [])} {A : Formula L []}
    (p : OneSidedProof L (Γ ++ [A])) {Δ₁ Δ₂ : List Ty} (σ : ∀ {W}, Var Δ₁ W → Term L Δ₂ W)
    (hσ : ∀ α ∈ p.eigenVars, ∀ {W} (x : Var Δ₁ W), α ∉ (σ x).freeIndVars)
    (ih : ∀ {Ω₁ Ω₂} (σ' : ∀ {W}, Var Ω₁ W → Term L Ω₂ W),
      (∀ α ∈ p.eigenVars, ∀ {W} (x : Var Ω₁ W), α ∉ (σ' x).freeIndVars) →
      ∀ (w) (i), (termTransformer c p w i).subst σ' =
        termTransformer c p (fun j ↦ (w j).subst σ') i)
    (u : ∀ j : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[j])) :
    (Term.lam ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))).subst σ =
    Term.lam ((termTransformer c p (snocArgs (fun j ↦ ((u j).subst σ).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp)) := by
  refine congrArg Term.lam ((Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) ?_))
  rw [ih (liftSubst σ) (fun α hα ↦ liftSubst_freeIndVars (hσ α hα))]
  exact congrArg (fun w ↦ termTransformer c p w _) (by
    funext j; rw [snocArgs_subst]
    congr 1; funext k; exact Term.subst_liftSubst_weaken σ (u k))

/-- `termTransformer` commutes with de Bruijn renaming `ρ`. -/
theorem termTransformer_ren (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) {Δ₁ Δ₂ : List Ty} (ρ : ∀ {W}, Var Δ₁ W → Var Δ₂ W)
    (u : ∀ j : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[j])) (i : Fin Γ.length) :
    (termTransformer c p u i).ren ρ =
      termTransformer c p (fun j ↦ (u j).ren ρ) i := by
  induction p generalizing Δ₁ Δ₂ with
  | lem A =>
    simp only [termTransformer_lem]
    split_ifs <;> simp [Term.ren, Term.ren_liftRen_weaken]; rfl
  | weak A p0 ih =>
    simp only [termTransformer_weak]
    split_ifs
    · simp only [Term.castTy_ren, ih ρ, prefixArgs_ren]
    · simp [Term.ren_inhabitant]
  | cut A p1 p2 ih1 ih2 =>
    let hL : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p1 (snocArgs (fun j ↦ (leftArgs u j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    let hR : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p1
        (snocArgs (fun j ↦ (leftArgs (fun k ↦ (u k).ren ρ) j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    have hh : hL.ren ρ = hR := by
      change (Term.lam _).ren ρ = Term.lam _
      rw [leftArgs_ren]
      exact lamLast_ren_of_ih p1 ρ ih1 (leftArgs u)
    have harg2 : (fun j ↦ (snocArgs (rightArgs u) hL j).ren ρ) =
        snocArgs (rightArgs fun k ↦ (u k).ren ρ) hR := by
      funext j; rw [snocArgs_ren, rightArgs_ren, hh]
    simp only [termTransformer_cut]
    split_ifs
    · simp only [Term.castTy_ren, ih1 ρ]
      have hp2 : (((termTransformer c p2 (snocArgs (rightArgs u) hL) (lastIdx _ A.not)).castTy
          (V := evidenceTy A.not) (by simp)).app hL).ren ρ =
          ((termTransformer c p2 (snocArgs (rightArgs fun k ↦ (u k).ren ρ) hR)
            (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp)).app hR :=
        congrArg₂ Term.app
          ((Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _)
            ((ih2 ρ _ _).trans (congrArg (fun w ↦ termTransformer c p2 w _) harg2)))) hh
      have harg1 : (fun j ↦ (snocArgs (leftArgs u)
          (((termTransformer c p2 (snocArgs (rightArgs u) hL) (lastIdx _ A.not)).castTy
            (V := evidenceTy A.not) (by simp)).app hL) j).ren ρ) =
          snocArgs (leftArgs fun k ↦ (u k).ren ρ)
          (((termTransformer c p2 (snocArgs (rightArgs fun k ↦ (u k).ren ρ) hR)
            (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp)).app hR) := by
        funext j; rw [snocArgs_ren, leftArgs_ren, hp2]
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p1 w _) harg1)
    · simp only [Term.castTy_ren, ih2 ρ]
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p2 w _) harg2)
  | contr A p0 ih =>
    have harg : (fun j ↦ (snoc2Args (prefixArgs u) (lastArg u) (lastArg u) j).ren ρ) =
        snoc2Args (prefixArgs fun j ↦ (u j).ren ρ) (lastArg fun j ↦ (u j).ren ρ)
          (lastArg fun j ↦ (u j).ren ρ) := by
      funext j; rw [snoc2Args_ren, prefixArgs_ren, lastArg_ren]
    simp only [termTransformer_contr]
    split_ifs
    · simp only [Term.castTy_ren, ih ρ, harg]
    · simp only [Term.castTy_ren, Term.ren, winForm_ren, ih ρ, harg, lastArg_ren]
  | ex A t p0 ih =>
    let hL : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam (((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
        (lastIdx _ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
        (by simp)).castTy (evidenceTy_subst0 A t))
    let hR : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam (((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).ren ρ) j).weaken)
          ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
        (lastIdx _ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
        (by simp)).castTy (evidenceTy_subst0 A t))
    have hh : hL.ren ρ = hR := by
      refine congrArg Term.lam ((Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _)
        ((Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) ?_))))
      rw [ih (liftRen ρ)]
      exact congrArg (fun w ↦ termTransformer c p0 w _) (by
        funext j; rw [snocArgs_ren, prefixArgs_ren]
        congr 1
        · funext k; exact Term.ren_liftRen_weaken ρ (prefixArgs u k)
        · exact (Term.castTy_ren _ _ _).trans rfl)
    have hwp : (Term.pair t.liftClosed hL).ren ρ = Term.pair t.liftClosed hR :=
      congrArg₂ Term.pair (Term.ren_liftClosed ρ t) hh
    simp only [termTransformer_ex]
    split_ifs
    · simp only [Term.castTy_ren, ih ρ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u)
          ((((lastArg u).app (.pair t.liftClosed hL)).app hL).castTy
            (counterEvidenceTy_subst0 A t).symm) j).ren ρ) =
          snocArgs (prefixArgs fun k ↦ (u k).ren ρ)
          ((((lastArg fun k ↦ (u k).ren ρ).app (.pair t.liftClosed hR)).app hR).castTy
            (counterEvidenceTy_subst0 A t).symm) := by
        funext j; rw [snocArgs_ren, prefixArgs_ren]
        congr 1
        exact (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _)
          (congrArg₂ Term.app (congrArg₂ Term.app (lastArg_ren ρ u).symm hwp) hh))
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) hwp)
  | notEx A α _ _ p0 ih =>
    have hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
      simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
      simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    let hL : Term L Δ₁ (counterEvidenceTy A.ex) :=
      .lam ((((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          (((Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).snd).castTy hCE))
        (lastIdx _ (A.subst0 (.fvar α)).not)).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE).substInd
        (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α)
    let hR : Term L Δ₂ (counterEvidenceTy A.ex) :=
      .lam ((((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).ren ρ) j).weaken)
          (((Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).snd).castTy hCE))
        (lastIdx _ (A.subst0 (.fvar α)).not)).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE).substInd
        (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α)
    have hh : hL.ren ρ = hR := by
      refine congrArg Term.lam ((Term.ren_substInd (liftRen ρ) _ _ α).trans ?_)
      refine congrArg (fun a ↦ Term.substInd a _ α) ?_
      refine (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy hE)
        ((Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) ?_)))
      refine (ih (liftRen ρ) _ _).trans (congrArg (fun w ↦ termTransformer c p0 w _) ?_)
      funext j
      refine (snocArgs_ren (liftRen ρ) _ _ j).trans
        (congrArg₂ (snocArgs · · j) ?_ ((Term.castTy_ren _ _ _).trans rfl))
      funext k; rw [prefixArgs_ren]; exact Term.ren_liftRen_weaken ρ (prefixArgs u k)
    have hvh : ((lastArg u).app hL).ren ρ = (lastArg fun k ↦ (u k).ren ρ).app hR :=
      congrArg₂ Term.app (lastArg_ren ρ u).symm hh
    simp only [termTransformer_notEx]
    split_ifs with hi
    · refine (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) ?_)
      rw [Term.ren_substInd, ih ρ]
      have harg : (fun j ↦
          (snocArgs (prefixArgs u) (((lastArg u).app hL).snd.castTy hCE) j).ren ρ) =
          snocArgs (prefixArgs fun k ↦ (u k).ren ρ)
            (((lastArg fun k ↦ (u k).ren ρ).app hR).snd.castTy hCE) := by
        funext j
        exact (snocArgs_ren ρ _ _ j).trans (congrArg₂ (snocArgs · · j) (prefixArgs_ren ρ u).symm
          ((Term.castTy_ren _ _ _).trans (congrArg (Term.castTy hCE) (congrArg Term.snd hvh))))
      exact congrArg₂ (fun (a : Term L Δ₂ _) (b : Term L Δ₂ .iota) ↦ a.substInd b α)
        (congrArg (fun w ↦ termTransformer c p0 w ⟨i.val, by simp; omega⟩) harg)
        (congrArg Term.fst hvh)
    · exact (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _)
        (congrArg Term.lam ((Term.ren_liftRen_weaken ρ hL).trans (congrArg Term.weaken hh))))
  | or₁ A B p0 ih =>
    let q1L : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    let q1R : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).ren ρ) j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    have hq1 : q1L.ren ρ = q1R := by
      change (Term.lam _).ren ρ = Term.lam _
      rw [prefixArgs_ren]
      exact lamLast_ren_of_ih p0 ρ ih (prefixArgs u)
    let qL : Term L Δ₁ (evidenceTy (A.or B)) :=
      .pair q1L (.lam (Term.inhabitant c (evidenceTy B)))
    let qR : Term L Δ₂ (evidenceTy (A.or B)) :=
      .pair q1R (.lam (Term.inhabitant c (evidenceTy B)))
    have hq : qL.ren ρ = qR :=
      congrArg₂ Term.pair hq1 (congrArg Term.lam (Term.ren_inhabitant (liftRen ρ) c (evidenceTy B)))
    simp only [termTransformer_or₁]
    split_ifs
    · simp only [Term.castTy_ren, ih ρ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u)
          (((lastArg u).fst.app qL.fst).app qL.fst) j).ren ρ) =
          snocArgs (prefixArgs fun k ↦ (u k).ren ρ)
            (((lastArg fun k ↦ (u k).ren ρ).fst.app qR.fst).app qR.fst) := by
        funext j; rw [snocArgs_ren, prefixArgs_ren]
        congr 1
        exact congrArg₂ Term.app
          (congrArg₂ Term.app (congrArg Term.fst (lastArg_ren ρ u).symm) (congrArg Term.fst hq))
          (congrArg Term.fst hq)
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) hq)
  | or₂ A B p0 ih =>
    let q2L : Term L Δ₁ (counterEvidenceTy B.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx _ B)).castTy (V := evidenceTy B) (by simp))
    let q2R : Term L Δ₂ (counterEvidenceTy B.not) :=
      .lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).ren ρ) j).weaken) (.bvar .vz))
        (lastIdx _ B)).castTy (V := evidenceTy B) (by simp))
    have hq2 : q2L.ren ρ = q2R := by
      change (Term.lam _).ren ρ = Term.lam _
      rw [prefixArgs_ren]
      exact lamLast_ren_of_ih p0 ρ ih (prefixArgs u)
    let qL : Term L Δ₁ (evidenceTy (A.or B)) :=
      .pair (.lam (Term.inhabitant c (evidenceTy A))) q2L
    let qR : Term L Δ₂ (evidenceTy (A.or B)) :=
      .pair (.lam (Term.inhabitant c (evidenceTy A))) q2R
    have hq : qL.ren ρ = qR :=
      congrArg₂ Term.pair (congrArg Term.lam (Term.ren_inhabitant (liftRen ρ) c (evidenceTy A))) hq2
    simp only [termTransformer_or₂]
    split_ifs
    · simp only [Term.castTy_ren, ih ρ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u)
          (((lastArg u).snd.app qL.snd).app qL.snd) j).ren ρ) =
          snocArgs (prefixArgs fun k ↦ (u k).ren ρ)
            (((lastArg fun k ↦ (u k).ren ρ).snd.app qR.snd).app qR.snd) := by
        funext j; rw [snocArgs_ren, prefixArgs_ren]
        congr 1
        exact congrArg₂ Term.app
          (congrArg₂ Term.app (congrArg Term.snd (lastArg_ren ρ u).symm) (congrArg Term.snd hq))
          (congrArg Term.snd hq)
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) hq)
  | notOr A B p1 p2 ih1 ih2 =>
    let q1L : Term L Δ₁ (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
      .lam ((termTransformer c p1 (snocArgs (fun j ↦ (left3Args u j).weaken) (.bvar .vz))
        (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp))
    let q1R : Term L Δ₂ (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
      .lam ((termTransformer c p1
        (snocArgs (fun j ↦ (left3Args (fun k ↦ (u k).ren ρ) j).weaken) (.bvar .vz))
        (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp))
    let q2L : Term L Δ₁ (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
      .lam ((termTransformer c p2 (snocArgs (fun j ↦ (mid3Args u j).weaken) (.bvar .vz))
        (lastIdx _ B.not)).castTy (V := evidenceTy B.not) (by simp))
    let q2R : Term L Δ₂ (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
      .lam ((termTransformer c p2
        (snocArgs (fun j ↦ (mid3Args (fun k ↦ (u k).ren ρ) j).weaken) (.bvar .vz))
        (lastIdx _ B.not)).castTy (V := evidenceTy B.not) (by simp))
    have hq1 : q1L.ren ρ = q1R := by
      change (Term.lam _).ren ρ = Term.lam _
      rw [left3Args_ren]
      exact lamLast_ren_of_ih p1 ρ ih1 (left3Args u)
    have hq2 : q2L.ren ρ = q2R := by
      change (Term.lam _).ren ρ = Term.lam _
      rw [mid3Args_ren]
      exact lamLast_ren_of_ih p2 ρ ih2 (mid3Args u)
    let qL : Term L Δ₁ (evidenceTy (A.or B).not) := .lam (.pair q1L.weaken q2L.weaken)
    let qR : Term L Δ₂ (evidenceTy (A.or B).not) := .lam (.pair q1R.weaken q2R.weaken)
    have hq : qL.ren ρ = qR :=
      congrArg Term.lam (congrArg₂ Term.pair
        ((Term.ren_liftRen_weaken ρ q1L).trans (congrArg Term.weaken hq1))
        ((Term.ren_liftRen_weaken ρ q2L).trans (congrArg Term.weaken hq2)))
    have hwqw : ((last3Arg u).app (qL.app (last3Arg u))).ren ρ =
        (last3Arg fun k ↦ (u k).ren ρ).app (qR.app (last3Arg fun k ↦ (u k).ren ρ)) :=
      congrArg₂ Term.app (lastArg_ren ρ u).symm
        (congrArg₂ Term.app hq (lastArg_ren ρ u).symm)
    simp only [termTransformer_notOr]
    split_ifs
    · simp only [Term.castTy_ren, ih1 ρ]
      have harg : (fun j ↦ (snocArgs (A := A.not) (left3Args u)
          ((last3Arg u).app (qL.app (last3Arg u))).fst j).ren ρ) =
          snocArgs (A := A.not) (left3Args fun k ↦ (u k).ren ρ)
            ((last3Arg fun k ↦ (u k).ren ρ).app (qR.app (last3Arg fun k ↦ (u k).ren ρ))).fst := by
        funext j
        exact (snocArgs_ren ρ _ _ j).trans
          (congrArg₂ (snocArgs · · j) (left3Args_ren ρ u).symm (congrArg Term.fst hwqw))
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p1 w _) harg)
    · simp only [Term.castTy_ren, ih2 ρ]
      have harg : (fun j ↦ (snocArgs (A := B.not) (mid3Args u)
          ((last3Arg u).app (qL.app (last3Arg u))).snd j).ren ρ) =
          snocArgs (A := B.not) (mid3Args fun k ↦ (u k).ren ρ)
            ((last3Arg fun k ↦ (u k).ren ρ).app (qR.app (last3Arg fun k ↦ (u k).ren ρ))).snd := by
        funext j
        exact (snocArgs_ren ρ _ _ j).trans
          (congrArg₂ (snocArgs · · j) (mid3Args_ren ρ u).symm (congrArg Term.snd hwqw))
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p2 w _) harg)
    · exact (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _) hq)
  | notNot A p0 ih =>
    let qL : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    let qR : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).ren ρ) j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    have hq : qL.ren ρ = qR := by
      change (Term.lam _).ren ρ = Term.lam _
      rw [prefixArgs_ren]
      exact lamLast_ren_of_ih p0 ρ ih (prefixArgs u)
    simp only [termTransformer_notNot]
    split_ifs
    · simp only [Term.castTy_ren, ih ρ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u) (((lastArg u).app qL).app qL) j).ren ρ) =
          snocArgs (prefixArgs fun k ↦ (u k).ren ρ)
            (((lastArg fun k ↦ (u k).ren ρ).app qR).app qR) := by
        funext j; rw [snocArgs_ren, prefixArgs_ren]
        congr 1; exact congrArg₂ Term.app (congrArg₂ Term.app (lastArg_ren ρ u).symm hq) hq
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_ren _ _ _).trans (congrArg (Term.castTy _)
        (congrArg Term.lam ((Term.ren_liftRen_weaken ρ qL).trans (congrArg Term.weaken hq))))
  | exch σ hσ p0 ih =>
    simp only [termTransformer_exch, Term.castTy_ren, ih ρ]

/-- Every closed proof (`p.freeVars = ∅`) yields a Definition 1 `TermTransformer` for each formula
occurrence `i` in its end sequent (`main.tex:972`), satisfying renaming naturality via
`termTransformer_ren`. -/
@[expose]
def proofTermTransformer (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) (hfv : p.freeVars = ∅) (i : Fin Γ.length) :
    TermTransformer L (fun j : Fin Γ.length ↦ counterEvidenceTy Γ[j]) (evidenceTy Γ[i]) where
  toFun := fun u ↦ termTransformer c p u i
  freeIndVars_subset := fun u ↦ by
    simpa [hfv] using termTransformer_freeIndVars_subset c p u i
  conv_congr := fun huv ↦ termTransformer_conv c p huv i
  ren_nat := fun ρ u ↦ termTransformer_ren c p ρ u i

/-- Evaluation equation for `proofTermTransformer`. -/
@[simp]
theorem proofTermTransformer_toFun (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) (hfv : p.freeVars = ∅) (i : Fin Γ.length)
    {Δ : List Ty} (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j])) :
    (proofTermTransformer c p hfv i).toFun u = termTransformer c p u i := rfl

/-- `termTransformer` commutes with simultaneous de Bruijn substitution `σ`, provided `σ` does not
introduce any eigenvariable of `p`. -/
theorem termTransformer_subst (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) {Δ₁ Δ₂ : List Ty} (σ : ∀ {W}, Var Δ₁ W → Term L Δ₂ W)
    (hσ : ∀ α ∈ p.eigenVars, ∀ {W} (x : Var Δ₁ W), α ∉ (σ x).freeIndVars)
    (u : ∀ j : Fin Γ.length, Term L Δ₁ (counterEvidenceTy Γ[j])) (i : Fin Γ.length) :
    (termTransformer c p u i).subst σ =
      termTransformer c p (fun j ↦ (u j).subst σ) i := by
  induction p generalizing Δ₁ Δ₂ with
  | lem A =>
    simp only [termTransformer_lem]
    split_ifs <;> simp [Term.subst, Term.subst_liftSubst_weaken]; rfl
  | weak A p0 ih =>
    simp only [termTransformer_weak]
    split_ifs
    · simp only [Term.castTy_subst, ih σ hσ, prefixArgs_subst]
    · simp [Term.subst_inhabitant]
  | cut A p1 p2 ih1 ih2 =>
    have hσ1 : ∀ α ∈ p1.eigenVars, ∀ {W} (x : Var Δ₁ W), α ∉ (σ x).freeIndVars :=
      fun α hα ↦ hσ α (Finset.mem_union_left _ hα)
    have hσ2 : ∀ α ∈ p2.eigenVars, ∀ {W} (x : Var Δ₁ W), α ∉ (σ x).freeIndVars :=
      fun α hα ↦ hσ α (Finset.mem_union_right _ hα)
    let hL : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p1 (snocArgs (fun j ↦ (leftArgs u j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    let hR : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p1
        (snocArgs (fun j ↦ (leftArgs (fun k ↦ (u k).subst σ) j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    have hh : hL.subst σ = hR := by
      change (Term.lam _).subst σ = Term.lam _
      rw [leftArgs_subst]
      exact lamLast_subst_of_ih p1 σ hσ1 ih1 (leftArgs u)
    have harg2 : (fun j ↦ (snocArgs (rightArgs u) hL j).subst σ) =
        snocArgs (rightArgs fun k ↦ (u k).subst σ) hR := by
      funext j; rw [snocArgs_subst, rightArgs_subst, hh]
    simp only [termTransformer_cut]
    split_ifs
    · simp only [Term.castTy_subst, ih1 σ hσ1]
      have hp2 : (((termTransformer c p2 (snocArgs (rightArgs u) hL) (lastIdx _ A.not)).castTy
          (V := evidenceTy A.not) (by simp)).app hL).subst σ =
          ((termTransformer c p2 (snocArgs (rightArgs fun k ↦ (u k).subst σ) hR)
            (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp)).app hR :=
        congrArg₂ Term.app
          ((Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _)
            ((ih2 σ hσ2 _ _).trans (congrArg (fun w ↦ termTransformer c p2 w _) harg2)))) hh
      have harg1 : (fun j ↦ (snocArgs (leftArgs u)
          (((termTransformer c p2 (snocArgs (rightArgs u) hL) (lastIdx _ A.not)).castTy
            (V := evidenceTy A.not) (by simp)).app hL) j).subst σ) =
          snocArgs (leftArgs fun k ↦ (u k).subst σ)
          (((termTransformer c p2 (snocArgs (rightArgs fun k ↦ (u k).subst σ) hR)
            (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp)).app hR) := by
        funext j; rw [snocArgs_subst, leftArgs_subst, hp2]
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p1 w _) harg1)
    · simp only [Term.castTy_subst, ih2 σ hσ2]
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p2 w _) harg2)
  | contr A p0 ih =>
    have harg : (fun j ↦ (snoc2Args (prefixArgs u) (lastArg u) (lastArg u) j).subst σ) =
        snoc2Args (prefixArgs fun j ↦ (u j).subst σ) (lastArg fun j ↦ (u j).subst σ)
          (lastArg fun j ↦ (u j).subst σ) := by
      funext j; rw [snoc2Args_subst, prefixArgs_subst, lastArg_subst]
    simp only [termTransformer_contr]
    split_ifs
    · simp only [Term.castTy_subst, ih σ hσ, harg]
    · simp only [Term.castTy_subst, Term.subst, winForm_subst_env, ih σ hσ, harg, lastArg_subst]
  | ex A t p0 ih =>
    let hL : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam (((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
        (lastIdx _ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
        (by simp)).castTy (evidenceTy_subst0 A t))
    let hR : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam (((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).subst σ) j).weaken)
          ((Term.bvar .vz).castTy (counterEvidenceTy_subst0 A t).symm))
        (lastIdx _ (A.subst0 t))).castTy (V := evidenceTy (A.subst0 t))
        (by simp)).castTy (evidenceTy_subst0 A t))
    have hh : hL.subst σ = hR := by
      refine congrArg Term.lam ((Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _)
        ((Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) ?_))))
      rw [ih (liftSubst σ) (fun α hα ↦ liftSubst_freeIndVars (hσ α hα))]
      exact congrArg (fun w ↦ termTransformer c p0 w _) (by
        funext j; rw [snocArgs_subst, prefixArgs_subst]
        congr 1
        · funext k; exact Term.subst_liftSubst_weaken σ (prefixArgs u k)
        · exact (Term.castTy_subst _ _ _).trans rfl)
    have hwp : (Term.pair t.liftClosed hL).subst σ = Term.pair t.liftClosed hR :=
      congrArg₂ Term.pair (Term.subst_liftClosed σ t) hh
    simp only [termTransformer_ex]
    split_ifs
    · simp only [Term.castTy_subst, ih σ hσ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u)
          ((((lastArg u).app (.pair t.liftClosed hL)).app hL).castTy
            (counterEvidenceTy_subst0 A t).symm) j).subst σ) =
          snocArgs (prefixArgs fun k ↦ (u k).subst σ)
          ((((lastArg fun k ↦ (u k).subst σ).app (.pair t.liftClosed hR)).app hR).castTy
            (counterEvidenceTy_subst0 A t).symm) := by
        funext j; rw [snocArgs_subst, prefixArgs_subst]
        congr 1
        exact (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _)
          (congrArg₂ Term.app (congrArg₂ Term.app (lastArg_subst σ u).symm hwp) hh))
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) hwp)
  | notEx A α _ _ p0 ih =>
    have hσα : ∀ {W} (x : Var Δ₁ W), α ∉ (σ x).freeIndVars :=
      hσ α (Finset.mem_insert_self α p0.eigenVars)
    have hσ0 : ∀ γ ∈ p0.eigenVars, ∀ {W} (x : Var Δ₁ W), γ ∉ (σ x).freeIndVars :=
      fun γ hγ ↦ hσ γ (Finset.mem_insert_of_mem hγ)
    have hCE : counterEvidenceTy A.not = counterEvidenceTy (A.subst0 (.fvar α)).not := by
      simp [counterEvidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    have hE : evidenceTy (A.subst0 (.fvar α)).not = evidenceTy A.not := by
      simp [evidenceTy, evidenceTy_subst0, counterEvidenceTy_subst0]
    let hL : Term L Δ₁ (counterEvidenceTy A.ex) :=
      .lam ((((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs u j).weaken)
          (((Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).snd).castTy hCE))
        (lastIdx _ (A.subst0 (.fvar α)).not)).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE).substInd
        (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α)
    let hR : Term L Δ₂ (counterEvidenceTy A.ex) :=
      .lam ((((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).subst σ) j).weaken)
          (((Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).snd).castTy hCE))
        (lastIdx _ (A.subst0 (.fvar α)).not)).castTy
        (V := evidenceTy (A.subst0 (.fvar α)).not) (by simp)).castTy hE).substInd
        (Term.bvar .vz : Term L (evidenceTy A.ex :: _) (evidenceTy A.ex)).fst α)
    have hh : hL.subst σ = hR := by
      refine congrArg Term.lam
        ((Term.subst_substInd (liftSubst σ) _ _ α (liftSubst_freeIndVars hσα)).trans ?_)
      refine congrArg (fun a ↦ Term.substInd a _ α) ?_
      refine (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy hE)
        ((Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) ?_)))
      refine (ih (liftSubst σ) (fun γ hγ ↦ liftSubst_freeIndVars (hσ0 γ hγ)) _ _).trans
        (congrArg (fun w ↦ termTransformer c p0 w _) ?_)
      funext j
      refine (snocArgs_subst (liftSubst σ) _ _ j).trans
        (congrArg₂ (snocArgs · · j) ?_ ((Term.castTy_subst _ _ _).trans rfl))
      funext k; rw [prefixArgs_subst]; exact Term.subst_liftSubst_weaken σ (prefixArgs u k)
    have hvh : ((lastArg u).app hL).subst σ = (lastArg fun k ↦ (u k).subst σ).app hR :=
      congrArg₂ Term.app (lastArg_subst σ u).symm hh
    simp only [termTransformer_notEx]
    split_ifs with hi
    · refine (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) ?_)
      rw [Term.subst_substInd σ _ _ α hσα, ih σ hσ0]
      have harg : (fun j ↦ (snocArgs (prefixArgs u)
          (((lastArg u).app hL).snd.castTy hCE) j).subst σ) =
          snocArgs (prefixArgs fun k ↦ (u k).subst σ)
            (((lastArg fun k ↦ (u k).subst σ).app hR).snd.castTy hCE) := by
        funext j
        exact (snocArgs_subst σ _ _ j).trans (congrArg₂ (snocArgs · · j) (prefixArgs_subst σ u).symm
          ((Term.castTy_subst _ _ _).trans (congrArg (Term.castTy hCE) (congrArg Term.snd hvh))))
      exact congrArg₂ (fun (a : Term L Δ₂ _) (b : Term L Δ₂ .iota) ↦ a.substInd b α)
        (congrArg (fun w ↦ termTransformer c p0 w ⟨i.val, by simp; omega⟩) harg)
        (congrArg Term.fst hvh)
    · exact (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _)
        (congrArg Term.lam ((Term.subst_liftSubst_weaken σ hL).trans (congrArg Term.weaken hh))))
  | or₁ A B p0 ih =>
    let q1L : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    let q1R : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).subst σ) j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    have hq1 : q1L.subst σ = q1R := by
      change (Term.lam _).subst σ = Term.lam _
      rw [prefixArgs_subst]
      exact lamLast_subst_of_ih p0 σ hσ ih (prefixArgs u)
    let qL : Term L Δ₁ (evidenceTy (A.or B)) :=
      .pair q1L (.lam (Term.inhabitant c (evidenceTy B)))
    let qR : Term L Δ₂ (evidenceTy (A.or B)) :=
      .pair q1R (.lam (Term.inhabitant c (evidenceTy B)))
    have hq : qL.subst σ = qR :=
      congrArg₂ Term.pair hq1
        (congrArg Term.lam (Term.subst_inhabitant (liftSubst σ) c (evidenceTy B)))
    simp only [termTransformer_or₁]
    split_ifs
    · simp only [Term.castTy_subst, ih σ hσ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u)
          (((lastArg u).fst.app qL.fst).app qL.fst) j).subst σ) =
          snocArgs (prefixArgs fun k ↦ (u k).subst σ)
            (((lastArg fun k ↦ (u k).subst σ).fst.app qR.fst).app qR.fst) := by
        funext j; rw [snocArgs_subst, prefixArgs_subst]
        congr 1
        exact congrArg₂ Term.app
          (congrArg₂ Term.app (congrArg Term.fst (lastArg_subst σ u).symm) (congrArg Term.fst hq))
          (congrArg Term.fst hq)
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) hq)
  | or₂ A B p0 ih =>
    let q2L : Term L Δ₁ (counterEvidenceTy B.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx _ B)).castTy (V := evidenceTy B) (by simp))
    let q2R : Term L Δ₂ (counterEvidenceTy B.not) :=
      .lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).subst σ) j).weaken) (.bvar .vz))
        (lastIdx _ B)).castTy (V := evidenceTy B) (by simp))
    have hq2 : q2L.subst σ = q2R := by
      change (Term.lam _).subst σ = Term.lam _
      rw [prefixArgs_subst]
      exact lamLast_subst_of_ih p0 σ hσ ih (prefixArgs u)
    let qL : Term L Δ₁ (evidenceTy (A.or B)) :=
      .pair (.lam (Term.inhabitant c (evidenceTy A))) q2L
    let qR : Term L Δ₂ (evidenceTy (A.or B)) :=
      .pair (.lam (Term.inhabitant c (evidenceTy A))) q2R
    have hq : qL.subst σ = qR :=
      congrArg₂ Term.pair
        (congrArg Term.lam (Term.subst_inhabitant (liftSubst σ) c (evidenceTy A))) hq2
    simp only [termTransformer_or₂]
    split_ifs
    · simp only [Term.castTy_subst, ih σ hσ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u)
          (((lastArg u).snd.app qL.snd).app qL.snd) j).subst σ) =
          snocArgs (prefixArgs fun k ↦ (u k).subst σ)
            (((lastArg fun k ↦ (u k).subst σ).snd.app qR.snd).app qR.snd) := by
        funext j; rw [snocArgs_subst, prefixArgs_subst]
        congr 1
        exact congrArg₂ Term.app
          (congrArg₂ Term.app (congrArg Term.snd (lastArg_subst σ u).symm) (congrArg Term.snd hq))
          (congrArg Term.snd hq)
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) hq)
  | notOr A B p1 p2 ih1 ih2 =>
    have hσ1 : ∀ α ∈ p1.eigenVars, ∀ {W} (x : Var Δ₁ W), α ∉ (σ x).freeIndVars :=
      fun α hα ↦ hσ α (Finset.mem_union_left _ hα)
    have hσ2 : ∀ α ∈ p2.eigenVars, ∀ {W} (x : Var Δ₁ W), α ∉ (σ x).freeIndVars :=
      fun α hα ↦ hσ α (Finset.mem_union_right _ hα)
    let q1L : Term L Δ₁ (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
      .lam ((termTransformer c p1 (snocArgs (fun j ↦ (left3Args u j).weaken) (.bvar .vz))
        (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp))
    let q1R : Term L Δ₂ (.arrow (counterEvidenceTy A.not) (evidenceTy A.not)) :=
      .lam ((termTransformer c p1
        (snocArgs (fun j ↦ (left3Args (fun k ↦ (u k).subst σ) j).weaken) (.bvar .vz))
        (lastIdx _ A.not)).castTy (V := evidenceTy A.not) (by simp))
    let q2L : Term L Δ₁ (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
      .lam ((termTransformer c p2 (snocArgs (fun j ↦ (mid3Args u j).weaken) (.bvar .vz))
        (lastIdx _ B.not)).castTy (V := evidenceTy B.not) (by simp))
    let q2R : Term L Δ₂ (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) :=
      .lam ((termTransformer c p2
        (snocArgs (fun j ↦ (mid3Args (fun k ↦ (u k).subst σ) j).weaken) (.bvar .vz))
        (lastIdx _ B.not)).castTy (V := evidenceTy B.not) (by simp))
    have hq1 : q1L.subst σ = q1R := by
      change (Term.lam _).subst σ = Term.lam _
      rw [left3Args_subst]
      exact lamLast_subst_of_ih p1 σ hσ1 ih1 (left3Args u)
    have hq2 : q2L.subst σ = q2R := by
      change (Term.lam _).subst σ = Term.lam _
      rw [mid3Args_subst]
      exact lamLast_subst_of_ih p2 σ hσ2 ih2 (mid3Args u)
    let qL : Term L Δ₁ (evidenceTy (A.or B).not) := .lam (.pair q1L.weaken q2L.weaken)
    let qR : Term L Δ₂ (evidenceTy (A.or B).not) := .lam (.pair q1R.weaken q2R.weaken)
    have hq : qL.subst σ = qR :=
      congrArg Term.lam (congrArg₂ Term.pair
        ((Term.subst_liftSubst_weaken σ q1L).trans (congrArg Term.weaken hq1))
        ((Term.subst_liftSubst_weaken σ q2L).trans (congrArg Term.weaken hq2)))
    have hwqw : ((last3Arg u).app (qL.app (last3Arg u))).subst σ =
        (last3Arg fun k ↦ (u k).subst σ).app (qR.app (last3Arg fun k ↦ (u k).subst σ)) :=
      congrArg₂ Term.app (lastArg_subst σ u).symm
        (congrArg₂ Term.app hq (lastArg_subst σ u).symm)
    simp only [termTransformer_notOr]
    split_ifs
    · simp only [Term.castTy_subst, ih1 σ hσ1]
      have harg : (fun j ↦ (snocArgs (A := A.not) (left3Args u)
          ((last3Arg u).app (qL.app (last3Arg u))).fst j).subst σ) =
          snocArgs (A := A.not) (left3Args fun k ↦ (u k).subst σ)
            ((last3Arg fun k ↦ (u k).subst σ).app
              (qR.app (last3Arg fun k ↦ (u k).subst σ))).fst := by
        funext j
        exact (snocArgs_subst σ _ _ j).trans
          (congrArg₂ (snocArgs · · j) (left3Args_subst σ u).symm (congrArg Term.fst hwqw))
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p1 w _) harg)
    · simp only [Term.castTy_subst, ih2 σ hσ2]
      have harg : (fun j ↦ (snocArgs (A := B.not) (mid3Args u)
          ((last3Arg u).app (qL.app (last3Arg u))).snd j).subst σ) =
          snocArgs (A := B.not) (mid3Args fun k ↦ (u k).subst σ)
            ((last3Arg fun k ↦ (u k).subst σ).app
              (qR.app (last3Arg fun k ↦ (u k).subst σ))).snd := by
        funext j
        exact (snocArgs_subst σ _ _ j).trans
          (congrArg₂ (snocArgs · · j) (mid3Args_subst σ u).symm (congrArg Term.snd hwqw))
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p2 w _) harg)
    · exact (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _) hq)
  | notNot A p0 ih =>
    let qL : Term L Δ₁ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0 (snocArgs (fun j ↦ (prefixArgs u j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    let qR : Term L Δ₂ (counterEvidenceTy A.not) :=
      .lam ((termTransformer c p0
        (snocArgs (fun j ↦ (prefixArgs (fun k ↦ (u k).subst σ) j).weaken) (.bvar .vz))
        (lastIdx _ A)).castTy (V := evidenceTy A) (by simp))
    have hq : qL.subst σ = qR := by
      change (Term.lam _).subst σ = Term.lam _
      rw [prefixArgs_subst]
      exact lamLast_subst_of_ih p0 σ hσ ih (prefixArgs u)
    simp only [termTransformer_notNot]
    split_ifs
    · simp only [Term.castTy_subst, ih σ hσ]
      have harg : (fun j ↦ (snocArgs (prefixArgs u) (((lastArg u).app qL).app qL) j).subst σ) =
          snocArgs (prefixArgs fun k ↦ (u k).subst σ)
            (((lastArg fun k ↦ (u k).subst σ).app qR).app qR) := by
        funext j; rw [snocArgs_subst, prefixArgs_subst]
        congr 1; exact congrArg₂ Term.app (congrArg₂ Term.app (lastArg_subst σ u).symm hq) hq
      exact congrArg (Term.castTy _) (congrArg (fun w ↦ termTransformer c p0 w _) harg)
    · exact (Term.castTy_subst _ _ _).trans (congrArg (Term.castTy _)
        (congrArg Term.lam ((Term.subst_liftSubst_weaken σ qL).trans (congrArg Term.weaken hq))))
  | exch σ' hσ' p0 ih =>
    simp only [termTransformer_exch, Term.castTy_subst, ih σ hσ]

/-- Specialization of `termTransformer_subst` to `subst0`. -/
theorem termTransformer_subst0 (c : L.Constants) {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) {Δ : List Ty} {W : Ty} (w : Term L Δ W)
    (hw : ∀ α ∈ p.eigenVars, α ∉ w.freeIndVars)
    (u : ∀ j : Fin Γ.length, Term L (W :: Δ) (counterEvidenceTy Γ[j])) (i : Fin Γ.length) :
    (termTransformer c p u i).subst0 w =
      termTransformer c p (fun j ↦ (u j).subst0 w) i := by
  refine termTransformer_subst c p (subst0Env w) (fun α hα _ x ↦ ?_) u i
  cases x with
  | vz => exact hw α hα
  | vs _ => simp [Term.freeIndVars]

/-! ### Helper Lemmas for Individual-Variable Substitution on Term Transformers -/

/-- Canceling a round-trip `castArgs` inside `termTransformer` at equal `Fin` indices. -/
theorem termTransformer_castArgs_cancel {c : L.Constants} {Γ Δ : List (Formula L [])}
    {Ω : List Ty} (h : Γ = Δ) (p : OneSidedProof L Γ)
    (w : ∀ j : Fin Γ.length, Term L Ω (counterEvidenceTy Γ[j]))
    (i₁ i₂ : Fin Γ.length) (hi : i₁.val = i₂.val) {T : Ty}
    (h₁ : evidenceTy Γ[i₁] = T) (h₂ : evidenceTy Γ[i₂] = T) :
    (termTransformer c p w i₁).castTy h₁ =
      (termTransformer c p (castArgs h.symm (castArgs h w)) i₂).castTy h₂ := by
  rw [castArgs_symm_self h w]
  have hfe : i₁ = i₂ := Fin.ext hi
  cases hfe; rfl

/-- Casting the domain and codomain of a `Term.lam` with a parametric body. -/
theorem cast_lam_subst {Δ : List Ty} {U₁ U₂ V₁ V₂ : Ty}
    (hU : U₁ = U₂) (hV : V₁ = V₂) (hArr : Ty.arrow U₁ V₁ = Ty.arrow U₂ V₂)
    (F : ∀ {U' : Ty}, Term L (U' :: Δ) U₁ → Term L (U' :: Δ) V₁) :
    Term.lam (Γ := Δ) (U := U₂) ((F ((Term.bvar .vz).castTy hU.symm)).castTy hV) =
      (Term.lam (Γ := Δ) (U := U₁) (F (.bvar .vz))).castTy hArr := by
  cases hU; cases hV; rfl

/-- Freshness bound for the abstracted last term transformer `λ z. F^p_{last}(u, z)`. -/
theorem lamLast_not_mem_freeIndVars {c : L.Constants} {Γ : List (Formula L [])}
    {A : Formula L []} (p : OneSidedProof L (Γ ++ [A])) {Δ : List Ty}
    (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j]))
    {α : ℕ} (hp : α ∉ p.freeVars) (hu : ∀ j, α ∉ (u j).freeIndVars) :
    α ∉ (Term.lam ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))).freeIndVars := by
  intro hmem
  have hmem' : α ∈ (termTransformer c p
      (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz)) (lastIdx Γ A)).freeIndVars :=
    Eq.mp (congrArg (α ∈ ·) (Term.castTy_freeIndVars _ _)) hmem
  rcases Finset.mem_union.mp (termTransformer_freeIndVars_subset c p _ _ hmem') with hp' | hu'
  · exact hp hp'
  · rcases Finset.mem_union.mp (biUnion_snocArgs_subset _ _ hu') with ha | hb
    · rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨j, _, hj⟩
      rw [Term.freeIndVars_weaken] at hj
      exact hu j hj
    · exact Finset.notMem_empty α hb

/-- Inductive step lifting `termTransformer_substInd_general` to `λ z. F^p_{last}(u, z)`. -/
theorem lamLast_substInd_of_ih {c : L.Constants} {Γ : List (Formula L [])}
    {A : Formula L []} (p : OneSidedProof L (Γ ++ [A]))
    (t : Term L [] .iota) (β : ℕ) (ht : ∀ α ∈ p.eigenVars, α ∉ t.freeIndVars)
    {Δ : List Ty} (u : ∀ j : Fin Γ.length, Term L Δ (counterEvidenceTy Γ[j]))
    (u' : ∀ j : Fin (Γ.map (fun C ↦ C.substInd t β)).length,
      Term L Δ (counterEvidenceTy (Γ.map (fun C ↦ C.substInd t β))[j]))
    (hu_eq : ∀ j, u' j = substIndArgs t β u j)
    (hu : ∀ α ∈ p.eigenVars, ∀ j, α ∉ (u j).freeIndVars)
    (ih : ∀ {Ω : List Ty}
      (w : ∀ j : Fin (Γ ++ [A]).length, Term L Ω (counterEvidenceTy (Γ ++ [A])[j])),
      (∀ α ∈ p.eigenVars, ∀ j, α ∉ (w j).freeIndVars) →
      ∀ i : Fin (Γ ++ [A]).length,
        (termTransformer c p w i).substInd t.liftClosed β =
          (termTransformer c (p.substProof t β ht) (substIndArgs t β w)
            ⟨i.val, by simpa using i.isLt⟩).castTy (by
              change evidenceTy ((Γ ++ [A]).map (fun C ↦ C.substInd t β))[i.val] =
                evidenceTy (Γ ++ [A])[i.val]
              rw [List.getElem_map]; exact evidenceTy_substInd (Γ ++ [A])[i] t β))
    (hseq : (Γ ++ [A]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ [A.substInd t β])
    (hArr : Ty.arrow (counterEvidenceTy (A.substInd t β)) (evidenceTy (A.substInd t β)) =
      Ty.arrow (counterEvidenceTy A) (evidenceTy A)) :
    (Term.lam ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))).substInd t.liftClosed β =
    (Term.lam ((termTransformer c ((p.substProof t β ht).cast hseq)
      (snocArgs (fun j ↦ (u' j).weaken) (.bvar .vz))
      (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (A.substInd t β))).castTy
      (V := evidenceTy (A.substInd t β)) (by simp))).castTy hArr := by
  have hA1 := evidenceTy_substInd A t β
  have hA2 := counterEvidenceTy_substInd A t β
  let p' := (p.substProof t β ht).cast hseq
  have hbody := ih (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
    (fun α hα ↦ not_mem_biUnion_snocArgs
      (fun j ↦ by rw [Term.freeIndVars_weaken]; exact hu α hα j) (by simp [Term.freeIndVars]))
    (lastIdx Γ A)
  have harg : castArgs hseq (substIndArgs t β (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))) =
      snocArgs (fun j ↦ (u' j).weaken)
        ((Term.bvar .vz : Term L (counterEvidenceTy A :: Δ) (counterEvidenceTy A)).castTy
          hA2.symm) := by
    funext j
    rw [← castArgs_substInd_snoc t β _ _ hseq j]
    congr 1
    funext k
    rw [hu_eq k]
    simp only [substIndArgs_apply, Term.castTy_weaken, ← Term.weaken_liftClosed t,
      Term.substInd_weaken]
  have hstep : (Term.lam ((termTransformer c p (snocArgs (fun j ↦ (u j).weaken) (.bvar .vz))
      (lastIdx Γ A)).castTy (V := evidenceTy A) (by simp))).substInd t.liftClosed β =
      Term.lam (U := counterEvidenceTy A) (((termTransformer c p'
        (snocArgs (fun j ↦ (u' j).weaken)
          ((Term.bvar .vz : Term L (counterEvidenceTy A :: Δ) (counterEvidenceTy A)).castTy
            hA2.symm))
        (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (A.substInd t β))).castTy
        (V := evidenceTy (A.substInd t β)) (by simp)).castTy hA1) := by
    refine congrArg Term.lam ?_
    rw [Term.weaken_liftClosed t, Term.castTy_substInd, hbody]
    rw [termTransformer_cast c hseq (p.substProof t β ht), ← harg]
    simp only [Term.castTy_castTy]
    exact termTransformer_castArgs_cancel hseq _ _ _ _ (by simp) _ _
  rw [hstep]
  exact cast_lam_subst hA2 hA1 hArr (fun x ↦
    (termTransformer c p' (snocArgs (fun j ↦ (u' j).weaken) x)
      (lastIdx (Γ.map (fun C ↦ C.substInd t β)) (A.substInd t β))).castTy
      (V := evidenceTy (A.substInd t β)) (by simp))

end Papers.arxiv_2603_14933
