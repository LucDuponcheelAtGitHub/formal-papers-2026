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

public import Papers.arxiv_2603_14933.Reduction

/-!
# Strong Normalization and Closed Normal-Form Shape (Proposition 2)

This module proves **Proposition 2** (`p:strong-normalization`, `main.tex:467-494`) of
Sebastian Enqvist-Pyk, *From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`),
for the repaired reduction relation `Step` / `PropStep` (adding projection and function-symbol
case-commutation rules to the five rules of `main.tex:450-463`):

- `step_terminating`: `Step` is strongly normalizing (`Relation.Terminating Step`) on all typed
  terms `Term L Γ U` (open or closed), and `propStep_terminating` on all `QfProp L Γ`.
- `closed_normal_form_shape`: every closed normal form term of type `U` is either a case
  distinction `[u if A else v]`, or has the canonical introduction shape for `U` (`ε` for `□`,
  a closed first-order `L`-term for `ι`, `(v, w)` for `V × W`, or `λ x. w` for `V → W`).

The proof follows Tait's reducibility method (as sketched in `main.tex:480-494`), refined to track
closedness and recursive case-branch structure.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Strong Normalization Helpers and Case-Branch Accessibility -/

/-- Strong normalization predicate on `L⁺`-terms via `Cslib`'s `Relation.SN`. -/
abbrev SNTerm {Γ : List Ty} {U : Ty} (t : Term L Γ U) : Prop :=
  Relation.SN (Step (L := L)) t

/-- Strong normalization predicate on quantifier-free propositions via `Cslib`'s `Relation.SN`. -/
abbrev SNProp {Γ : List Ty} (A : QfProp L Γ) : Prop :=
  Relation.SN (PropStep (L := L)) A

private theorem sn_of_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ {a a'}, r a a' → s (f a) (f a')) {a : α}
    (h : Relation.SN s (f a)) : Relation.SN r a :=
  Relation.SN.of_le (Relation.SN.onFun_of_image (f := f) h) (fun _ _ hab ↦ hf hab)

private theorem snTerm_of_fst {Γ : List Ty} {U V : Ty} {s : Term L Γ (.prod U V)}
    (h : SNTerm (.fst s)) : SNTerm s :=
  sn_of_map Term.fst (fun hs ↦ Step.fstCong hs) h

private theorem snTerm_of_app_left {Γ : List Ty} {U V : Ty} {f : Term L Γ (.arrow U V)}
    {a : Term L Γ U} (h : SNTerm (.app f a)) : SNTerm f :=
  sn_of_map (fun x ↦ Term.app x a) (fun hf ↦ Step.appL a hf) h

private theorem snProp_of_ite {Γ : List Ty} {U : Ty} {A : QfProp L Γ} {u v : Term L Γ U}
    (h : SNTerm (.ite A u v)) : SNProp A :=
  sn_of_map (fun X ↦ Term.ite X u v) (fun hA ↦ Step.iteCond u v hA) h

private theorem snTerm_of_ite_then {Γ : List Ty} {U : Ty} {A : QfProp L Γ} {u v : Term L Γ U}
    (h : SNTerm (.ite A u v)) : SNTerm u :=
  sn_of_map (fun x ↦ Term.ite A x v) (fun hu ↦ Step.iteThen A v hu) h

private theorem snTerm_of_ite_else {Γ : List Ty} {U : Ty} {A : QfProp L Γ} {u v : Term L Γ U}
    (h : SNTerm (.ite A u v)) : SNTerm v :=
  sn_of_map (fun y ↦ Term.ite A u y) (fun hv ↦ Step.iteElse A u hv) h

private theorem snTerm_of_subst0 {Γ : List Ty} {W U : Ty} {s : Term L (W :: Γ) U}
    {v : Term L Γ W} (h : SNTerm (s.subst0 v)) : SNTerm s :=
  sn_of_map (fun x ↦ x.subst0 v) (fun hs ↦ Step.subst0 v hs) h

private inductive CaseSubRed {U : Ty} : Term L [] U → Term L [] U → Prop where
  | step {u v : Term L [] U} : Step v u → CaseSubRed u v
  | iteThen {A : QfProp L []} {u v : Term L [] U} : CaseSubRed u (.ite A u v)
  | iteElse {A : QfProp L []} {u v : Term L [] U} : CaseSubRed v (.ite A u v)

private inductive IteBranchEq {U : Ty} : Term L [] U → Term L [] U → Prop where
  | refl (u : Term L [] U) : IteBranchEq u u
  | thenBranch {A : QfProp L []} {u₁ u₂ w : Term L [] U} :
      IteBranchEq w u₁ → IteBranchEq w (.ite A u₁ u₂)
  | elseBranch {A : QfProp L []} {u₁ u₂ w : Term L [] U} :
      IteBranchEq w u₂ → IteBranchEq w (.ite A u₁ u₂)

private theorem IteBranchEq.trans {U : Ty} {a b c : Term L [] U}
    (h₁ : IteBranchEq a b) (h₂ : IteBranchEq b c) : IteBranchEq a c := by
  induction h₂ with
  | refl => exact h₁
  | thenBranch _ ih => exact .thenBranch (ih h₁)
  | elseBranch _ ih => exact .elseBranch (ih h₁)

private theorem IteBranchEq.lift_step {U : Ty} {u v u' : Term L [] U}
    (hbr : IteBranchEq u v) (hstep : Step u u') :
    ∃ v', Step v v' ∧ IteBranchEq u' v' := by
  induction hbr with
  | refl => exact ⟨u', hstep, .refl u'⟩
  | thenBranch _ ih =>
    obtain ⟨v₁', h1, hbr'⟩ := ih hstep
    exact ⟨.ite _ v₁' _, .iteThen _ _ h1, .thenBranch hbr'⟩
  | elseBranch _ ih =>
    obtain ⟨v₂', h2, hbr'⟩ := ih hstep
    exact ⟨.ite _ _ v₂', .iteElse _ _ h2, .elseBranch hbr'⟩

private def Term.iteDepth {Γ : List Ty} {U : Ty} : Term L Γ U → ℕ
  | .ite _ u v => 1 + max u.iteDepth v.iteDepth
  | _ => 0

private theorem acc_caseSubRed_of_iteBranchEq {U : Ty} {v : Term L [] U}
    (hv : SNTerm v) : ∀ {u : Term L [] U}, IteBranchEq u v → Acc CaseSubRed u := by
  induction hv with
  | intro v _ ih_sn =>
    intro u hbr
    have hgen : ∀ n : ℕ, ∀ w : Term L [] U, w.iteDepth ≤ n → IteBranchEq w v →
        Acc CaseSubRed w := by
      intro n
      induction n with
      | zero =>
        intro w hw hbrw
        refine Acc.intro w (fun z hz ↦ ?_)
        cases hz with
        | step hstep =>
          obtain ⟨v', hv', hbr'⟩ := hbrw.lift_step hstep
          exact ih_sn v' hv' hbr'
        | iteThen => simp [Term.iteDepth] at hw
        | iteElse => simp [Term.iteDepth] at hw
      | succ n ih_n =>
        intro w hw hbrw
        refine Acc.intro w (fun z hz ↦ ?_)
        cases hz with
        | step hstep =>
          obtain ⟨v', hv', hbr'⟩ := hbrw.lift_step hstep
          exact ih_sn v' hv' hbr'
        | @iteThen A z u₂ =>
          have hz_le : z.iteDepth ≤ n := by
            simp only [Term.iteDepth] at hw
            omega
          exact ih_n z hz_le ((IteBranchEq.thenBranch (.refl z)).trans hbrw)
        | @iteElse A u₁ z =>
          have hz_le : z.iteDepth ≤ n := by
            simp only [Term.iteDepth] at hw
            omega
          exact ih_n z hz_le ((IteBranchEq.elseBranch (.refl z)).trans hbrw)
    exact hgen u.iteDepth u (le_refl _) hbr

private theorem SNTerm.acc_caseSubRed {U : Ty} {v : Term L [] U} (hv : SNTerm v) :
    Acc CaseSubRed v :=
  acc_caseSubRed_of_iteBranchEq hv (.refl v)

private def VecRel {n : ℕ} {α : Type*} (r : α → α → Prop)
    (g f : Fin n → α) : Prop :=
  ∃ i : Fin n, r (g i) (f i) ∧ ∀ j : Fin n, j ≠ i → g j = f j

private theorem acc_vecRel {n : ℕ} {α : Type*} {r : α → α → Prop} :
    ∀ f : Fin n → α, (∀ i, Acc r (f i)) → Acc (VecRel r) f := by
  induction n with
  | zero =>
    intro f _
    refine Acc.intro f (fun g ⟨i, _⟩ ↦ Fin.elim0 i)
  | succ n ih =>
    intro f hf
    have h0 : Acc r (f 0) := hf 0
    have htail : Acc (VecRel r) (fun i : Fin n ↦ f i.succ) :=
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hcomb : ∀ a : α, Acc r a → ∀ tl : Fin n → α, Acc (VecRel r) tl →
        Acc (VecRel r) (Fin.cons (α := fun _ ↦ α) a tl) := by
      intro a ha
      induction ha with
      | intro a ha_acc ih_a =>
        intro tl htl
        induction htl with
        | intro tl htl_acc ih_tl =>
          refine Acc.intro (Fin.cons (α := fun _ ↦ α) a tl) (fun g hg ↦ ?_)
          obtain ⟨i, hi, hrest⟩ := hg
          refine Fin.cases ?_ ?_ i hi hrest
          · intro h0g hrest0
            have hcons : g = Fin.cons (α := fun _ ↦ α) (g 0) tl := by
              funext j
              refine Fin.cases (by simp) (fun k ↦ ?_) j
              simpa using hrest0 k.succ (Fin.succ_ne_zero k)
            rw [hcons]
            exact ih_a (g 0) (by simpa using h0g) tl (Acc.intro tl htl_acc)
          · intro k hkg hrestk
            have hcons : g = Fin.cons (α := fun _ ↦ α) a (fun j : Fin n ↦ g j.succ) := by
              funext j
              refine Fin.cases ?_ (fun m ↦ by simp) j
              simpa using hrestk 0 (Fin.succ_ne_zero k).symm
            rw [hcons]
            refine ih_tl (fun j ↦ g j.succ) ⟨k, by simpa using hkg, fun j hj ↦ ?_⟩
            have hne : j.succ ≠ k.succ := fun h ↦ hj (Fin.succ_injective _ h)
            simpa using hrestk j.succ hne
    have hfeq : f = Fin.cons (α := fun _ ↦ α) (f 0) (fun i : Fin n ↦ f i.succ) := by
      funext j
      refine Fin.cases (by simp) (fun k ↦ by simp) j
    rw [hfeq]
    exact hcomb (f 0) h0 (fun i ↦ f i.succ) htail

/-! ### Normal Form Shapes and Tait Reducibility -/

private inductive NFShapeIota : Term L [] .iota → Prop where
  | fo (s : L.Term Empty) : NFShapeIota (Term.ofClosedFOTerm s)
  | ite {A : QfProp L []} {u v : Term L [] .iota} :
      NFShapeIota u → NFShapeIota v → NFShapeIota (.ite A u v)

private inductive NFShapeBox : Term L [] .box → Prop where
  | eps : NFShapeBox .eps
  | ite {A : QfProp L []} {u v : Term L [] .box} :
      NFShapeBox u → NFShapeBox v → NFShapeBox (.ite A u v)

private def Neutral {U : Ty} : Term L [] U → Prop
  | .fst _ => True
  | .snd _ => True
  | .app _ _ => True
  | _ => False

private def Red : ∀ {U : Ty}, Term L [] U → Prop
  | .iota, t => t.IsClosed ∧ SNTerm t ∧
      ∀ n, Steps t n → Relation.Normal (Step (L := L)) n → NFShapeIota n
  | .box, t => t.IsClosed ∧ SNTerm t ∧
      ∀ n, Steps t n → Relation.Normal (Step (L := L)) n → NFShapeBox n
  | .prod _ _, t => t.IsClosed ∧ Red (.fst t) ∧ Red (.snd t)
  | .arrow U _, t => t.IsClosed ∧ ∀ v : Term L [] U, Red v → Red (.app t v)

private theorem Red.isClosed {U : Ty} {t : Term L [] U} (h : Red t) : t.IsClosed := by
  cases U <;> exact h.1

private theorem steps_ite_inv {Γ : List Ty} {U : Ty} {A : QfProp L Γ} {u v w : Term L Γ U}
    (h : Steps (.ite A u v) w) :
    ∃ A' u' v', w = .ite A' u' v' ∧ PropSteps A A' ∧ Steps u u' ∧ Steps v v' := by
  induction h with
  | refl => exact ⟨A, u, v, rfl, .refl, .refl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨A', u', v', heq, hA, hu, hv⟩ := ih
    subst heq
    cases hstep with
    | iteCond _ _ hA' => exact ⟨_, u', v', rfl, .tail hA hA', hu, hv⟩
    | iteThen _ _ hu' => exact ⟨A', _, v', rfl, hA, .tail hu hu', hv⟩
    | iteElse _ _ hv' => exact ⟨A', u', _, rfl, hA, hu, .tail hv hv'⟩

private theorem NFShapeIota.of_ite {A : QfProp L []} {u v : Term L [] .iota}
    (h : NFShapeIota (.ite A u v)) : NFShapeIota u ∧ NFShapeIota v := by
  generalize heq : Term.ite A u v = w at h
  cases h with
  | fo s =>
    cases s with
    | var e => exact Empty.elim e
    | func _ _ => cases heq
  | ite h1 h2 =>
    cases heq
    exact ⟨h1, h2⟩

private theorem NFShapeIota.cases_ite_or_fo {t : Term L [] .iota} (h : NFShapeIota t) :
    t.IsClosedFOTerm ∨ ∃ A u v, t = .ite A u v := by
  cases h with
  | fo s => exact Or.inl ⟨s, rfl⟩
  | ite _ _ => exact Or.inr ⟨_, _, _, rfl⟩

private theorem NFShapeBox.of_ite {A : QfProp L []} {u v : Term L [] .box}
    (h : NFShapeBox (.ite A u v)) : NFShapeBox u ∧ NFShapeBox v := by
  cases h with
  | ite h1 h2 => exact ⟨h1, h2⟩

private theorem steps_ite {Γ : List Ty} {U : Ty} {A A' : QfProp L Γ} {u u' v v' : Term L Γ U}
    (hA : PropSteps A A') (hu : Steps u u') (hv : Steps v v') :
    Steps (.ite A u v) (.ite A' u' v') := by
  have h1 : Steps (.ite A u v) (.ite A' u v) := by
    induction hA with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (.iteCond u v hstep)
  have h2 : Steps (.ite A' u v) (.ite A' u' v) := by
    induction hu with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (.iteThen A' v hstep)
  have h3 : Steps (.ite A' u' v) (.ite A' u' v') := by
    induction hv with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (.iteElse A' u' hstep)
  exact h1.trans (h2.trans h3)

private theorem snTerm_ite {Γ : List Ty} {U : Ty} {A : QfProp L Γ} {u v : Term L Γ U}
    (hA : SNProp A) (hu : SNTerm u) (hv : SNTerm v) : SNTerm (.ite A u v) := by
  induction hA generalizing u v with
  | intro A _ ihA =>
    induction hu generalizing v with
    | intro u hu_acc ihu =>
      induction hv with
      | intro v hv_acc ihv =>
        refine Relation.SN.intro (fun w hw ↦ ?_)
        cases hw with
        | iteCond _ _ hA' =>
          exact ihA _ hA' (Acc.intro u hu_acc) (Acc.intro v hv_acc)
        | iteThen _ _ hu' =>
          exact ihu _ hu' (Acc.intro v hv_acc)
        | iteElse _ _ hv' =>
          exact ihv _ hv'

private theorem normal_ite {Γ : List Ty} {U : Ty} {A : QfProp L Γ} {u v : Term L Γ U}
    (hA : Relation.Normal (PropStep (L := L)) A)
    (hu : Relation.Normal (Step (L := L)) u)
    (hv : Relation.Normal (Step (L := L)) v) :
    Relation.Normal (Step (L := L)) (.ite A u v) := by
  rintro ⟨w, hw⟩
  cases hw with
  | iteCond _ _ h => exact hA ⟨_, h⟩
  | iteThen _ _ h => exact hu ⟨_, h⟩
  | iteElse _ _ h => exact hv ⟨_, h⟩

private theorem normal_of_ite {Γ : List Ty} {U : Ty} {A : QfProp L Γ} {u v : Term L Γ U}
    (h : Relation.Normal (Step (L := L)) (.ite A u v)) :
    Relation.Normal (Step (L := L)) u ∧ Relation.Normal (Step (L := L)) v :=
  ⟨fun ⟨_, hu'⟩ ↦ h ⟨_, .iteThen A v hu'⟩, fun ⟨_, hv'⟩ ↦ h ⟨_, .iteElse A u hv'⟩⟩

private theorem normal_ofClosedFOTerm {Γ : List Ty} (s : L.Term Empty) :
    Relation.Normal (Step (L := L)) (Term.ofClosedFOTerm (Γ := Γ) s) := by
  induction s with
  | var e => exact Empty.elim e
  | func f ts ih =>
    rintro ⟨w, hw⟩
    cases hw with
    | funcIte _ _ i A u v hi =>
      dsimp only at hi
      cases hts : ts i with
      | var e => exact Empty.elim e
      | func _ _ => rw [hts] at hi; cases hi
    | funcArg _ _ i harg => exact ih i ⟨_, harg⟩

private theorem normal_eps {Γ : List Ty} :
    Relation.Normal (Step (L := L) (Γ := Γ)) .eps := by
  rintro ⟨w, hw⟩; cases hw

private theorem normal_inhabitant (c : L.Constants) {Γ : List Ty} (U : Ty) :
    Relation.Normal (Step (L := L)) (Term.inhabitant c (Γ := Γ) U) := by
  induction U generalizing Γ with
  | iota =>
    rw [Term.inhabitant_iota, ← Term.ofClosedFOTerm_const]
    exact normal_ofClosedFOTerm c.term
  | box => exact normal_eps
  | prod U V ihU ihV =>
    rintro ⟨w, hw⟩
    cases hw with
    | pairL _ h => exact ihU ⟨_, h⟩
    | pairR _ h => exact ihV ⟨_, h⟩
  | arrow U V _ ihV =>
    rintro ⟨w, hw⟩
    cases hw with
    | lamCong h => exact ihV ⟨_, h⟩

private theorem inhabitant_not_ite (c : L.Constants) {Γ : List Ty} (U : Ty)
    (A : QfProp L Γ) (u v : Term L Γ U) :
    Term.inhabitant c U ≠ .ite A u v := by
  cases U <;> simp [Term.const_eq_func]

private structure RedProps (c : L.Constants) (U : Ty) : Prop where
  sn : ∀ {t : Term L [] U}, Red t → SNTerm t
  step : ∀ {t t' : Term L [] U}, Red t → Step t t' → Red t'
  cr3 : ∀ {t : Term L [] U}, t.IsClosed → Neutral t →
      Relation.Reducible (Step (L := L)) t → (∀ t', Step t t' → Red t') → Red t
  ite : ∀ {A : QfProp L []} {u v : Term L [] U},
      A.IsClosed → SNProp A → Red u → Red v → Red (.ite A u v)
  ite_inv : ∀ {A : QfProp L []} {u v : Term L [] U},
      Red (.ite A u v) → Red u ∧ Red v
  inhab : Red (Term.inhabitant c (Γ := []) U)

private theorem isClosed_ite {U : Ty} {A : QfProp L []} {u v : Term L [] U}
    (hA : A.IsClosed) (hu : u.IsClosed) (hv : v.IsClosed) :
    (Term.ite A u v).IsClosed := by
  change A.freeIndVars ∪ u.freeIndVars ∪ v.freeIndVars = ∅
  rw [show A.freeIndVars = ∅ from hA, show u.freeIndVars = ∅ from hu,
    show v.freeIndVars = ∅ from hv]
  simp

private theorem isClosed_pair {U V : Ty} {u : Term L [] U} {v : Term L [] V}
    (hu : u.IsClosed) (hv : v.IsClosed) : (Term.pair u v).IsClosed := by
  change u.freeIndVars ∪ v.freeIndVars = ∅
  rw [show u.freeIndVars = ∅ from hu, show v.freeIndVars = ∅ from hv]
  simp

private theorem isClosed_app {U V : Ty} {f : Term L [] (.arrow U V)} {u : Term L [] U}
    (hf : f.IsClosed) (hu : u.IsClosed) : (Term.app f u).IsClosed := by
  change f.freeIndVars ∪ u.freeIndVars = ∅
  rw [show f.freeIndVars = ∅ from hf, show u.freeIndVars = ∅ from hu]
  simp

private theorem propStep_isClosed {A A' : QfProp L []} (hA : A.IsClosed) (h : PropStep A A') :
    A'.IsClosed := by
  rw [QfProp.isClosed_iff, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hx' := PropStep.freeIndVars_subset h hx
  rw [QfProp.isClosed_iff.mp hA] at hx'
  exact Finset.notMem_empty x hx'

private theorem isClosed_of_ite {U : Ty} {A : QfProp L []} {u v : Term L [] U}
    (h : (Term.ite A u v).IsClosed) :
    A.IsClosed ∧ u.IsClosed ∧ v.IsClosed := by
  rw [Term.isClosed_iff] at h
  simp only [Term.freeIndVars, Finset.union_eq_empty] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem red_pair_of_props {c : L.Constants} {V W : Ty}
    (hV : RedProps c V) (hW : RedProps c W)
    {u : Term L [] V} {v : Term L [] W} (hu : Red u) (hv : Red v) :
    Red (.pair u v) := by
  have hcl : (Term.pair u v).IsClosed := isClosed_pair hu.isClosed hv.isClosed
  have hfst : ∀ {u : Term L [] V} {v : Term L [] W},
      SNTerm u → SNTerm v → Red u → Red v → Red (.fst (.pair u v)) := by
    intro u v hsu hsv
    induction hsu generalizing v with
    | intro u _ ihu =>
      induction hsv with
      | intro v hv_acc ihv =>
        intro hu hv
        refine hV.cr3 (isClosed_pair hu.isClosed hv.isClosed) trivial ⟨u, .fstPair u v⟩
          (fun w hw ↦ ?_)
        cases hw with
        | fstPair => exact hu
        | fstCong hpair =>
          cases hpair with
          | pairL _ hu' =>
            exact ihu _ hu' (Acc.intro v hv_acc) (hV.step hu hu') hv
          | pairR _ hv' =>
            exact ihv _ hv' hu (hW.step hv hv')
  have hsnd : ∀ {u : Term L [] V} {v : Term L [] W},
      SNTerm u → SNTerm v → Red u → Red v → Red (.snd (.pair u v)) := by
    intro u v hsu hsv
    induction hsu generalizing v with
    | intro u _ ihu =>
      induction hsv with
      | intro v hv_acc ihv =>
        intro hu hv
        refine hW.cr3 (isClosed_pair hu.isClosed hv.isClosed) trivial ⟨v, .sndPair u v⟩
          (fun w hw ↦ ?_)
        cases hw with
        | sndPair => exact hv
        | sndCong hpair =>
          cases hpair with
          | pairL _ hu' =>
            exact ihu _ hu' (Acc.intro v hv_acc) (hV.step hu hu') hv
          | pairR _ hv' =>
            exact ihv _ hv' hu (hW.step hv hv')
  exact ⟨hcl, hfst (hV.sn hu) (hW.sn hv) hu hv, hsnd (hV.sn hu) (hW.sn hv) hu hv⟩

private theorem red_lam_of_props {c : L.Constants} {V W : Ty}
    (hV : RedProps c V) (hW : RedProps c W)
    {s : Term L [V] W} (hcl : s.freeIndVars = ∅)
    (hs : ∀ v : Term L [] V, Red v → Red (s.subst0 v)) :
    Red (.lam s) := by
  have hsn_s : SNTerm s := snTerm_of_subst0 (hW.sn (hs (Term.inhabitant c V) hV.inhab))
  have happ : ∀ {s : Term L [V] W}, SNTerm s → s.freeIndVars = ∅ →
      (∀ v, Red v → Red (s.subst0 v)) →
      ∀ {v : Term L [] V}, Acc CaseSubRed v → Red v → Red (.app (.lam s) v) := by
    intro s hsn
    induction hsn with
    | intro s _ ihs =>
      intro hcl hs v hacc
      induction hacc with
      | intro v hv_acc ihv =>
        intro hv
        have hcl_app : (Term.app (.lam s) v).IsClosed := isClosed_app hcl hv.isClosed
        refine hW.cr3 hcl_app trivial ⟨s.subst0 v, .beta s v⟩ (fun w hw ↦ ?_)
        cases hw with
        | beta => exact hs v hv
        | appIteR _ A v₁ v₂ =>
          have ⟨hAcl, _, _⟩ := isClosed_of_ite hv.isClosed
          have hAsn : SNProp A := snProp_of_ite (hV.sn hv)
          have ⟨hv₁, hv₂⟩ := hV.ite_inv hv
          exact hW.ite hAcl hAsn (ihv v₁ .iteThen hv₁) (ihv v₂ .iteElse hv₂)
        | appL _ hlam =>
          cases hlam with
          | @lamCong _ _ _ _ s' hs' =>
            have hcl' : s'.freeIndVars = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              have hx' := Step.freeIndVars_subset hs' hx
              rw [hcl] at hx'
              exact Finset.notMem_empty x hx'
            refine ihs s' hs' hcl' (fun u hu ↦ hW.step (hs u hu) (.subst0 u hs'))
              (Acc.intro v hv_acc) hv
        | appR _ hv' =>
          exact ihv _ (.step hv') (hV.step hv hv')
  exact ⟨hcl, fun v hv ↦ happ hsn_s hcl hs (hV.sn hv).acc_caseSubRed hv⟩

private theorem redProps_all (c : L.Constants) (U : Ty) : RedProps c U := by
  induction U with
  | iota =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t h; exact h.2.1
    · intro t t' h hstep
      refine ⟨Steps.isClosed h.1 (.single hstep), Relation.SN.of_rel h.2.1 hstep,
        fun n hsteps hn ↦ h.2.2 n (.head hstep hsteps) hn⟩
    · intro t hcl _ ⟨t₁, ht₁⟩ hall
      refine ⟨hcl, Relation.SN.intro (fun t' ht' ↦ (hall t' ht').2.1), fun n hsteps hn ↦ ?_⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl => exact False.elim (hn ⟨t₁, ht₁⟩)
      | head hstep hrest _ => exact (hall _ hstep).2.2 n hrest hn
    · intro A u v hA hAsn hu hv
      refine ⟨isClosed_ite hA hu.1 hv.1, snTerm_ite hAsn hu.2.1 hv.2.1, fun n hsteps hn ↦ ?_⟩
      obtain ⟨A', u', v', heq, _, hu', hv'⟩ := steps_ite_inv hsteps
      subst heq
      have ⟨hnu', hnv'⟩ := normal_of_ite hn
      exact .ite (hu.2.2 u' hu' hnu') (hv.2.2 v' hv' hnv')
    · intro A u v h
      have ⟨_, hucl, hvcl⟩ := isClosed_of_ite h.1
      have hAsn : SNProp A := snProp_of_ite h.2.1
      have husn : SNTerm u := snTerm_of_ite_then h.2.1
      have hvsn : SNTerm v := snTerm_of_ite_else h.2.1
      obtain ⟨A₀, hA₀, hnA₀⟩ := hAsn.normalizable
      obtain ⟨u₀, hu₀, hnu₀⟩ := husn.normalizable
      obtain ⟨v₀, hv₀, hnv₀⟩ := hvsn.normalizable
      refine ⟨⟨hucl, husn, fun n hn hnn ↦ ?_⟩, ⟨hvcl, hvsn, fun n hn hnn ↦ ?_⟩⟩
      · exact (NFShapeIota.of_ite
          (h.2.2 (.ite A₀ n v₀) (steps_ite hA₀ hn hv₀) (normal_ite hnA₀ hnn hnv₀))).1
      · exact (NFShapeIota.of_ite
          (h.2.2 (.ite A₀ u₀ n) (steps_ite hA₀ hu₀ hn) (normal_ite hnA₀ hnu₀ hnn))).2
    · refine ⟨Term.isClosed_inhabitant c .iota,
        Relation.SN.of_normal (normal_inhabitant c .iota), fun n hsteps _ ↦ ?_⟩
      have heq := Relation.Normal.reflTransGen_eq (normal_inhabitant c .iota) hsteps
      subst heq
      rw [Term.inhabitant_iota, ← Term.ofClosedFOTerm_const]
      exact .fo c.term
  | box =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t h; exact h.2.1
    · intro t t' h hstep
      refine ⟨Steps.isClosed h.1 (.single hstep), Relation.SN.of_rel h.2.1 hstep,
        fun n hsteps hn ↦ h.2.2 n (.head hstep hsteps) hn⟩
    · intro t hcl _ ⟨t₁, ht₁⟩ hall
      refine ⟨hcl, Relation.SN.intro (fun t' ht' ↦ (hall t' ht').2.1), fun n hsteps hn ↦ ?_⟩
      cases hsteps using Relation.ReflTransGen.head_induction_on with
      | refl => exact False.elim (hn ⟨t₁, ht₁⟩)
      | head hstep hrest _ => exact (hall _ hstep).2.2 n hrest hn
    · intro A u v hA hAsn hu hv
      refine ⟨isClosed_ite hA hu.1 hv.1, snTerm_ite hAsn hu.2.1 hv.2.1, fun n hsteps hn ↦ ?_⟩
      obtain ⟨A', u', v', heq, _, hu', hv'⟩ := steps_ite_inv hsteps
      subst heq
      have ⟨hnu', hnv'⟩ := normal_of_ite hn
      exact .ite (hu.2.2 u' hu' hnu') (hv.2.2 v' hv' hnv')
    · intro A u v h
      have ⟨_, hucl, hvcl⟩ := isClosed_of_ite h.1
      have hAsn : SNProp A := snProp_of_ite h.2.1
      have husn : SNTerm u := snTerm_of_ite_then h.2.1
      have hvsn : SNTerm v := snTerm_of_ite_else h.2.1
      obtain ⟨A₀, hA₀, hnA₀⟩ := hAsn.normalizable
      obtain ⟨u₀, hu₀, hnu₀⟩ := husn.normalizable
      obtain ⟨v₀, hv₀, hnv₀⟩ := hvsn.normalizable
      refine ⟨⟨hucl, husn, fun n hn hnn ↦ ?_⟩, ⟨hvcl, hvsn, fun n hn hnn ↦ ?_⟩⟩
      · exact (NFShapeBox.of_ite
          (h.2.2 (.ite A₀ n v₀) (steps_ite hA₀ hn hv₀) (normal_ite hnA₀ hnn hnv₀))).1
      · exact (NFShapeBox.of_ite
          (h.2.2 (.ite A₀ u₀ n) (steps_ite hA₀ hu₀ hn) (normal_ite hnA₀ hnu₀ hnn))).2
    · refine ⟨Term.isClosed_inhabitant c .box,
        Relation.SN.of_normal (normal_inhabitant c .box), fun n hsteps _ ↦ ?_⟩
      have heq := Relation.Normal.reflTransGen_eq (normal_inhabitant c .box) hsteps
      subst heq
      exact .eps
  | prod V W ihV ihW =>
    have hsn : ∀ {t : Term L [] (.prod V W)}, Red t → SNTerm t :=
      fun h ↦ snTerm_of_fst (ihV.sn h.2.1)
    have hstep : ∀ {t t' : Term L [] (.prod V W)}, Red t → Step t t' → Red t' :=
      fun h hs ↦ ⟨Steps.isClosed h.1 (.single hs),
        ihV.step h.2.1 (.fstCong hs), ihW.step h.2.2 (.sndCong hs)⟩
    have hcr3 : ∀ {t : Term L [] (.prod V W)}, t.IsClosed → Neutral t →
        Relation.Reducible (Step (L := L)) t → (∀ t', Step t t' → Red t') → Red t := by
      intro t hcl hneu ⟨t₁, ht₁⟩ hall
      refine ⟨hcl, ?_, ?_⟩
      · refine ihV.cr3 hcl trivial ⟨.fst t₁, .fstCong ht₁⟩ (fun w hw ↦ ?_)
        cases hw with
        | fstPair => cases hneu
        | fstIte => cases hneu
        | fstCong ht' => exact (hall _ ht').2.1
      · refine ihW.cr3 hcl trivial ⟨.snd t₁, .sndCong ht₁⟩ (fun w hw ↦ ?_)
        cases hw with
        | sndPair => cases hneu
        | sndIte => cases hneu
        | sndCong ht' => exact (hall _ ht').2.2
    have hite : ∀ {A : QfProp L []} {u v : Term L [] (.prod V W)},
        A.IsClosed → SNProp A → Red u → Red v → Red (.ite A u v) := by
      intro A u v hA hAsn hu hv
      have hfst : ∀ {A : QfProp L []} {u v : Term L [] (.prod V W)},
          SNProp A → SNTerm u → SNTerm v →
          A.IsClosed → Red u → Red v → Red (.fst (.ite A u v)) := by
        intro A u v hAsn husn hvsn
        induction hAsn generalizing u v with
        | intro A hAacc ihA =>
          induction husn generalizing v with
          | intro u huacc ihu =>
            induction hvsn with
            | intro v hvacc ihv =>
              intro hA hu hv
              have hcl := isClosed_ite hA hu.1 hv.1
              refine ihV.cr3 hcl trivial ⟨.ite A (.fst u) (.fst v), .fstIte A u v⟩ (fun w hw ↦ ?_)
              cases hw with
              | fstIte => exact ihV.ite hA (Acc.intro A hAacc) hu.2.1 hv.2.1
              | fstCong hite' =>
                cases hite' with
                | iteCond _ _ hA' =>
                  exact ihA _ hA' (Acc.intro u huacc) (Acc.intro v hvacc)
                    (propStep_isClosed hA hA') hu hv
                | iteThen _ _ hu' =>
                  exact ihu _ hu' (Acc.intro v hvacc) hA (hstep hu hu') hv
                | iteElse _ _ hv' =>
                  exact ihv _ hv' hA hu (hstep hv hv')
      have hsnd : ∀ {A : QfProp L []} {u v : Term L [] (.prod V W)},
          SNProp A → SNTerm u → SNTerm v →
          A.IsClosed → Red u → Red v → Red (.snd (.ite A u v)) := by
        intro A u v hAsn husn hvsn
        induction hAsn generalizing u v with
        | intro A hAacc ihA =>
          induction husn generalizing v with
          | intro u huacc ihu =>
            induction hvsn with
            | intro v hvacc ihv =>
              intro hA hu hv
              have hcl := isClosed_ite hA hu.1 hv.1
              refine ihW.cr3 hcl trivial ⟨.ite A (.snd u) (.snd v), .sndIte A u v⟩ (fun w hw ↦ ?_)
              cases hw with
              | sndIte => exact ihW.ite hA (Acc.intro A hAacc) hu.2.2 hv.2.2
              | sndCong hite' =>
                cases hite' with
                | iteCond _ _ hA' =>
                  exact ihA _ hA' (Acc.intro u huacc) (Acc.intro v hvacc)
                    (propStep_isClosed hA hA') hu hv
                | iteThen _ _ hu' =>
                  exact ihu _ hu' (Acc.intro v hvacc) hA (hstep hu hu') hv
                | iteElse _ _ hv' =>
                  exact ihv _ hv' hA hu (hstep hv hv')
      exact ⟨isClosed_ite hA hu.1 hv.1,
        hfst hAsn (hsn hu) (hsn hv) hA hu hv,
        hsnd hAsn (hsn hu) (hsn hv) hA hu hv⟩
    have hite_inv : ∀ {A : QfProp L []} {u v : Term L [] (.prod V W)},
        Red (.ite A u v) → Red u ∧ Red v := by
      intro A u v h
      have ⟨_, hucl, hvcl⟩ := isClosed_of_ite h.1
      have ⟨hfu, hfv⟩ := ihV.ite_inv (ihV.step h.2.1 (.fstIte A u v))
      have ⟨hsu, hsv⟩ := ihW.ite_inv (ihW.step h.2.2 (.sndIte A u v))
      exact ⟨⟨hucl, hfu, hsu⟩, ⟨hvcl, hfv, hsv⟩⟩
    exact ⟨hsn, hstep, hcr3, hite, hite_inv, red_pair_of_props ihV ihW ihV.inhab ihW.inhab⟩
  | arrow V W ihV ihW =>
    have hsn : ∀ {t : Term L [] (.arrow V W)}, Red t → SNTerm t :=
      fun h ↦ snTerm_of_app_left (ihW.sn (h.2 (Term.inhabitant c V) ihV.inhab))
    have hstep : ∀ {t t' : Term L [] (.arrow V W)}, Red t → Step t t' → Red t' :=
      fun h hs ↦ ⟨Steps.isClosed h.1 (.single hs),
        fun v hv ↦ ihW.step (h.2 v hv) (.appL v hs)⟩
    have hcr3 : ∀ {t : Term L [] (.arrow V W)}, t.IsClosed → Neutral t →
        Relation.Reducible (Step (L := L)) t → (∀ t', Step t t' → Red t') → Red t := by
      intro t hcl hneu ⟨t₁, ht₁⟩ hall
      refine ⟨hcl, fun v hv ↦ ?_⟩
      have hacc := (ihV.sn hv).acc_caseSubRed
      induction hacc with
      | intro v _ ihv =>
        have hcl_app : (Term.app t v).IsClosed := isClosed_app hcl hv.isClosed
        refine ihW.cr3 hcl_app trivial ⟨.app t₁ v, .appL v ht₁⟩ (fun w hw ↦ ?_)
        cases hw with
        | beta => cases hneu
        | appIteL => cases hneu
        | appIteR _ A v₁ v₂ =>
          have ⟨hAcl, _, _⟩ := isClosed_of_ite hv.isClosed
          have hAsn : SNProp A := snProp_of_ite (ihV.sn hv)
          have ⟨hv₁, hv₂⟩ := ihV.ite_inv hv
          exact ihW.ite hAcl hAsn (ihv v₁ .iteThen hv₁) (ihv v₂ .iteElse hv₂)
        | appL _ ht' => exact (hall _ ht').2 v hv
        | appR _ hv' => exact ihv _ (.step hv') (ihV.step hv hv')
    have hite : ∀ {A : QfProp L []} {f g : Term L [] (.arrow V W)},
        A.IsClosed → SNProp A → Red f → Red g → Red (.ite A f g) := by
      intro A f g hA hAsn hf hg
      have happ : ∀ {A : QfProp L []} (hAsn : SNProp A)
          {f : Term L [] (.arrow V W)} (hfsn : SNTerm f)
          {g : Term L [] (.arrow V W)} (hgsn : SNTerm g)
          {v : Term L [] V} (hvcc : Acc CaseSubRed v),
          A.IsClosed → Red f → Red g → Red v → Red (.app (.ite A f g) v) := by
        intro A hAsn
        induction hAsn with
        | intro A hAacc ihA =>
          intro f hfsn
          induction hfsn with
          | intro f hfacc ihf =>
            intro g hgsn
            induction hgsn with
            | intro g hgacc ihg =>
              intro v hvcc
              induction hvcc with
              | intro v hvacc ihv =>
                intro hA hf hg hv
                have hcl : (Term.app (.ite A f g) v).IsClosed :=
                  isClosed_app (isClosed_ite hA hf.1 hg.1) hv.isClosed
                refine ihW.cr3 hcl trivial ⟨.ite A (.app f v) (.app g v), .appIteL A f g v⟩
                  (fun w hw ↦ ?_)
                cases hw with
                | appIteL =>
                  exact ihW.ite hA (Acc.intro A hAacc) (hf.2 v hv) (hg.2 v hv)
                | appIteR _ B v₁ v₂ =>
                  have ⟨hBcl, _, _⟩ := isClosed_of_ite hv.isClosed
                  have hBsn : SNProp B := snProp_of_ite (ihV.sn hv)
                  have ⟨hv₁, hv₂⟩ := ihV.ite_inv hv
                  exact ihW.ite hBcl hBsn (ihv v₁ .iteThen hA hf hg hv₁)
                    (ihv v₂ .iteElse hA hf hg hv₂)
                | appL _ hite' =>
                  cases hite' with
                  | iteCond _ _ hA' =>
                    exact ihA _ hA' (Acc.intro f hfacc) (Acc.intro g hgacc)
                      (Acc.intro v hvacc) (propStep_isClosed hA hA') hf hg hv
                  | iteThen _ _ hf' =>
                    exact ihf _ hf' (Acc.intro g hgacc) (Acc.intro v hvacc) hA (hstep hf hf') hg hv
                  | iteElse _ _ hg' =>
                    exact ihg _ hg' (Acc.intro v hvacc) hA hf (hstep hg hg') hv
                | appR _ hv' =>
                  exact ihv _ (.step hv') hA hf hg (ihV.step hv hv')
      exact ⟨isClosed_ite hA hf.1 hg.1,
        fun v hv ↦ happ hAsn (hsn hf) (hsn hg) (ihV.sn hv).acc_caseSubRed hA hf hg hv⟩
    have hite_inv : ∀ {A : QfProp L []} {f g : Term L [] (.arrow V W)},
        Red (.ite A f g) → Red f ∧ Red g := by
      intro A f g h
      have ⟨_, hfcl, hgcl⟩ := isClosed_of_ite h.1
      refine ⟨⟨hfcl, fun v hv ↦ ?_⟩, ⟨hgcl, fun v hv ↦ ?_⟩⟩
      · exact (ihW.ite_inv (ihW.step (h.2 v hv) (.appIteL A f g v))).1
      · exact (ihW.ite_inv (ihW.step (h.2 v hv) (.appIteL A f g v))).2
    have hinhab : Red (Term.inhabitant c (Γ := []) (.arrow V W)) := by
      refine red_lam_of_props ihV ihW (Term.freeIndVars_inhabitant c W) (fun v _ ↦ ?_)
      simpa using ihW.inhab
    exact ⟨hsn, hstep, hcr3, hite, hite_inv, hinhab⟩

/-! ### Function-Symbol Reducibility and Fundamental Theorem -/

private theorem red_func (c : L.Constants) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → Term L [] .iota) (hts : ∀ i, Red (ts i)) :
    Red (.func f ts) := by
  have hIota := redProps_all c .iota
  have hacc : Acc (VecRel CaseSubRed) ts :=
    acc_vecRel ts (fun i ↦ (hIota.sn (hts i)).acc_caseSubRed)
  induction hacc with
  | intro ts _ ih =>
    have hcl : (Term.func f ts).IsClosed := by
      rw [Term.isClosed_iff, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Term.freeIndVars, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨i, hi⟩ := hx
      have hci : (ts i).freeIndVars = ∅ := (hts i).1
      rw [hci] at hi
      exact Finset.notMem_empty x hi
    by_cases hall : ∀ i : Fin n, (ts i).IsClosedFOTerm
    · choose s hs using hall
      have heq : Term.func f ts = Term.ofClosedFOTerm (.func f s) := by
        simp only [Term.ofClosedFOTerm_func]
        congr 1
        funext i
        exact hs i
      refine ⟨hcl, ?_, ?_⟩
      · rw [heq]; exact Relation.SN.of_normal (normal_ofClosedFOTerm _)
      · intro m hm _
        rw [heq] at hm
        have hmeq := Relation.Normal.reflTransGen_eq (normal_ofClosedFOTerm _) hm
        subst hmeq
        exact .fo _
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hred : Relation.Reducible (Step (L := L)) (.func f ts) := by
        by_cases hnorm : Relation.Normal (Step (L := L)) (ts i₀)
        · rcases ((hts i₀).2.2 (ts i₀) .refl hnorm).cases_ite_or_fo with hfo | ⟨A, u, v, hite⟩
          · exact False.elim (hi₀ hfo)
          · exact ⟨.ite A (.func f (Function.update ts i₀ u))
              (.func f (Function.update ts i₀ v)), .funcIte f ts i₀ A u v hite⟩
        · simp only [Relation.Normal, not_not] at hnorm
          obtain ⟨u, hu⟩ := hnorm
          exact ⟨.func f (Function.update ts i₀ u), .funcArg f ts i₀ hu⟩
      have hstep_red : ∀ w, Step (.func f ts) w → Red w := by
        intro w hw
        cases hw with
        | funcIte _ _ i A u v hi =>
          have hti : Red (.ite A u v) := hi ▸ hts i
          have ⟨hAcl, _, _⟩ := isClosed_of_ite hti.1
          have hAsn : SNProp A := snProp_of_ite (hIota.sn hti)
          have ⟨hu, hv⟩ := hIota.ite_inv hti
          have h1 : Red (.func f (Function.update ts i u)) := by
            refine ih _ ⟨i, ?_, fun j hj ↦ Function.update_of_ne hj u ts⟩ (fun j ↦ ?_)
            · simp only [Function.update_self]; rw [hi]; exact .iteThen
            · by_cases hj : j = i
              · subst hj; simpa using hu
              · simpa [hj] using hts j
          have h2 : Red (.func f (Function.update ts i v)) := by
            refine ih _ ⟨i, ?_, fun j hj ↦ Function.update_of_ne hj v ts⟩ (fun j ↦ ?_)
            · simp only [Function.update_self]; rw [hi]; exact .iteElse
            · by_cases hj : j = i
              · subst hj; simpa using hv
              · simpa [hj] using hts j
          exact hIota.ite hAcl hAsn h1 h2
        | funcArg _ _ i hu =>
          refine ih _ ⟨i, ?_, fun j hj ↦ Function.update_of_ne hj _ ts⟩ (fun j ↦ ?_)
          · simp only [Function.update_self]; exact .step hu
          · by_cases hj : j = i
            · subst hj; simpa using hIota.step (hts j) hu
            · simpa [hj] using hts j
      obtain ⟨w₁, hw₁⟩ := hred
      refine ⟨hcl, Relation.SN.intro (fun w hw ↦ (hstep_red w hw).2.1), fun m hm hnm ↦ ?_⟩
      cases hm using Relation.ReflTransGen.head_induction_on with
      | refl => exact False.elim (hnm ⟨w₁, hw₁⟩)
      | head hstep hrest _ => exact (hstep_red _ hstep).2.2 m hrest hnm

private theorem snProp_rel {Γ : List Ty} {n : ℕ} (r : L.Relations n)
    (ts : Fin n → Term L Γ .iota) (hts : ∀ i, SNTerm (ts i)) :
    SNProp (.rel r ts) := by
  have hacc : Acc (VecRel (fun a b ↦ Step b a)) ts := acc_vecRel ts hts
  clear hts
  induction hacc with
  | intro ts _ ih =>
    refine Relation.SN.intro (fun B hB ↦ ?_)
    cases hB with
    | relArg _ _ i hu =>
      exact ih _ ⟨i, by simpa using hu, fun j hj ↦ Function.update_of_ne hj _ ts⟩

private theorem snProp_eq {Γ : List Ty} {U : Ty} {u v : Term L Γ U}
    (hu : SNTerm u) (hv : SNTerm v) : SNProp (.eq u v) := by
  induction hu generalizing v with
  | intro u _ ihu =>
    induction hv with
    | intro v hv_acc ihv =>
      refine Relation.SN.intro (fun B hB ↦ ?_)
      cases hB with
      | eqL _ hu' => exact ihu _ hu' (Acc.intro v hv_acc)
      | eqR _ hv' => exact ihv _ hv'

private theorem snProp_or {Γ : List Ty} {A B : QfProp L Γ}
    (hA : SNProp A) (hB : SNProp B) : SNProp (.or A B) := by
  induction hA generalizing B with
  | intro A _ ihA =>
    induction hB with
    | intro B hB_acc ihB =>
      refine Relation.SN.intro (fun C hC ↦ ?_)
      cases hC with
      | orL _ hA' => exact ihA _ hA' (Acc.intro B hB_acc)
      | orR _ hB' => exact ihB _ hB'

private theorem snProp_not {Γ : List Ty} {A : QfProp L Γ} (hA : SNProp A) :
    SNProp (.not A) := by
  induction hA with
  | intro A _ ihA =>
    refine Relation.SN.intro (fun C hC ↦ ?_)
    cases hC with
    | notCong hA' => exact ihA _ hA'

mutual
  private theorem red_fundamental (c : L.Constants) {Γ : List Ty}
      (σ : ∀ {W}, Var Γ W → Term L [] W) (hσ : ∀ {W} (x : Var Γ W), Red (σ x))
      {U : Ty} (t : Term L Γ U) (hcl : t.freeIndVars = ∅) :
      Red (t.subst σ) := by
    match t with
    | .bvar x => exact hσ x
    | .fvar α =>
      simp [Term.freeIndVars] at hcl
    | .func f ts =>
      simp only [Term.freeIndVars] at hcl
      refine red_func c f (fun i ↦ (ts i).subst σ) (fun i ↦ ?_)
      refine red_fundamental c σ hσ (ts i) ?_
      rw [Finset.eq_empty_iff_forall_notMem] at hcl ⊢
      intro x hx
      exact hcl x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    | .eps =>
      refine ⟨rfl, Relation.SN.of_normal normal_eps, fun n hn _ ↦ ?_⟩
      rw [← Relation.Normal.reflTransGen_eq normal_eps hn]
      exact .eps
    | .pair s₁ s₂ =>
      simp only [Term.freeIndVars, Finset.union_eq_empty] at hcl
      exact red_pair_of_props (redProps_all c _) (redProps_all c _)
        (red_fundamental c σ hσ s₁ hcl.1) (red_fundamental c σ hσ s₂ hcl.2)
    | .fst s => exact (red_fundamental c σ hσ s hcl).2.1
    | .snd s => exact (red_fundamental c σ hσ s hcl).2.2
    | @Term.lam _ _ V W s =>
      simp only [Term.freeIndVars] at hcl
      have hcl_sub : (s.subst (liftSubst σ)).freeIndVars = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hsub := Term.freeIndVars_subst_subset (liftSubst σ) (S := ∅) (fun y ↦ by
          cases y with
          | vz => simp [liftSubst, Term.freeIndVars]
          | vs z => simpa [liftSubst, Term.weaken] using (hσ z).isClosed.subset) s hx
        rw [hcl, Finset.empty_union] at hsub
        exact Finset.notMem_empty x hsub
      refine red_lam_of_props (redProps_all c V) (redProps_all c W) hcl_sub (fun v hv ↦ ?_)
      have heq : (s.subst (liftSubst σ)).subst0 v =
          s.subst (fun {T} (x : Var (V :: Γ) T) ↦ match x with | .vz => v | .vs y => σ y) := by
        simp only [Term.subst0, Term.subst_subst]
        refine Term.subst_congr (fun x ↦ ?_) s
        cases x with
        | vz => rfl
        | vs y =>
          simp only [liftSubst, Term.weaken, Term.subst_ren]
          exact Term.subst_bvar (σ y)
      rw [heq]
      refine red_fundamental c
        (fun {T} (x : Var (V :: Γ) T) ↦ match x with | .vz => v | .vs y => σ y)
        (fun x ↦ by cases x with | vz => exact hv | vs y => exact hσ y) s hcl
    | .app s₁ s₂ =>
      simp only [Term.freeIndVars, Finset.union_eq_empty] at hcl
      exact (red_fundamental c σ hσ s₁ hcl.1).2 _ (red_fundamental c σ hσ s₂ hcl.2)
    | .ite A u v =>
      simp only [Term.freeIndVars, Finset.union_eq_empty] at hcl
      have hAcl : (A.subst σ).IsClosed := by
        rw [QfProp.IsClosed, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hsub := QfProp.freeIndVars_subst_subset σ (S := ∅)
          (fun y ↦ (hσ y).isClosed.subset) A hx
        rw [hcl.1.1, Finset.empty_union] at hsub
        exact Finset.notMem_empty x hsub
      exact (redProps_all c _).ite hAcl
        (snProp_fundamental c σ hσ A hcl.1.1)
        (red_fundamental c σ hσ u hcl.1.2)
        (red_fundamental c σ hσ v hcl.2)

  private theorem snProp_fundamental (c : L.Constants) {Γ : List Ty}
      (σ : ∀ {W}, Var Γ W → Term L [] W) (hσ : ∀ {W} (x : Var Γ W), Red (σ x))
      (A : QfProp L Γ) (hcl : A.freeIndVars = ∅) :
      SNProp (A.subst σ) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.freeIndVars] at hcl
      refine snProp_rel r (fun i ↦ (ts i).subst σ) (fun i ↦ ?_)
      refine (redProps_all c .iota).sn (red_fundamental c σ hσ (ts i) ?_)
      rw [Finset.eq_empty_iff_forall_notMem] at hcl ⊢
      intro x hx
      exact hcl x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    | .eq u v =>
      simp only [QfProp.freeIndVars, Finset.union_eq_empty] at hcl
      exact snProp_eq ((redProps_all c _).sn (red_fundamental c σ hσ u hcl.1))
        ((redProps_all c _).sn (red_fundamental c σ hσ v hcl.2))
    | .or A B =>
      simp only [QfProp.freeIndVars, Finset.union_eq_empty] at hcl
      exact snProp_or (snProp_fundamental c σ hσ A hcl.1) (snProp_fundamental c σ hσ B hcl.2)
    | .not A => exact snProp_not (snProp_fundamental c σ hσ A hcl)
end

/-! ### Closing Free Individual Variables to Obtain Open Strong Normalization -/

mutual
  private def closeFVars (c : L.Constants) {Γ : List Ty} :
      ∀ {U}, Term L Γ U → Term L Γ U
    | _, .bvar x => .bvar x
    | _, .fvar _ => .const c
    | _, .func f ts => .func f (fun i ↦ closeFVars c (ts i))
    | _, .eps => .eps
    | _, .pair s t => .pair (closeFVars c s) (closeFVars c t)
    | _, .fst s => .fst (closeFVars c s)
    | _, .snd s => .snd (closeFVars c s)
    | _, .lam s => .lam (closeFVars c s)
    | _, .app s t => .app (closeFVars c s) (closeFVars c t)
    | _, .ite A u v => .ite (closeFVarsProp c A) (closeFVars c u) (closeFVars c v)

  private def closeFVarsProp (c : L.Constants) {Γ : List Ty} :
      QfProp L Γ → QfProp L Γ
    | .rel r ts => .rel r (fun i ↦ closeFVars c (ts i))
    | .eq u v => .eq (closeFVars c u) (closeFVars c v)
    | .or A B => .or (closeFVarsProp c A) (closeFVarsProp c B)
    | .not A => .not (closeFVarsProp c A)
end

mutual
  private theorem freeIndVars_closeFVars (c : L.Constants) {Γ : List Ty} {U : Ty}
      (t : Term L Γ U) : (closeFVars c t).freeIndVars = ∅ := by
    match t with
    | .bvar _ => rfl
    | .fvar _ => simp [closeFVars]
    | .func _ ts =>
      simp only [closeFVars, Term.freeIndVars]
      ext x
      simp [fun i ↦ freeIndVars_closeFVars c (ts i)]
    | .eps => rfl
    | .pair s t =>
      simp [closeFVars, Term.freeIndVars, freeIndVars_closeFVars c s, freeIndVars_closeFVars c t]
    | .fst s => simp [closeFVars, Term.freeIndVars, freeIndVars_closeFVars c s]
    | .snd s => simp [closeFVars, Term.freeIndVars, freeIndVars_closeFVars c s]
    | .lam s => simp [closeFVars, Term.freeIndVars, freeIndVars_closeFVars c s]
    | .app s t =>
      simp [closeFVars, Term.freeIndVars, freeIndVars_closeFVars c s, freeIndVars_closeFVars c t]
    | .ite A u v =>
      simp [closeFVars, Term.freeIndVars, freeIndVars_closeFVarsProp c A,
        freeIndVars_closeFVars c u, freeIndVars_closeFVars c v]

  private theorem freeIndVars_closeFVarsProp (c : L.Constants) {Γ : List Ty}
      (A : QfProp L Γ) : (closeFVarsProp c A).freeIndVars = ∅ := by
    match A with
    | .rel _ ts =>
      simp only [closeFVarsProp, QfProp.freeIndVars]
      ext x
      simp [fun i ↦ freeIndVars_closeFVars c (ts i)]
    | .eq u v =>
      simp [closeFVarsProp, QfProp.freeIndVars, freeIndVars_closeFVars c u,
        freeIndVars_closeFVars c v]
    | .or A B =>
      simp [closeFVarsProp, QfProp.freeIndVars, freeIndVars_closeFVarsProp c A,
        freeIndVars_closeFVarsProp c B]
    | .not A => simp [closeFVarsProp, QfProp.freeIndVars, freeIndVars_closeFVarsProp c A]
end

mutual
  private theorem ren_closeFVars (c : L.Constants) {Γ Δ : List Ty}
      (ρ : ∀ {U}, Var Γ U → Var Δ U) {U : Ty} (t : Term L Γ U) :
      (closeFVars c t).ren ρ = closeFVars c (t.ren ρ) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ =>
      simp only [closeFVars, Term.const, Term.ren]
      congr 1; funext i; exact Fin.elim0 i
    | .func f ts =>
      simp only [closeFVars, Term.ren]; congr 1; funext i; exact ren_closeFVars c ρ (ts i)
    | .eps => rfl
    | .pair s t => simp [closeFVars, Term.ren, ren_closeFVars c ρ s, ren_closeFVars c ρ t]
    | .fst s => simp [closeFVars, Term.ren, ren_closeFVars c ρ s]
    | .snd s => simp [closeFVars, Term.ren, ren_closeFVars c ρ s]
    | .lam s => simp [closeFVars, Term.ren, ren_closeFVars c (liftRen ρ) s]
    | .app s t => simp [closeFVars, Term.ren, ren_closeFVars c ρ s, ren_closeFVars c ρ t]
    | .ite A u v =>
      simp [closeFVars, Term.ren, ren_closeFVarsProp c ρ A, ren_closeFVars c ρ u,
        ren_closeFVars c ρ v]

  private theorem ren_closeFVarsProp (c : L.Constants) {Γ Δ : List Ty}
      (ρ : ∀ {U}, Var Γ U → Var Δ U) (A : QfProp L Γ) :
      (closeFVarsProp c A).ren ρ = closeFVarsProp c (A.ren ρ) := by
    match A with
    | .rel r ts =>
      simp only [closeFVarsProp, QfProp.ren]; congr 1; funext i; exact ren_closeFVars c ρ (ts i)
    | .eq u v => simp [closeFVarsProp, QfProp.ren, ren_closeFVars c ρ u, ren_closeFVars c ρ v]
    | .or A B =>
      simp [closeFVarsProp, QfProp.ren, ren_closeFVarsProp c ρ A, ren_closeFVarsProp c ρ B]
    | .not A => simp [closeFVarsProp, QfProp.ren, ren_closeFVarsProp c ρ A]
end

mutual
  private theorem subst_closeFVars (c : L.Constants) {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) {U : Ty} (t : Term L Γ U) :
      (closeFVars c t).subst (fun x ↦ closeFVars c (σ x)) = closeFVars c (t.subst σ) := by
    match t with
    | .bvar _ => rfl
    | .fvar _ =>
      simp only [closeFVars, Term.const, Term.subst]
      congr 1; funext i; exact Fin.elim0 i
    | .func f ts =>
      simp only [closeFVars, Term.subst]; congr 1; funext i; exact subst_closeFVars c σ (ts i)
    | .eps => rfl
    | .pair s t => simp [closeFVars, Term.subst, subst_closeFVars c σ s, subst_closeFVars c σ t]
    | .fst s => simp [closeFVars, Term.subst, subst_closeFVars c σ s]
    | .snd s => simp [closeFVars, Term.subst, subst_closeFVars c σ s]
    | @Term.lam _ _ V _ s =>
      simp only [closeFVars, Term.subst]
      congr 1
      have hlift : ∀ {W} (x : Var (V :: Γ) W),
          liftSubst (fun y ↦ closeFVars c (σ y)) x = closeFVars c (liftSubst σ x) := by
        intro W x
        cases x with
        | vz => rfl
        | vs y => exact ren_closeFVars c (fun z ↦ .vs z) (σ y)
      rw [Term.subst_congr hlift]
      exact subst_closeFVars c (liftSubst σ) s
    | .app s t => simp [closeFVars, Term.subst, subst_closeFVars c σ s, subst_closeFVars c σ t]
    | .ite A u v =>
      simp [closeFVars, Term.subst, subst_closeFVarsProp c σ A, subst_closeFVars c σ u,
        subst_closeFVars c σ v]

  private theorem subst_closeFVarsProp (c : L.Constants) {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) (A : QfProp L Γ) :
      (closeFVarsProp c A).subst (fun x ↦ closeFVars c (σ x)) = closeFVarsProp c (A.subst σ) := by
    match A with
    | .rel r ts =>
      simp only [closeFVarsProp, QfProp.subst]; congr 1; funext i; exact subst_closeFVars c σ (ts i)
    | .eq u v => simp [closeFVarsProp, QfProp.subst, subst_closeFVars c σ u, subst_closeFVars c σ v]
    | .or A B =>
      simp [closeFVarsProp, QfProp.subst, subst_closeFVarsProp c σ A, subst_closeFVarsProp c σ B]
    | .not A => simp [closeFVarsProp, QfProp.subst, subst_closeFVarsProp c σ A]
end

private theorem subst0_closeFVars (c : L.Constants) {Γ : List Ty} {W U : Ty}
    (u : Term L (W :: Γ) U) (v : Term L Γ W) :
    (closeFVars c u).subst0 (closeFVars c v) = closeFVars c (u.subst0 v) := by
  rw [← Term.subst_subst0Env, ← Term.subst_subst0Env, ← subst_closeFVars c (subst0Env v) u]
  refine Term.subst_congr (fun x ↦ ?_) _
  cases x <;> rfl

private theorem comp_update_closeFVars (c : L.Constants) {Γ : List Ty} {n : ℕ}
    (ts : Fin n → Term L Γ .iota) (i : Fin n) (u : Term L Γ .iota) :
    (fun j ↦ closeFVars c (Function.update ts i u j)) =
      Function.update (fun j ↦ closeFVars c (ts j)) i (closeFVars c u) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

mutual
  private theorem step_closeFVars (c : L.Constants) {Γ : List Ty} {U : Ty}
      {s s' : Term L Γ U} (h : Step s s') :
      Step (closeFVars c s) (closeFVars c s') := by
    match h with
    | .beta u v =>
      rw [← subst0_closeFVars c u v]
      exact .beta (closeFVars c u) (closeFVars c v)
    | .fstPair u v => exact .fstPair (closeFVars c u) (closeFVars c v)
    | .sndPair u v => exact .sndPair (closeFVars c u) (closeFVars c v)
    | .appIteR f A u v =>
      exact .appIteR (closeFVars c f) (closeFVarsProp c A) (closeFVars c u) (closeFVars c v)
    | .appIteL A f g u =>
      exact .appIteL (closeFVarsProp c A) (closeFVars c f) (closeFVars c g) (closeFVars c u)
    | .fstIte A u v => exact .fstIte (closeFVarsProp c A) (closeFVars c u) (closeFVars c v)
    | .sndIte A u v => exact .sndIte (closeFVarsProp c A) (closeFVars c u) (closeFVars c v)
    | .funcIte f ts i A u v hi =>
      simp only [closeFVars, comp_update_closeFVars c]
      exact .funcIte f (fun j ↦ closeFVars c (ts j)) i (closeFVarsProp c A)
        (closeFVars c u) (closeFVars c v) (by simp [hi, closeFVars])
    | .funcArg f ts i harg =>
      simp only [closeFVars, comp_update_closeFVars c]
      exact .funcArg f (fun j ↦ closeFVars c (ts j)) i (step_closeFVars c harg)
    | .pairL v h => exact .pairL (closeFVars c v) (step_closeFVars c h)
    | .pairR u h => exact .pairR (closeFVars c u) (step_closeFVars c h)
    | .fstCong h => exact .fstCong (step_closeFVars c h)
    | .sndCong h => exact .sndCong (step_closeFVars c h)
    | .lamCong h => exact .lamCong (step_closeFVars c h)
    | .appL u h => exact .appL (closeFVars c u) (step_closeFVars c h)
    | .appR f h => exact .appR (closeFVars c f) (step_closeFVars c h)
    | .iteCond u v h =>
      exact .iteCond (closeFVars c u) (closeFVars c v) (propStep_closeFVars c h)
    | .iteThen A v h => exact .iteThen (closeFVarsProp c A) (closeFVars c v) (step_closeFVars c h)
    | .iteElse A u h => exact .iteElse (closeFVarsProp c A) (closeFVars c u) (step_closeFVars c h)

  private theorem propStep_closeFVars (c : L.Constants) {Γ : List Ty}
      {A A' : QfProp L Γ} (h : PropStep A A') :
      PropStep (closeFVarsProp c A) (closeFVarsProp c A') := by
    match h with
    | .relArg r ts i harg =>
      simp only [closeFVarsProp, comp_update_closeFVars c]
      exact .relArg r (fun j ↦ closeFVars c (ts j)) i (step_closeFVars c harg)
    | .eqL v h => exact .eqL (closeFVars c v) (step_closeFVars c h)
    | .eqR u h => exact .eqR (closeFVars c u) (step_closeFVars c h)
    | .orL B h => exact .orL (closeFVarsProp c B) (propStep_closeFVars c h)
    | .orR A h => exact .orR (closeFVarsProp c A) (propStep_closeFVars c h)
    | .notCong h => exact .notCong (propStep_closeFVars c h)
end

/-! ### Proposition 2: Strong Normalization and Shape of Closed Normal Forms -/

/-- **Proposition 2 (Part 1, strong normalization on terms)** (`p:strong-normalization`,
`main.tex:467-494`): the repaired reduction relation `Step` is strongly normalizing
(`Relation.Terminating`) on all well-typed `L⁺`-terms (open or closed). -/
theorem step_terminating (hL : Nonempty L.Constants) {Γ : List Ty} {U : Ty} :
    Relation.Terminating (Step (L := L) (Γ := Γ) (U := U)) := by
  obtain ⟨c⟩ := hL
  rw [Relation.Terminating.iff_forall_sn]
  intro t
  let σ : ∀ {W}, Var Γ W → Term L [] W := fun {W} _ ↦ Term.inhabitant c W
  have hred : Red ((closeFVars c t).subst σ) :=
    red_fundamental c σ (fun _ ↦ (redProps_all c _).inhab) (closeFVars c t)
      (freeIndVars_closeFVars c t)
  have hsn : SNTerm ((closeFVars c t).subst σ) := (redProps_all c U).sn hred
  exact sn_of_map (fun s ↦ (closeFVars c s).subst σ)
    (fun hs ↦ Step.subst σ (step_closeFVars c hs)) hsn

/-- **Proposition 2 (strong normalization on propositions)**: the repaired proposition reduction
relation `PropStep` is strongly normalizing on all `QfProp L Γ`. -/
theorem propStep_terminating (hL : Nonempty L.Constants) {Γ : List Ty} :
    Relation.Terminating (PropStep (L := L) (Γ := Γ)) := by
  obtain ⟨c⟩ := hL
  rw [Relation.Terminating.iff_forall_sn]
  intro A
  let σ : ∀ {W}, Var Γ W → Term L [] W := fun {W} _ ↦ Term.inhabitant c W
  have hsn : SNProp ((closeFVarsProp c A).subst σ) :=
    snProp_fundamental c σ (fun _ ↦ (redProps_all c _).inhab) (closeFVarsProp c A)
      (freeIndVars_closeFVarsProp c A)
  exact sn_of_map (fun B ↦ (closeFVarsProp c B).subst σ)
    (fun hB ↦ PropStep.subst σ (propStep_closeFVars c hB)) hsn

private theorem red_normal_not_neutral (c : L.Constants) :
    ∀ {U : Ty} {t : Term L [] U}, Red t → Relation.Normal (Step (L := L)) t → ¬ Neutral t := by
  intro U
  induction U with
  | iota =>
    intro t ht hn hneu
    have hsh := ht.2.2 t .refl hn
    cases hsh with
    | fo s => cases s with | var e => exact Empty.elim e | func _ _ => cases hneu
    | ite _ _ => cases hneu
  | box =>
    intro t ht hn hneu
    have hsh := ht.2.2 t .refl hn
    cases hsh <;> cases hneu
  | prod V W ihV _ =>
    intro t ht hn hneu
    refine ihV ht.2.1 ?_ trivial
    rintro ⟨w, hw⟩
    cases hw with
    | fstPair => cases hneu
    | fstIte => cases hneu
    | fstCong ht' => exact hn ⟨_, ht'⟩
  | arrow V W _ ihW =>
    intro t ht hn hneu
    refine ihW (ht.2 (Term.inhabitant c V) (redProps_all c V).inhab) ?_ trivial
    rintro ⟨w, hw⟩
    generalize harg : Term.inhabitant c V = a at hw
    cases hw with
    | beta => cases hneu
    | appIteL => cases hneu
    | appIteR _ A u v => exact inhabitant_not_ite c V A u v harg
    | appL _ ht' => exact hn ⟨_, ht'⟩
    | appR _ hu' => rw [← harg] at hu'; exact normal_inhabitant c V ⟨_, hu'⟩

/-- Canonical introduction-or-case shape of a closed normal form term of type `U`
(`main.tex:469-477`). -/
@[expose]
def ClosedNFShape : ∀ {U : Ty}, Term L [] U → Prop
  | .box, t => t = .eps ∨ ∃ A u v, t = .ite A u v
  | .iota, t => t.IsClosedFOTerm ∨ ∃ A u v, t = .ite A u v
  | .prod _ _, t => (∃ v w, t = .pair v w) ∨ (∃ A u v, t = .ite A u v)
  | .arrow _ _, t => (∃ w, t = .lam w) ∨ (∃ A u v, t = .ite A u v)

/-- **Proposition 2 (Part 2, closed normal-form shape)** (`p:strong-normalization`,
`main.tex:469-478`): every closed normal form term of type `U` is either a case distinction
`[u if A else v]` or has the canonical introduction form for `U`. -/
theorem closed_normal_form_shape (hL : Nonempty L.Constants) {U : Ty} (t : Term L [] U)
    (hcl : t.IsClosed) (hn : Relation.Normal (Step (L := L)) t) :
    ClosedNFShape t := by
  obtain ⟨c⟩ := hL
  have hred : Red t := by
    have h := red_fundamental c (Γ := []) (fun x ↦ x.elim0) (fun x ↦ x.elim0) t hcl
    have heq : t.subst (fun x ↦ x.elim0) = t := by
      conv_rhs => rw [← Term.subst_bvar t]
      exact Term.subst_congr (fun x ↦ x.elim0) t
    rwa [heq] at h
  have hnotneu : ¬ Neutral t := red_normal_not_neutral c hred hn
  cases U with
  | box =>
    have hsh := hred.2.2 t .refl hn
    cases hsh with
    | eps => exact Or.inl rfl
    | ite _ _ => exact Or.inr ⟨_, _, _, rfl⟩
  | iota =>
    have hsh := hred.2.2 t .refl hn
    cases hsh with
    | fo s => exact Or.inl ⟨s, rfl⟩
    | ite _ _ => exact Or.inr ⟨_, _, _, rfl⟩
  | prod V W =>
    cases t with
    | bvar x => exact x.elim0
    | pair v w => exact Or.inl ⟨v, w, rfl⟩
    | fst _ => exact False.elim (hnotneu trivial)
    | snd _ => exact False.elim (hnotneu trivial)
    | app _ _ => exact False.elim (hnotneu trivial)
    | ite A u v => exact Or.inr ⟨A, u, v, rfl⟩
  | arrow V W =>
    cases t with
    | bvar x => exact x.elim0
    | fst _ => exact False.elim (hnotneu trivial)
    | snd _ => exact False.elim (hnotneu trivial)
    | lam w => exact Or.inl ⟨w, rfl⟩
    | app _ _ => exact False.elim (hnotneu trivial)
    | ite A u v => exact Or.inr ⟨A, u, v, rfl⟩

/-- Every closed term reduces in finitely many steps to a closed normal form. -/
theorem exists_closed_normal_form (hL : Nonempty L.Constants) {U : Ty} (t : Term L [] U)
    (hcl : t.IsClosed) :
    ∃ n : Term L [] U, Steps t n ∧ Relation.Normal (Step (L := L)) n ∧ n.IsClosed := by
  have hsn : SNTerm t := (Relation.Terminating.apply (step_terminating (L := L) hL)) t
  obtain ⟨n, hsteps, hn⟩ := hsn.normalizable
  exact ⟨n, hsteps, hn, Steps.isClosed hcl hsteps⟩

end Papers.arxiv_2603_14933
