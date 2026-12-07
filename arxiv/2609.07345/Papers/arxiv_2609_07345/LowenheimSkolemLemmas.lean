module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmueller, Daniel Kirchner,
   "Monadic Second-Order Logic in HOL: Deep and Shallow with Automated Faithfulness (Extended
   Preprint)", arXiv:2609.07345 (v3), https://arxiv.org/abs/2609.07345. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Set.Countable
public import Papers.arxiv_2609_07345.Faithfulness

/-!
# Supporting Lemmas for the Two-Sorted Downward Löwenheim–Skolem Theorem

This module formalizes the supporting machinery of `MSOinHOL_lowenheim_skolem_lemmas.thy`
(Appendix A and Figures `fig:MSOinHOL_lowenheim_skolem_lemmas.thy.1`--`4` of
`arXiv:2609.07345v3`):
1. Countability of the deep MSO syntax `Formula` (`instCountableFormula`).
2. List-based assignment padding (`padA`, `padB`) and first- and second-order Skolem witness
   selectors (`wF`, `wS`) with witness realization (`wF_realizes`, `wS_realizes`) and padding-truth
   equivalences (`pad_truth_eq_FO`, `pad_truth_eq_SO`).
3. The iterative $\omega$-stage countable Skolem hull (`stage`, `omegaFoDom`, `omegaSoDom`),
   monotonicity (`fst_stage_mono`, `snd_stage_mono`), common-stage lifting (`common_stage_lifted`),
   two-sorted Tarski–Vaught closure (`stage_TV_FO`, `stage_TV_SO`), sub-domain preservation
   (`fst_stage_subD`, `snd_stage_subE`), and countability (`cntDE_step`, `stage_countable`,
   `stage_omega_countable`).
4. Surjective reindexing (`reindex_one`, `reindex`, `reindex_coincide`) preserving assignments on
   finitely bounded free-variable predicates.

## Main declarations

- `Papers.arxiv_2609_07345.instCountableFormula`: countability of `Formula`.
- `Papers.arxiv_2609_07345.padA`, `Papers.arxiv_2609_07345.padB`,
  `Papers.arxiv_2609_07345.pad_truth_eq_FO`, `Papers.arxiv_2609_07345.pad_truth_eq_SO`:
  index-prefix assignment padding and truth equivalence.
- `Papers.arxiv_2609_07345.wF`, `Papers.arxiv_2609_07345.wS`,
  `Papers.arxiv_2609_07345.wF_realizes`, `Papers.arxiv_2609_07345.wS_realizes`:
  two-sorted Skolem witness selectors.
- `Papers.arxiv_2609_07345.stage`, `Papers.arxiv_2609_07345.omegaFoDom`,
  `Papers.arxiv_2609_07345.omegaSoDom`, `Papers.arxiv_2609_07345.common_stage_lifted`,
  `Papers.arxiv_2609_07345.stage_TV_FO`, `Papers.arxiv_2609_07345.stage_TV_SO`,
  `Papers.arxiv_2609_07345.stage_omega_countable`: iterative $\omega$-stage Skolem hull.
- `Papers.arxiv_2609_07345.reindex_one`, `Papers.arxiv_2609_07345.reindex`,
  `Papers.arxiv_2609_07345.reindex_coincide`: surjective reindexing preserving free variables.

## Source correspondence

- `app:proof` (`MSOinHOL_paper.tex:921-1015`): Skolem-hull and reindexing proof ingredients.
- `fig:MSOinHOL_lowenheim_skolem_lemmas.thy.1`--`4` (`MSOinHOL_paper.tex:1087-1120`):
  `padA`, `padB`, `wF`, `wS`, `stage`, `pad_truth_eq_FO`, `pad_truth_eq_SO`, `wF_realizes`,
  `wS_realizes`, `skolem_step_FO`, `skolem_step_SO`, `fst_stage_mono`, `snd_stage_mono`,
  `common_stage_lifted`, `stage_TV_FO`, `stage_TV_SO`, `cntDE_step`, `fst_stage_subD`,
  `snd_stage_subE`, `stage_countable`, `stage_omega_countable`, `reindex_one`, `reindex`,
  `reindex_coincide`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u

variable {D : Type u}

/-! ## 1. Countability of deep MSO syntax -/

/-- Injective prefix-free encoding of deep MSO formulas into `List ℕ`. -/
def Formula.toList : Formula → List ℕ
  | .atmD r x y => [0, r, x, y]
  | .prdD X x => [1, X, x]
  | .negD φ => 2 :: φ.toList
  | .andD φ ψ => 3 :: φ.toList.length :: (φ.toList ++ ψ.toList)
  | .exD x φ => 4 :: x :: φ.toList
  | .exD2 X φ => 5 :: X :: φ.toList

theorem Formula.toList_injective : Function.Injective Formula.toList := by
  intro φ
  induction φ with
  | atmD r x y =>
    intro ψ h
    cases ψ with
    | atmD r' x' y' =>
      simp only [Formula.toList, List.cons.injEq, true_and, and_true] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | _ => simp [Formula.toList] at h
  | prdD X x =>
    intro ψ h
    cases ψ with
    | prdD X' x' =>
      simp only [Formula.toList, List.cons.injEq, true_and, and_true] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | _ => simp [Formula.toList] at h
  | negD φ ih =>
    intro ψ h
    cases ψ with
    | negD ψ =>
      simp only [Formula.toList, List.cons.injEq, true_and] at h
      exact congrArg Formula.negD (ih h)
    | _ => simp [Formula.toList] at h
  | andD φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | andD ψ₁ ψ₂ =>
      simp only [Formula.toList, List.cons.injEq] at h
      rcases h with ⟨_, hlen, happ⟩
      have ⟨h₁, h₂⟩ := List.append_inj happ hlen
      exact congrArg₂ Formula.andD (ih₁ h₁) (ih₂ h₂)
    | _ => simp [Formula.toList] at h
  | exD x φ ih =>
    intro ψ h
    cases ψ with
    | exD x' ψ =>
      simp only [Formula.toList, List.cons.injEq, true_and] at h
      rcases h with ⟨rfl, hφ⟩
      exact congrArg (Formula.exD x) (ih hφ)
    | _ => simp [Formula.toList] at h
  | exD2 X φ ih =>
    intro ψ h
    cases ψ with
    | exD2 X' ψ =>
      simp only [Formula.toList, List.cons.injEq, true_and] at h
      rcases h with ⟨rfl, hφ⟩
      exact congrArg (Formula.exD2 X) (ih hφ)
    | _ => simp [Formula.toList] at h

/-- The inductive datatype `Formula` of deep MSO formulas is countable. -/
instance instCountableFormula : Countable Formula :=
  Formula.toList_injective.countable

/-! ## 2. Prefix padding and two-sorted Skolem witness selectors (`padA`, `padB`, `wF`, `wS`) -/

/-- First-order prefix padding map `padA` (`MSOinHOL_lowenheim_skolem_lemmas.thy`), extending a
finite list of values for variables $0, \dots, |xs| - 1$ to a total assignment with default
value $d_0$. -/
def padA (d₀ : D) (xs : List D) : FoAssign D :=
  fun i ↦ if h : i < xs.length then xs[i] else d₀

/-- Second-order prefix padding map `padB` (`MSOinHOL_lowenheim_skolem_lemmas.thy`), extending a
finite list of predicates for variables $0, \dots, |Xs| - 1$ to a total assignment with default
predicate $S_0$. -/
def padB (S₀ : D → Prop) (Xs : List (D → Prop)) : SoAssign D :=
  fun i ↦ if h : i < Xs.length then Xs[i] else S₀

theorem padA_map_range (d₀ : D) (a : FoAssign D) {n i : ℕ} (hi : i < n) :
    padA d₀ ((List.range n).map a) i = a i := by
  simp [padA, hi]

theorem padB_map_range (S₀ : D → Prop) (b : SoAssign D) {n i : ℕ} (hi : i < n) :
    padB S₀ ((List.range n).map b) i = b i := by
  simp [padB, hi]

/-- First-order padding-truth equivalence `pad_truth_eq_FO`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`): replacing assignments $(a, b)$ by their padded prefixes
of lengths `fresh ψ` and `fresh2 ψ` preserves truth of $\psi$ under $a[x \leftarrow d]$. -/
theorem pad_truth_eq_FO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (d₀ : D) (S₀ : D → Prop) (a : FoAssign D) (b : SoAssign D)
    (x : FoVar) (ψ : Formula) (d : D) :
    RelativeTruthD I domD domE
      (foUpdate (padA d₀ ((List.range (fresh ψ)).map a)) x d)
      (padB S₀ ((List.range (fresh2 ψ)).map b)) ψ ↔
    RelativeTruthD I domD domE (foUpdate a x d) b ψ := by
  refine coincidence I domD domE (fun y hy ↦ ?_) (fun Y hY ↦ ?_)
  · by_cases hyx : y = x
    · subst hyx; simp
    · rw [foUpdate_of_ne _ _ hyx, foUpdate_of_ne _ _ hyx]
      exact padA_map_range d₀ a (lt_fresh_of_isFree hy)
  · exact padB_map_range S₀ b (lt_fresh2_of_isFree2 hY)

/-- Second-order padding-truth equivalence `pad_truth_eq_SO`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`): replacing assignments $(a, b)$ by their padded prefixes
of lengths `fresh ψ` and `fresh2 ψ` preserves truth of $\psi$ under $b\langle X \leftarrow S
\rangle$. -/
theorem pad_truth_eq_SO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (d₀ : D) (S₀ : D → Prop) (a : FoAssign D) (b : SoAssign D)
    (X : SoVar) (ψ : Formula) (S : D → Prop) :
    RelativeTruthD I domD domE
      (padA d₀ ((List.range (fresh ψ)).map a))
      (soUpdate (padB S₀ ((List.range (fresh2 ψ)).map b)) X S) ψ ↔
    RelativeTruthD I domD domE a (soUpdate b X S) ψ := by
  refine coincidence I domD domE (fun y hy ↦ ?_) (fun Y hY ↦ ?_)
  · exact padA_map_range d₀ a (lt_fresh_of_isFree hy)
  · by_cases hYX : Y = X
    · subst hYX; simp
    · rw [soUpdate_of_ne _ _ hYX, soUpdate_of_ne _ _ hYX]
      exact padB_map_range S₀ b (lt_fresh2_of_isFree2 hY)

/-- First-order Skolem witness selector `wF` (`MSOinHOL_lowenheim_skolem_lemmas.thy`), using
default value `g 0` and default predicate `G 0`. -/
noncomputable def wF (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (x : FoVar) (ψ : Formula)
    (xs : List D) (Xs : List (D → Prop)) : D := by
  classical
  exact
    if h : ∃ d, domD d ∧
        RelativeTruthD I domD domE (foUpdate (padA (g 0) xs) x d) (padB (G 0) Xs) ψ then
      Classical.choose h
    else
      g 0

/-- Membership lemma `wF_mem`: whenever `g` maps into `domD`, `wF` returns an element of `domD`. -/
theorem wF_mem (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    {g : FoAssign D} (hg : IntoPred g domD) (G : SoAssign D)
    (x : FoVar) (ψ : Formula) (xs : List D) (Xs : List (D → Prop)) :
    domD (wF I domD domE g G x ψ xs Xs) := by
  dsimp [wF]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact hg 0

/-- First-order witness realization lemma `wF_realizes`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`): whenever a first-order witness exists in `domD`, `wF`
belongs to `domD` and realizes the formula. -/
theorem wF_realizes (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (x : FoVar) (ψ : Formula)
    (xs : List D) (Xs : List (D → Prop))
    (h : ∃ d, domD d ∧
      RelativeTruthD I domD domE (foUpdate (padA (g 0) xs) x d) (padB (G 0) Xs) ψ) :
    domD (wF I domD domE g G x ψ xs Xs) ∧
      RelativeTruthD I domD domE
        (foUpdate (padA (g 0) xs) x (wF I domD domE g G x ψ xs Xs)) (padB (G 0) Xs) ψ := by
  have hwF : wF I domD domE g G x ψ xs Xs = Classical.choose h := by simp [wF, h]
  rw [hwF]
  exact Classical.choose_spec h

/-- Second-order Skolem witness selector `wS` (`MSOinHOL_lowenheim_skolem_lemmas.thy`), using
default value `g 0` and default predicate `G 0`. -/
noncomputable def wS (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (X : SoVar) (ψ : Formula)
    (xs : List D) (Xs : List (D → Prop)) : D → Prop := by
  classical
  exact
    if h : ∃ S, domE S ∧
        RelativeTruthD I domD domE (padA (g 0) xs) (soUpdate (padB (G 0) Xs) X S) ψ then
      Classical.choose h
    else
      G 0

/-- Membership lemma `wS_mem`: whenever `G` maps into `domE`, `wS` returns a predicate in `domE`.
-/
theorem wS_mem (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) {G : SoAssign D} (hG : IntoPred G domE)
    (X : SoVar) (ψ : Formula) (xs : List D) (Xs : List (D → Prop)) :
    domE (wS I domD domE g G X ψ xs Xs) := by
  dsimp [wS]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact hG 0

/-- Second-order witness realization lemma `wS_realizes`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`): whenever a second-order witness exists in `domE`, `wS`
belongs to `domE` and realizes the formula. -/
theorem wS_realizes (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (X : SoVar) (ψ : Formula)
    (xs : List D) (Xs : List (D → Prop))
    (h : ∃ S, domE S ∧
      RelativeTruthD I domD domE (padA (g 0) xs) (soUpdate (padB (G 0) Xs) X S) ψ) :
    domE (wS I domD domE g G X ψ xs Xs) ∧
      RelativeTruthD I domD domE
        (padA (g 0) xs) (soUpdate (padB (G 0) Xs) X (wS I domD domE g G X ψ xs Xs)) ψ := by
  have hwS : wS I domD domE g G X ψ xs Xs = Classical.choose h := by simp [wS, h]
  rw [hwS]
  exact Classical.choose_spec h

/-! ## 3. Iterative $\omega$-stage countable Skolem hull (`stage`, `stage_TV_FO`, `stage_TV_SO`) -/

/-- Per-step first-order Skolem closure operator. -/
def skolemStepFO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (curD : FoDom D) (curE : SoDom D) : FoDom D :=
  fun d ↦ curD d ∨
    ∃ (x : FoVar) (ψ : Formula) (xs : List D) (Xs : List (D → Prop)),
      (∀ a ∈ xs, curD a) ∧ (∀ A ∈ Xs, curE A) ∧ wF I domD domE g G x ψ xs Xs = d

/-- Per-step second-order Skolem closure operator. -/
def skolemStepSO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (curD : FoDom D) (curE : SoDom D) : SoDom D :=
  fun S ↦ curE S ∨
    ∃ (X : SoVar) (ψ : Formula) (xs : List D) (Xs : List (D → Prop)),
      (∀ a ∈ xs, curD a) ∧ (∀ A ∈ Xs, curE A) ∧ wS I domD domE g G X ψ xs Xs = S

/-- The $\omega$-stage iterative Skolem closure operator `stage`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`), seeded at stage $0$ by $(\mathrm{Range}\,g,
\mathrm{Range}\,G)$. -/
def stage (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) : ℕ → FoDom D × SoDom D
  | 0 => (RangePred g, RangePred G)
  | n + 1 =>
    let prev := stage I domD domE g G n
    (skolemStepFO I domD domE g G prev.1 prev.2,
     skolemStepSO I domD domE g G prev.1 prev.2)

theorem fst_stage_Suc_intro (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (n : ℕ) (x : FoVar) (ψ : Formula)
    (xs : List D) (Xs : List (D → Prop))
    (hxs : ∀ a ∈ xs, (stage I domD domE g G n).1 a)
    (hXs : ∀ A ∈ Xs, (stage I domD domE g G n).2 A) :
    (stage I domD domE g G (n + 1)).1 (wF I domD domE g G x ψ xs Xs) :=
  Or.inr ⟨x, ψ, xs, Xs, hxs, hXs, rfl⟩

theorem snd_stage_Suc_intro (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (n : ℕ) (X : SoVar) (ψ : Formula)
    (xs : List D) (Xs : List (D → Prop))
    (hxs : ∀ a ∈ xs, (stage I domD domE g G n).1 a)
    (hXs : ∀ A ∈ Xs, (stage I domD domE g G n).2 A) :
    (stage I domD domE g G (n + 1)).2 (wS I domD domE g G X ψ xs Xs) :=
  Or.inr ⟨X, ψ, xs, Xs, hxs, hXs, rfl⟩

theorem fst_stage_Suc_subset (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (n : ℕ) :
    Subpred (stage I domD domE g G n).1 (stage I domD domE g G (n + 1)).1 :=
  fun _ hd ↦ Or.inl hd

theorem snd_stage_Suc_subset (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (n : ℕ) :
    Subpred (stage I domD domE g G n).2 (stage I domD domE g G (n + 1)).2 :=
  fun _ hS ↦ Or.inl hS

theorem fst_stage_mono (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {m n : ℕ} (h : m ≤ n) :
    Subpred (stage I domD domE g G m).1 (stage I domD domE g G n).1 := by
  induction h with
  | refl => exact subpred_refl _
  | @step k _ ih => exact subpred_trans ih (fst_stage_Suc_subset I domD domE g G k)

theorem snd_stage_mono (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {m n : ℕ} (h : m ≤ n) :
    Subpred (stage I domD domE g G m).2 (stage I domD domE g G n).2 := by
  induction h with
  | refl => exact subpred_refl _
  | @step k _ ih => exact subpred_trans ih (snd_stage_Suc_subset I domD domE g G k)

theorem fst_stage_subD (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    {g : FoAssign D} (hg : IntoPred g domD) (G : SoAssign D) (n : ℕ) :
    Subpred (stage I domD domE g G n).1 domD := by
  induction n with
  | zero => exact intoPred_iff_subpred_rangePred.mp hg
  | succ n ih =>
    rintro d (hd | ⟨x, ψ, xs, Xs, _, _, rfl⟩)
    · exact ih d hd
    · exact wF_mem I domD domE hg G x ψ xs Xs

theorem snd_stage_subE (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) {G : SoAssign D} (hG : IntoPred G domE) (n : ℕ) :
    Subpred (stage I domD domE g G n).2 domE := by
  induction n with
  | zero => exact intoPred_iff_subpred_rangePred.mp hG
  | succ n ih =>
    rintro S (hS | ⟨X, ψ, xs, Xs, _, _, rfl⟩)
    · exact ih S hS
    · exact wS_mem I domD domE g hG X ψ xs Xs

/-- Helper lifting a list whose entries satisfy $P$ to a list over `Subtype P`. -/
private theorem lift_list {α : Type*} {P : α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, P a) → ∃ l' : List (Subtype P), l'.map Subtype.val = l
  | [], _ => ⟨[], rfl⟩
  | a :: rest, h => by
    have ha : P a := h a List.mem_cons_self
    obtain ⟨rest', hrest'⟩ := lift_list (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    exact ⟨⟨a, ha⟩ :: rest', by simp [hrest']⟩

/-- Inductive countability step `cntDE_step` (`MSOinHOL_lowenheim_skolem_lemmas.thy`): if the
current stage domains `curD` and `curE` are countable, then `skolemStepFO` and `skolemStepSO`
are countable. -/
theorem cntDE_step (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {curD : FoDom D} {curE : SoDom D}
    (hcntD : (Set.ofPred curD).Countable) (hcntE : (Set.ofPred curE).Countable) :
    (Set.ofPred (skolemStepFO I domD domE g G curD curE)).Countable ∧
      (Set.ofPred (skolemStepSO I domD domE g G curD curE)).Countable := by
  have : Countable (Subtype curD) := hcntD.to_subtype
  have : Countable (Subtype curE) := hcntE.to_subtype
  let Param := FoVar × Formula × List (Subtype curD) × List (Subtype curE)
  let fFO : Param → D := fun ⟨x, ψ, xs, Xs⟩ ↦
    wF I domD domE g G x ψ (xs.map Subtype.val) (Xs.map Subtype.val)
  let fSO : Param → (D → Prop) := fun ⟨X, ψ, xs, Xs⟩ ↦
    wS I domD domE g G X ψ (xs.map Subtype.val) (Xs.map Subtype.val)
  constructor
  · refine (hcntD.union (Set.countable_range fFO)).mono ?_
    rintro d (hd | ⟨x, ψ, xs, Xs, hxs, hXs, rfl⟩)
    · exact Or.inl hd
    · obtain ⟨xs', rfl⟩ := lift_list hxs
      obtain ⟨Xs', rfl⟩ := lift_list hXs
      exact Or.inr ⟨⟨x, ψ, xs', Xs'⟩, rfl⟩
  · refine (hcntE.union (Set.countable_range fSO)).mono ?_
    rintro S (hS | ⟨X, ψ, xs, Xs, hxs, hXs, rfl⟩)
    · exact Or.inl hS
    · obtain ⟨xs', rfl⟩ := lift_list hxs
      obtain ⟨Xs', rfl⟩ := lift_list hXs
      exact Or.inr ⟨⟨X, ψ, xs', Xs'⟩, rfl⟩

/-- Stage-wise countability `stage_countable` (`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem stage_countable (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (n : ℕ) :
    (Set.ofPred (stage I domD domE g G n).1).Countable ∧
      (Set.ofPred (stage I domD domE g G n).2).Countable := by
  induction n with
  | zero => exact ⟨Set.countable_range g, Set.countable_range G⟩
  | succ n ih => exact cntDE_step I domD domE g G ih.1 ih.2

/-- The $\omega$-union first-order domain predicate of the iterative Skolem hull. -/
def omegaFoDom (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) : FoDom D :=
  fun d ↦ ∃ n, (stage I domD domE g G n).1 d

/-- The $\omega$-union second-order domain predicate of the iterative Skolem hull. -/
def omegaSoDom (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) : SoDom D :=
  fun S ↦ ∃ n, (stage I domD domE g G n).2 S

/-- Countability of the $\omega$-union `stage_omega_countable`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem stage_omega_countable (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) :
    (Set.ofPred (omegaFoDom I domD domE g G)).Countable ∧
      (Set.ofPred (omegaSoDom I domD domE g G)).Countable := by
  constructor
  · refine (Set.countable_iUnion (fun n ↦ (stage_countable I domD domE g G n).1)).mono ?_
    intro d hd
    exact Set.mem_iUnion.mpr hd
  · refine (Set.countable_iUnion (fun n ↦ (stage_countable I domD domE g G n).2)).mono ?_
    intro S hS
    exact Set.mem_iUnion.mpr hS

/-- Common finite stage lemma `common_stage_lifted` (`MSOinHOL_lowenheim_skolem_lemmas.thy`):
any finite prefixes of assignments landing in `omegaFoDom` and `omegaSoDom` appear together at
some finite stage $N$. -/
theorem common_stage_lifted (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {a : FoAssign D} {b : SoAssign D}
    (ha : IntoPred a (omegaFoDom I domD domE g G))
    (hb : IntoPred b (omegaSoDom I domD domE g G)) (m₁ m₂ : ℕ) :
    ∃ N : ℕ,
      (∀ i < m₁, (stage I domD domE g G N).1 (a i)) ∧
        (∀ j < m₂, (stage I domD domE g G N).2 (b j)) := by
  have hm₁ : ∃ N₁ : ℕ, ∀ i < m₁, (stage I domD domE g G N₁).1 (a i) := by
    induction m₁ with
    | zero => exact ⟨0, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ k ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨N₂, hN₂⟩ := ha k
      refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact fst_stage_mono I domD domE g G (le_max_left N₁ N₂) _ (hN₁ i hlt)
      · exact fst_stage_mono I domD domE g G (le_max_right N₁ N₂) _ hN₂
  have hm₂ : ∃ N₂ : ℕ, ∀ j < m₂, (stage I domD domE g G N₂).2 (b j) := by
    induction m₂ with
    | zero => exact ⟨0, fun _ hj ↦ False.elim (Nat.not_lt_zero _ hj)⟩
    | succ k ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨N₂, hN₂⟩ := hb k
      refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact snd_stage_mono I domD domE g G (le_max_left N₁ N₂) _ (hN₁ j hlt)
      · exact snd_stage_mono I domD domE g G (le_max_right N₁ N₂) _ hN₂
  obtain ⟨N₁, hN₁⟩ := hm₁
  obtain ⟨N₂, hN₂⟩ := hm₂
  refine ⟨max N₁ N₂, ?_, ?_⟩
  · intro i hi
    exact fst_stage_mono I domD domE g G (le_max_left N₁ N₂) _ (hN₁ i hi)
  · intro j hj
    exact snd_stage_mono I domD domE g G (le_max_right N₁ N₂) _ (hN₂ j hj)

/-- Lemma `wF_in_omega_union` (`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem wF_in_omega_union (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {a : FoAssign D} {b : SoAssign D}
    (ha : IntoPred a (omegaFoDom I domD domE g G))
    (hb : IntoPred b (omegaSoDom I domD domE g G)) (x : FoVar) (ψ : Formula) :
    omegaFoDom I domD domE g G
      (wF I domD domE g G x ψ
        ((List.range (fresh ψ)).map a) ((List.range (fresh2 ψ)).map b)) := by
  obtain ⟨N, hN₁, hN₂⟩ := common_stage_lifted I domD domE g G ha hb (fresh ψ) (fresh2 ψ)
  refine ⟨N + 1, fst_stage_Suc_intro I domD domE g G N x ψ _ _ ?_ ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact hN₁ i (List.mem_range.mp hi)
  · intro S hS
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hS
    exact hN₂ j (List.mem_range.mp hj)

/-- Lemma `wS_in_omega_union` (`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem wS_in_omega_union (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {a : FoAssign D} {b : SoAssign D}
    (ha : IntoPred a (omegaFoDom I domD domE g G))
    (hb : IntoPred b (omegaSoDom I domD domE g G)) (X : SoVar) (ψ : Formula) :
    omegaSoDom I domD domE g G
      (wS I domD domE g G X ψ
        ((List.range (fresh ψ)).map a) ((List.range (fresh2 ψ)).map b)) := by
  obtain ⟨N, hN₁, hN₂⟩ := common_stage_lifted I domD domE g G ha hb (fresh ψ) (fresh2 ψ)
  refine ⟨N + 1, snd_stage_Suc_intro I domD domE g G N X ψ _ _ ?_ ?_⟩
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    exact hN₁ i (List.mem_range.mp hi)
  · intro S hS
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hS
    exact hN₂ j (List.mem_range.mp hj)

/-- Single-step first-order witness lemma `skolem_step_FO`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem skolem_step_FO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (a : FoAssign D) (b : SoAssign D)
    (n : ℕ) (x : FoVar) (ψ : Formula)
    (ha : ∀ i < fresh ψ, (stage I domD domE g G n).1 (a i))
    (hb : ∀ j < fresh2 ψ, (stage I domD domE g G n).2 (b j))
    (hex : ∃ d, domD d ∧ RelativeTruthD I domD domE (foUpdate a x d) b ψ) :
    ∃ d₀, (stage I domD domE g G (n + 1)).1 d₀ ∧
      RelativeTruthD I domD domE (foUpdate a x d₀) b ψ := by
  let xs := (List.range (fresh ψ)).map a
  let Xs := (List.range (fresh2 ψ)).map b
  obtain ⟨d, hd, hψ⟩ := hex
  have hex_pad : ∃ d, domD d ∧
      RelativeTruthD I domD domE (foUpdate (padA (g 0) xs) x d) (padB (G 0) Xs) ψ :=
    ⟨d, hd, (pad_truth_eq_FO I domD domE (g 0) (G 0) a b x ψ d).mpr hψ⟩
  refine ⟨wF I domD domE g G x ψ xs Xs, fst_stage_Suc_intro I domD domE g G n x ψ xs Xs ?_ ?_, ?_⟩
  · intro d' hd'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd'
    exact ha i (List.mem_range.mp hi)
  · intro S' hS'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hS'
    exact hb j (List.mem_range.mp hj)
  · exact (pad_truth_eq_FO I domD domE (g 0) (G 0) a b x ψ _).mp
      (wF_realizes I domD domE g G x ψ xs Xs hex_pad).2

/-- Single-step second-order witness lemma `skolem_step_SO`
(`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem skolem_step_SO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) (a : FoAssign D) (b : SoAssign D)
    (n : ℕ) (X : SoVar) (ψ : Formula)
    (ha : ∀ i < fresh ψ, (stage I domD domE g G n).1 (a i))
    (hb : ∀ j < fresh2 ψ, (stage I domD domE g G n).2 (b j))
    (hex : ∃ S, domE S ∧ RelativeTruthD I domD domE a (soUpdate b X S) ψ) :
    ∃ S₀, (stage I domD domE g G (n + 1)).2 S₀ ∧
      RelativeTruthD I domD domE a (soUpdate b X S₀) ψ := by
  let xs := (List.range (fresh ψ)).map a
  let Xs := (List.range (fresh2 ψ)).map b
  obtain ⟨S, hS, hψ⟩ := hex
  have hex_pad : ∃ S, domE S ∧
      RelativeTruthD I domD domE (padA (g 0) xs) (soUpdate (padB (G 0) Xs) X S) ψ :=
    ⟨S, hS, (pad_truth_eq_SO I domD domE (g 0) (G 0) a b X ψ S).mpr hψ⟩
  refine ⟨wS I domD domE g G X ψ xs Xs, snd_stage_Suc_intro I domD domE g G n X ψ xs Xs ?_ ?_, ?_⟩
  · intro d' hd'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd'
    exact ha i (List.mem_range.mp hi)
  · intro S' hS'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hS'
    exact hb j (List.mem_range.mp hj)
  · exact (pad_truth_eq_SO I domD domE (g 0) (G 0) a b X ψ _).mp
      (wS_realizes I domD domE g G X ψ xs Xs hex_pad).2

/-- First-order Tarski–Vaught closure `stage_TV_FO` (`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem stage_TV_FO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {a : FoAssign D} {b : SoAssign D}
    (ha : IntoPred a (omegaFoDom I domD domE g G))
    (hb : IntoPred b (omegaSoDom I domD domE g G)) (x : FoVar) (ψ : Formula)
    (hex : ∃ d, domD d ∧ RelativeTruthD I domD domE (foUpdate a x d) b ψ) :
    ∃ d₀, omegaFoDom I domD domE g G d₀ ∧
      RelativeTruthD I domD domE (foUpdate a x d₀) b ψ := by
  obtain ⟨N, hN₁, hN₂⟩ := common_stage_lifted I domD domE g G ha hb (fresh ψ) (fresh2 ψ)
  obtain ⟨d₀, hd₀, hψ⟩ := skolem_step_FO I domD domE g G a b N x ψ hN₁ hN₂ hex
  exact ⟨d₀, ⟨N + 1, hd₀⟩, hψ⟩

/-- Second-order Tarski–Vaught closure `stage_TV_SO` (`MSOinHOL_lowenheim_skolem_lemmas.thy`). -/
theorem stage_TV_SO (I : Interp D) (domD : FoDom D) (domE : SoDom D)
    (g : FoAssign D) (G : SoAssign D) {a : FoAssign D} {b : SoAssign D}
    (ha : IntoPred a (omegaFoDom I domD domE g G))
    (hb : IntoPred b (omegaSoDom I domD domE g G)) (X : SoVar) (ψ : Formula)
    (hex : ∃ S, domE S ∧ RelativeTruthD I domD domE a (soUpdate b X S) ψ) :
    ∃ S₀, omegaSoDom I domD domE g G S₀ ∧
      RelativeTruthD I domD domE a (soUpdate b X S₀) ψ := by
  obtain ⟨N, hN₁, hN₂⟩ := common_stage_lifted I domD domE g G ha hb (fresh ψ) (fresh2 ψ)
  obtain ⟨S₀, hS₀, hψ⟩ := skolem_step_SO I domD domE g G a b N X ψ hN₁ hN₂ hex
  exact ⟨S₀, ⟨N + 1, hS₀⟩, hψ⟩

/-! ## 4. Surjective reindexing (`reindex_one`, `reindex`, `reindex_coincide`) -/

/-- Surjective reindexing for a single variable sort (`reindex_one` in
`MSOinHOL_lowenheim_skolem_lemmas.thy`): given a countable nonempty predicate $P$ on $\alpha$, an
assignment $f : \mathbb{N} \to \alpha$ mapping into $P$, and a free-variable predicate bounded by
`fr : ℕ`, there exists an assignment $f' : \mathbb{N} \to \alpha$ whose range is exactly $P$ and
which agrees with $f$ on all indices satisfying `free`. -/
theorem reindex_one {α : Type u} {P : α → Prop} {f : ℕ → α} (free : ℕ → Prop) (fr : ℕ)
    (hbound : ∀ x, free x → x < fr)
    (hcnt : (Set.ofPred P).Countable) (hne : (Set.ofPred P).Nonempty) (hf : IntoPred f P) :
    ∃ f' : ℕ → α, RangePred f' = P ∧ ∀ i, free i → f' i = f i := by
  classical
  have : Countable (Subtype P) := hcnt.to_subtype
  have : Nonempty (Subtype P) := hne.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Subtype P)
  let f' : ℕ → α := fun i ↦ if i < fr then f i else (e (i - fr)).1
  refine ⟨f', ?_, fun i hi ↦ by simp [f', hbound i hi]⟩
  apply subpred_antisymm
  · rintro _ ⟨i, rfl⟩
    dsimp [f']
    split_ifs
    · exact hf i
    · exact (e (i - fr)).2
  · intro x hx
    obtain ⟨n, hn⟩ := he ⟨x, hx⟩
    refine ⟨n + fr, ?_⟩
    have hnotlt : ¬ n + fr < fr := by omega
    have hf' : f' (n + fr) = (e ((n + fr) - fr)).1 := by simp [f', hnotlt]
    rw [hf', Nat.add_sub_cancel]
    exact congrArg Subtype.val hn

/-- Two-sorted surjective reindexing (`reindex` in `MSOinHOL_lowenheim_skolem_lemmas.thy`):
given countable nonempty domains `domD₀` and `domE₀` and assignments $g$ into `domD₀` and $G$ into
`domE₀`, there exist assignments $g'$ and $G'$ with $\mathrm{Range}(g') = \mathrm{domD}_0$ and
$\mathrm{Range}(G') = \mathrm{domE}_0$ agreeing with $g$ and $G$ on all free variables of
$\varphi$. -/
theorem reindex {domD₀ : FoDom D} {domE₀ : SoDom D} {g : FoAssign D} {G : SoAssign D}
    (φ : Formula)
    (hcntD : (Set.ofPred domD₀).Countable) (hneD : (Set.ofPred domD₀).Nonempty)
    (hcntE : (Set.ofPred domE₀).Countable) (hneE : (Set.ofPred domE₀).Nonempty)
    (hg : IntoPred g domD₀) (hG : IntoPred G domE₀) :
    ∃ (g' : FoAssign D) (G' : SoAssign D),
      RangePred g' = domD₀ ∧ RangePred G' = domE₀ ∧
        (∀ x, isFree x φ → g' x = g x) ∧ (∀ X, isFree2 X φ → G' X = G X) := by
  obtain ⟨g', hg'range, hg'eq⟩ :=
    reindex_one (fun x ↦ isFree x φ) (fresh φ) (fun _ h ↦ lt_fresh_of_isFree h) hcntD hneD hg
  obtain ⟨G', hG'range, hG'eq⟩ :=
    reindex_one (fun X ↦ isFree2 X φ) (fresh2 φ) (fun _ h ↦ lt_fresh2_of_isFree2 h) hcntE hneE hG
  exact ⟨g', G', hg'range, hG'range, hg'eq, hG'eq⟩

/-- Combined reindexing and coincidence lemma (`reindex_coincide` in
`MSOinHOL_lowenheim_skolem_lemmas.thy`): over any countable sub-domains `domD₀` and `domE₀`
containing the values of $g$ and $G$, there exist reindexed assignments $g', G'$ with
$\mathrm{Range}(g') = \mathrm{domD}_0$ and $\mathrm{Range}(G') = \mathrm{domE}_0$ preserving the
truth value of $\varphi$. -/
theorem reindex_coincide (I : Interp D) {domD₀ : FoDom D} {domE₀ : SoDom D}
    {g : FoAssign D} {G : SoAssign D} (φ : Formula)
    (hcntD : (Set.ofPred domD₀).Countable) (hcntE : (Set.ofPred domE₀).Countable)
    (hg : IntoPred g domD₀) (hG : IntoPred G domE₀) :
    ∃ (g' : FoAssign D) (G' : SoAssign D),
      RangePred g' = domD₀ ∧ RangePred G' = domE₀ ∧
        (RelativeTruthD I (RangePred g') (RangePred G') g' G' φ ↔
          RelativeTruthD I domD₀ domE₀ g G φ) := by
  have hneD : (Set.ofPred domD₀).Nonempty := ⟨g 0, hg 0⟩
  have hneE : (Set.ofPred domE₀).Nonempty := ⟨G 0, hG 0⟩
  obtain ⟨g', G', hgr, hGr, hgeq, hGeq⟩ := reindex φ hcntD hneD hcntE hneE hg hG
  refine ⟨g', G', hgr, hGr, ?_⟩
  rw [hgr, hGr]
  exact coincidence I domD₀ domE₀ hgeq hGeq

end Papers.arxiv_2609_07345
end
