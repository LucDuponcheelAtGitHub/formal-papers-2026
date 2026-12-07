module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07116.AbacdcSemiring
import Papers.arxiv_2601_07116.SubvarietyLattice
import Papers.arxiv_2601_07116.WWordCombinatorics
import Papers.arxiv_2601_07116.ZiminWordsB21

/-!
# Main Theorems on Semiring and Semigroup Variety Intervals

Formalizes the main theorems and corollaries from Section 3 of Zidong Gao, Miaomiao Ren, and
Mengya Yue, *The Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the
Cardinality of the Continuum* (`arXiv:2601.07116`, compiled source `GRY.tex`), under standard Lean
axioms:

- **Lemma 3.1 (`flatWordSemiring_wWord_satisfiesAiZero_iff`)**: for $m, n \in
  \mathbb{N}_+$, $S(\mathbf{w}_n) \models \mathbf{w}_m \approx 0$ if and only if $n \neq m$;
- **Lemma 3.2 (`flatWordSemiring_wWord_satisfies_eq_wWord'_iff`,
  `flatWordSemiring_wWord_satisfies_semigroup_eq_wWord'_iff`)**: for $m, n \in \mathbb{N}_+$,
  $S(\mathbf{w}_n)$ satisfies $\mathbf{w}_m \approx \mathbf{w}_m'$ (as an ai-semiring identity
  and as a semigroup identity) if and only if $n \neq m$;
- **Theorem 3.3 (`card_varietyInterval_S7_eq_continuum`)**: if $S$ is an ai-semiring
  with $S_7 \in \mathsf{V}(S)$ and every $\mathbf{w}_n$ ($n \in \mathbb{N}_+$) is an isoterm for
  $S$, then $|[\mathsf{V}(S_7), \mathsf{V}(S)]| = 2^{\aleph_0}$;
- **Corollary 3.4 (`card_varietyInterval_S7_abacdc_eq_continuum`)**:
  $|[\mathsf{V}(S_7), \mathsf{V}(M(abacdc))]| = 2^{\aleph_0}$;
- **Theorem 1.1 (`card_varietyInterval_S7_B21_eq_continuum`)**:
  $|[\mathsf{V}(S_7), \mathsf{V}(B_2^1)]| = 2^{\aleph_0}$;
- **Theorem 1.2 (`card_semigroupVarietyInterval_S7_B21_eq_continuum`)**:
  $|[\mathsf{V}_s(S_7), \mathsf{V}_s(B_2^1)]| = 2^{\aleph_0}$.

## Main declarations

- `flatWordSemiring_wWord_satisfiesAiZero_iff`.
- `flatWordSemiring_wWord_satisfies_eq_wWord'_iff`,
  `flatWordSemiring_wWord_satisfies_semigroup_eq_wWord'_iff`.
- `card_varietyInterval_S7_eq_continuum`, `card_varietyInterval_S7_abacdc_eq_continuum`,
  `card_varietyInterval_S7_B21_eq_continuum`, `card_semigroupVarietyInterval_S7_B21_eq_continuum`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 1 and Section 3 (Lemma 3.1, Corollary 3.4 on
  $M(abacdc)$, and the proofs of Theorem 1.1 and Theorem 1.2).
-/

public section

namespace Papers.arxiv_2601_07116

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)
open Cardinal

/-! ### Private Algebraic and Word-Relabeling Helpers -/

section Helpers

private lemma countable_addIdempFunctions :
    Countable (Σ l : ℕ, addIdempSemiring.Functions l) := by
  let enc : (Σ l : ℕ, addIdempSemiring.Functions l) → Bool := fun p ↦
    match p.1, p.2 with
    | 2, AddIdempFunc.add => false
    | 2, AddIdempFunc.mul => true
  have hinj : Function.Injective enc := by
    rintro ⟨l₁, f₁⟩ ⟨l₂, f₂⟩ h
    cases f₁ <;> cases f₂ <;> first | rfl | exact absurd h (by decide)
  exact hinj.countable

private lemma realize_map_toTerm {S α β : Type*} [AddIdempSemiring S] (u : FreeSemigroup α)
    (f : α → β) (v : β → S) :
    (u.map f).toTerm.realize v = u.toTerm.realize (v ∘ f) := by
  rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext
      (f := (FreeSemigroup.lift v).comp (FreeSemigroup.map f))
      (g := FreeSemigroup.lift (v ∘ f))
      (funext fun a ↦ by simp [FreeSemigroup.map_of])) u

private lemma lift_eq_of_eqOn_vars {α S : Type*} [Semigroup S] [DecidableEq α] {f g : α → S}
    {w : FreeSemigroup α} (h : ∀ a ∈ w.vars, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    exact h a (by simp)
  | ih2 a y _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h a (by simp), ih (fun b hb ↦ h b (by simp [hb]))]

private lemma satisfiesEquation_of_satisfiesAiZero {T α : Type*} [AddIdempSemiring T]
    {u v : FreeSemigroup α} (hu : SatisfiesAiZero T u) (hv : SatisfiesAiZero T v) :
    SatisfiesEquation T u.toTerm v.toTerm := by
  intro val
  obtain ⟨hRu, _, _⟩ := hu
  obtain ⟨_, hLv, _⟩ := hv
  let σ₁ : Option α → T := fun o ↦ match o with | none => v.toTerm.realize val | some a => val a
  let σ₂ : Option α → T := fun o ↦ match o with | none => u.toTerm.realize val | some a => val a
  have h1 := hRu σ₁
  have h2 := hLv σ₂
  have hc₁ : σ₁ ∘ Option.some = val := rfl
  have hc₂ : σ₂ ∘ Option.some = val := rfl
  have h1' : (u.map Option.some).toTerm.realize σ₁ * σ₁ none =
      (u.map Option.some).toTerm.realize σ₁ := by
    simpa [AddIdempSemiring.realize_mulTerm] using h1
  have h2' : σ₂ none * (v.map Option.some).toTerm.realize σ₂ =
      (v.map Option.some).toTerm.realize σ₂ := by
    simpa [AddIdempSemiring.realize_mulTerm] using h2
  rw [realize_map_toTerm, hc₁] at h1'
  rw [realize_map_toTerm, hc₂] at h2'
  exact h1'.symm.trans h2'

private lemma satisfiesEquation_semigroupWordTerm_iff_toTerm {T α : Type*} [AddIdempSemiring T]
    (u v : FreeSemigroup α) :
    SatisfiesEquation T (semigroupWordTerm u) (semigroupWordTerm v) ↔
      SatisfiesEquation T u.toTerm v.toTerm := by
  rw [satisfiesEquation_iff, satisfiesEquation_iff]
  refine forall_congr' fun val ↦ ?_
  rw [realize_semigroupWordTerm, realize_semigroupWordTerm,
    FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]

private lemma addIdempVariety_subset_of_bundled_mem {S T : Type} [AddIdempSemiring S]
    [AddIdempSemiring T] (hST : AddIdempSemiring.bundled S ∈ AddIdempSemiring.variety T) :
    AddIdempSemiring.variety S ⊆ AddIdempSemiring.variety T := by
  intro B hB
  rw [AddIdempSemiring.mem_variety_iff] at hST hB ⊢
  exact fun e he ↦ hB e (hST e he)

private lemma bundled_addIdemp_mem_variety_of_emb {S T : Type} [AddIdempSemiring S]
    [AddIdempSemiring T] (e : S ↪[addIdempSemiring] T) :
    AddIdempSemiring.bundled S ∈ AddIdempSemiring.variety T := by
  rw [AddIdempSemiring.mem_variety_iff]
  intro eq hsat v
  exact e.injective
    ((HomClass.realize_term e.toHom (t := eq.2.1) (v := v)).symm.trans
      ((hsat (e ∘ v)).trans (HomClass.realize_term e.toHom (t := eq.2.2) (v := v))))

private lemma realize_addIdemp_prod {S₁ S₂ : Type*} [AddIdempSemiring S₁] [AddIdempSemiring S₂]
    {α : Type*} (t : addIdempSemiring.Term α) (v : α → S₁ × S₂) :
    @Term.realize addIdempSemiring (S₁ × S₂) AddIdempSemiring.toStructure _ v t =
      (t.realize (fun a ↦ (v a).1), t.realize (fun a ↦ (v a).2)) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [@AddIdempSemiring.realize_addTerm _ (S₁ × S₂) _ _ AddIdempSemiring.toStructure,
      ih₁, ih₂, AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm,
      Prod.mk_add_mk]
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [@AddIdempSemiring.realize_mulTerm _ (S₁ × S₂) _ _ AddIdempSemiring.toStructure,
      ih₁, ih₂, AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm,
      Prod.mk_mul_mk]

private lemma satisfiesEquation_addIdemp_prod_iff {S₁ S₂ : Type*} [AddIdempSemiring S₁]
    [AddIdempSemiring S₂] [Nonempty S₁] [Nonempty S₂] {α : Type*}
    {t₁ t₂ : addIdempSemiring.Term α} :
    @SatisfiesEquation addIdempSemiring (S₁ × S₂) AddIdempSemiring.toStructure _ t₁ t₂ ↔
      SatisfiesEquation S₁ t₁ t₂ ∧ SatisfiesEquation S₂ t₁ t₂ := by
  refine ⟨fun h ↦ ⟨fun v₁ ↦ ?_, fun v₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ v ↦ ?_⟩
  · obtain ⟨y₂⟩ := ‹Nonempty S₂›
    have hv := h (fun a ↦ (v₁ a, y₂))
    rw [realize_addIdemp_prod, realize_addIdemp_prod] at hv
    exact (Prod.mk.inj hv).1
  · obtain ⟨y₁⟩ := ‹Nonempty S₁›
    have hv := h (fun a ↦ (y₁, v₂ a))
    rw [realize_addIdemp_prod, realize_addIdemp_prod] at hv
    exact (Prod.mk.inj hv).2
  · rw [realize_addIdemp_prod, realize_addIdemp_prod]
    exact Prod.ext (h₁ _) (h₂ _)

private lemma bundled_addIdemp_prod_mem_variety {S₁ S₂ T : Type} [AddIdempSemiring S₁]
    [AddIdempSemiring S₂] [AddIdempSemiring T] [Nonempty S₁] [Nonempty S₂]
    (h₁ : AddIdempSemiring.bundled S₁ ∈ AddIdempSemiring.variety T)
    (h₂ : AddIdempSemiring.bundled S₂ ∈ AddIdempSemiring.variety T) :
    AddIdempSemiring.bundled (S₁ × S₂) ∈ AddIdempSemiring.variety T := by
  rw [AddIdempSemiring.mem_variety_iff] at h₁ h₂ ⊢
  intro eq hsat
  change @SatisfiesEquation addIdempSemiring (S₁ × S₂) AddIdempSemiring.toStructure _
    eq.2.1 eq.2.2
  have hs₁ : SatisfiesEquation S₁ eq.2.1 eq.2.2 := h₁ eq hsat
  have hs₂ : SatisfiesEquation S₂ eq.2.1 eq.2.2 := h₂ eq hsat
  exact satisfiesEquation_addIdemp_prod_iff.mpr ⟨hs₁, hs₂⟩

private def s7EmbProd (n : ℕ+) :
    @Language.Embedding addIdempSemiring S7
      (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
      AddIdempSemiring.toStructure AddIdempSemiring.toStructure :=
  @Language.Embedding.mk addIdempSemiring S7
    (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
    AddIdempSemiring.toStructure AddIdempSemiring.toStructure
    ⟨fun x ↦ (x, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    (fun {_} f xs ↦ by
      cases f
      · change (xs 0 + xs 1, (0 : FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))) =
            (xs 0, 0) + (xs 1, 0)
        exact Prod.ext rfl (AddIdempSemiring.add_self 0).symm
      · change (xs 0 * xs 1, (0 : FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))) =
            (xs 0, 0) * (xs 1, 0)
        exact Prod.ext rfl (zero_mul 0).symm)
    (fun {_} r _ ↦ r.elim)

private lemma xVar_eq (i : ℕ) : xVar i = 2 * i := rfl

private lemma yVar_eq (i : ℕ) : yVar i = 2 * i + 1 := rfl

private lemma var_lt_of_mem_midBlocksList (k a : ℕ) (ha : a ∈ midBlocksList k) :
    a < 2 * k + 10 := by
  induction k with
  | zero => simp at ha
  | succ k ih =>
    rw [midBlocksList_succ, List.mem_append, midBlockList_def] at ha
    rcases ha with hk | hblk
    · have := ih hk; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl <;>
        simp only [xVar_eq, yVar_eq] <;> omega

private lemma var_lt_of_mem_wWord (m : ℕ+) {a : ℕ} (ha : a ∈ (wWord m).vars) :
    a < 2 * m.1 + 10 := by
  rw [FreeSemigroup.mem_vars, toList_wWord, wWordList_def, List.mem_append, List.mem_append] at ha
  rcases ha with (hpre | hmid) | hsuf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
    rcases hpre with rfl | rfl | rfl | rfl <;> simp only [xVar_eq, yVar_eq] <;> omega
  · exact var_lt_of_mem_midBlocksList m.1 a hmid
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
    rcases hsuf with rfl | rfl | rfl | rfl <;> simp only [xVar_eq, yVar_eq] <;> omega

private lemma var_lt_of_mem_wWord' (m : ℕ+) {a : ℕ} (ha : a ∈ (wWord' m).vars) :
    a < 2 * m.1 + 10 := by
  rw [FreeSemigroup.mem_vars, toList_wWord', wWordList'_def, List.mem_append,
    List.mem_append] at ha
  rcases ha with (hpre | hmid) | hsuf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
    rcases hpre with rfl | rfl | rfl | rfl <;> simp only [xVar_eq, yVar_eq] <;> omega
  · exact var_lt_of_mem_midBlocksList m.1 a hmid
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
    rcases hsuf with rfl | rfl | rfl | rfl <;> simp only [xVar_eq, yVar_eq] <;> omega

private def wFinEmb (m : ℕ+) (a : ℕ) : Fin (2 * m.1 + 10) :=
  ⟨a % (2 * m.1 + 10), Nat.mod_lt a (by omega)⟩

private def wFinProj (m : ℕ+) (i : Fin (2 * m.1 + 10)) : ℕ := i.1

private lemma wFinProj_wFinEmb (m : ℕ+) {a : ℕ} (ha : a < 2 * m.1 + 10) :
    wFinProj m (wFinEmb m a) = a :=
  Nat.mod_eq_of_lt ha

private def wFinEquation (m : ℕ+) : addIdempSemiring.FinEquation :=
  ⟨2 * m.1 + 10,
   ((wWord m).map (wFinEmb m)).toTerm,
   ((wWord' m).map (wFinEmb m)).toTerm⟩

private lemma satisfiesEquation_wFinEquation_iff (R : Type*) [AddIdempSemiring R] (m : ℕ+) :
    SatisfiesEquation R (wFinEquation m).2.1 (wFinEquation m).2.2 ↔
      SatisfiesEquation R (wWord m).toTerm (wWord' m).toTerm := by
  rw [satisfiesEquation_iff, satisfiesEquation_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (v ∘ wFinProj m)
    have hv1 : ((wWord m).map (wFinEmb m)).toTerm.realize (v ∘ wFinProj m) =
        ((wWord' m).map (wFinEmb m)).toTerm.realize (v ∘ wFinProj m) := hv
    rw [realize_map_toTerm, realize_map_toTerm, FreeSemigroup.realize_toTerm,
      FreeSemigroup.realize_toTerm] at hv1
    rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
    have hw : FreeSemigroup.lift ((v ∘ wFinProj m) ∘ wFinEmb m) (wWord m) =
        FreeSemigroup.lift v (wWord m) :=
      lift_eq_of_eqOn_vars fun a ha ↦ by
        simp [Function.comp_apply, wFinProj_wFinEmb m (var_lt_of_mem_wWord m ha)]
    have hw' : FreeSemigroup.lift ((v ∘ wFinProj m) ∘ wFinEmb m) (wWord' m) =
        FreeSemigroup.lift v (wWord' m) :=
      lift_eq_of_eqOn_vars fun a ha ↦ by
        simp [Function.comp_apply, wFinProj_wFinEmb m (var_lt_of_mem_wWord' m ha)]
    rwa [hw, hw'] at hv1
  · have h1 : (wFinEquation m).2.1.realize v =
        ((wWord m).map (wFinEmb m)).toTerm.realize (fun i : Fin (2 * m.1 + 10) ↦ v i) := rfl
    have h2 : (wFinEquation m).2.2.realize v =
        ((wWord' m).map (wFinEmb m)).toTerm.realize (fun i : Fin (2 * m.1 + 10) ↦ v i) := rfl
    rw [h1, h2, realize_map_toTerm, realize_map_toTerm]
    exact h ((fun i : Fin (2 * m.1 + 10) ↦ v i) ∘ wFinEmb m)

private def wSemigroupFinEquation (m : ℕ+) : semigroupLang.FinEquation :=
  ⟨2 * m.1 + 10,
   semigroupWordTerm ((wWord m).map (wFinEmb m)),
   semigroupWordTerm ((wWord' m).map (wFinEmb m))⟩

private lemma satisfiesEquation_wSemigroupFinEquation_iff (R : Type*) [AddIdempSemiring R]
    (m : ℕ+) :
    SatisfiesEquation R (wSemigroupFinEquation m).2.1 (wSemigroupFinEquation m).2.2 ↔
      SatisfiesEquation R (semigroupWordTerm (wWord m)) (semigroupWordTerm (wWord' m)) := by
  rw [satisfiesEquation_iff, satisfiesEquation_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (v ∘ wFinProj m)
    have hv1 : (semigroupWordTerm ((wWord m).map (wFinEmb m))).realize (v ∘ wFinProj m) =
        (semigroupWordTerm ((wWord' m).map (wFinEmb m))).realize (v ∘ wFinProj m) := hv
    rw [realize_semigroupWordTerm, realize_semigroupWordTerm,
      ← FreeSemigroup.realize_toTerm, ← FreeSemigroup.realize_toTerm,
      realize_map_toTerm, realize_map_toTerm,
      FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm] at hv1
    rw [realize_semigroupWordTerm, realize_semigroupWordTerm]
    have hw : FreeSemigroup.lift ((v ∘ wFinProj m) ∘ wFinEmb m) (wWord m) =
        FreeSemigroup.lift v (wWord m) :=
      lift_eq_of_eqOn_vars fun a ha ↦ by
        simp [Function.comp_apply, wFinProj_wFinEmb m (var_lt_of_mem_wWord m ha)]
    have hw' : FreeSemigroup.lift ((v ∘ wFinProj m) ∘ wFinEmb m) (wWord' m) =
        FreeSemigroup.lift v (wWord' m) :=
      lift_eq_of_eqOn_vars fun a ha ↦ by
        simp [Function.comp_apply, wFinProj_wFinEmb m (var_lt_of_mem_wWord' m ha)]
    rwa [hw, hw'] at hv1
  · have h1 : (wSemigroupFinEquation m).2.1.realize v =
        (semigroupWordTerm ((wWord m).map (wFinEmb m))).realize
          (fun i : Fin (2 * m.1 + 10) ↦ v i) := rfl
    have h2 : (wSemigroupFinEquation m).2.2.realize v =
        (semigroupWordTerm ((wWord' m).map (wFinEmb m))).realize
          (fun i : Fin (2 * m.1 + 10) ↦ v i) := rfl
    rw [h1, h2, realize_semigroupWordTerm, realize_semigroupWordTerm,
      ← FreeSemigroup.realize_toTerm, ← FreeSemigroup.realize_toTerm,
      realize_map_toTerm, realize_map_toTerm,
      FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
    have hs := h ((fun i : Fin (2 * m.1 + 10) ↦ v i) ∘ wFinEmb m)
    rw [realize_semigroupWordTerm, realize_semigroupWordTerm] at hs
    exact hs

end Helpers

/-! ### Lemmas 3.1 and 3.2: Separation in `S(\mathbf{w}_n)` -/

section WWordSeparation

/-- **Lemma 3.1**: for `m, n : ℕ+`, the flat word semiring `S(w_n)` satisfies
`w_m ≈ 0` (`SatisfiesAiZero`) if and only if `n ≠ m`. -/
theorem flatWordSemiring_wWord_satisfiesAiZero_iff (m n : ℕ+) :
    SatisfiesAiZero (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) (wWord m) ↔
      n ≠ m :=
  pairwiseWordFree_satisfiesAiZero_iff pairwiseWordFree_wWord n m

/-- **Lemma 3.2 (ai-semiring identity)**: for `m, n : ℕ+`, the flat word semiring
`S(w_n)` satisfies `w_m ≈ w_m'` if and only if `n ≠ m`. -/
theorem flatWordSemiring_wWord_satisfies_eq_wWord'_iff (m n : ℕ+) :
    SatisfiesEquation (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
      (wWord m).toTerm (wWord' m).toTerm ↔ n ≠ m := by
  refine ⟨fun hsat hnm ↦ ?_, fun hnm ↦ ?_⟩
  · subst hnm
    exact flatWordSemiring_not_satisfies_wWord_eq_wWord' n hsat
  · have hwm : SatisfiesAiZero (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) (wWord m) :=
      (flatWordSemiring_wWord_satisfiesAiZero_iff m n).mpr hnm
    have hwm' : SatisfiesAiZero (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) (wWord' m) :=
      (isWordFree_iff_satisfiesAiZero (wWord' m) (wWord n)).mp (wWord'_isWordFree hnm.symm)
    exact satisfiesEquation_of_satisfiesAiZero hwm hwm'

/-- **Lemma 3.2 (semigroup identity)**: for `m, n : ℕ+`, the flat word semiring
`S(w_n)` satisfies the semigroup identity `w_m ≈ w_m'` if and only if `n ≠ m`. -/
theorem flatWordSemiring_wWord_satisfies_semigroup_eq_wWord'_iff (m n : ℕ+) :
    SatisfiesEquation (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
      (semigroupWordTerm (wWord m)) (semigroupWordTerm (wWord' m)) ↔ n ≠ m := by
  rw [satisfiesEquation_semigroupWordTerm_iff_toTerm]
  exact flatWordSemiring_wWord_satisfies_eq_wWord'_iff m n

end WWordSeparation

/-! ### Theorem 3.3 and Corollary 3.4 on `M(abacdc)` -/

section VarietyIntervalTheorems

/-- **Theorem 3.3**: if `S` is an ai-semiring such that `S_7 ∈ V(S)` and every word
`w_n` (`n : ℕ+`) is an isoterm for `S`, then the variety interval `[V(S_7), V(S)]` has the
cardinality of the continuum `𝔠`. -/
theorem card_varietyInterval_S7_eq_continuum (S : Type) [AddIdempSemiring S]
    (hS7 : AddIdempSemiring.bundled S7 ∈ AddIdempSemiring.variety S)
    (hiso : ∀ n : ℕ+, IsIsoterm S (wWord n)) :
    #(VarietyInterval addIdempSemiring
        (AddIdempSemiring.variety S7) (AddIdempSemiring.variety S)) = 𝔠 := by
  have : ∀ n : ℕ+, Nonempty (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) :=
    fun _ ↦ ⟨0⟩
  let A : ℕ+ → Bundled.{0} addIdempSemiring.Structure := fun n ↦
    AddIdempSemiring.bundled (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
  have hAV : ∀ n : ℕ+, A n ∈ AddIdempSemiring.variety S := fun n ↦
    bundled_addIdemp_prod_mem_variety hS7
      ((isIsoterm_iff_flatWordSemiring_mem_variety S (wWord n)).mp (hiso n))
  have hWA : ∀ n : ℕ+, AddIdempSemiring.variety S7 ⊆ classHSP {A n} := by
    intro n
    have hvar : classHSP {A n} =
        AddIdempSemiring.variety (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) :=
      (AddIdempSemiring.variety_def _).symm
    rw [hvar]
    exact addIdempVariety_subset_of_bundled_mem (bundled_addIdemp_mem_variety_of_emb (s7EmbProd n))
  have hsep : ∀ n m : ℕ+,
      SatisfiesEquation (A n) (wFinEquation m).2.1 (wFinEquation m).2.2 ↔ n ≠ m := by
    intro n m
    change @SatisfiesEquation addIdempSemiring
      (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
      AddIdempSemiring.toStructure _
      (wFinEquation m).2.1 (wFinEquation m).2.2 ↔ n ≠ m
    rw [satisfiesEquation_wFinEquation_iff, satisfiesEquation_addIdemp_prod_iff]
    simp only [s7_satisfies_wWord_eq_wWord' m, true_and]
    exact flatWordSemiring_wWord_satisfies_eq_wWord'_iff m n
  exact card_varietyInterval_eq_continuum_of_family countable_addIdempFunctions
    (AddIdempSemiring.isEquationalVariety_variety S)
    (addIdempVariety_subset_of_bundled_mem hS7)
    A hAV hWA wFinEquation hsep

/-- Multiplicative identity `1` on `abacdcSemiring` given by the empty word. -/
scoped instance instOneAbacdcSemiring : One abacdcSemiring :=
  ⟨FlatMonoidWordSemiring.word 1 one_mem_abacdc⟩

scoped instance instLawfulIdentityAbacdcSemiring :
    Std.LawfulIdentity (· * ·) (1 : abacdcSemiring) where
  left_id x := by
    cases x with
    | zero => rfl
    | word s hs =>
      change FlatMonoidWordSemiring.word 1 one_mem_abacdc *
          FlatMonoidWordSemiring.word s hs = FlatMonoidWordSemiring.word s hs
      rw [FlatMonoidWordSemiring.mul_word_word_of_mem one_mem_abacdc hs (by simpa using hs)]
      exact FlatMonoidWordSemiring.word_inj.mpr (one_mul s)
  right_id x := by
    cases x with
    | zero => rfl
    | word s hs =>
      change FlatMonoidWordSemiring.word s hs *
          FlatMonoidWordSemiring.word 1 one_mem_abacdc = FlatMonoidWordSemiring.word s hs
      rw [FlatMonoidWordSemiring.mul_word_word_of_mem hs one_mem_abacdc (by simpa using hs)]
      exact FlatMonoidWordSemiring.word_inj.mpr (mul_one s)

private lemma freeMonoid_eq_of_toList_eq {α : Type*} {u v : FreeMonoid α}
    (h : u.toList = v.toList) : u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

private lemma realize_ofList_abacdcLetterAssign (l : List (Fin 4)) (hl : l ≠ []) :
    (FreeSemigroup.ofList l hl).toTerm.realize abacdcLetterAssign =
      if hu : FreeMonoid.ofList l ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) then
        FlatMonoidWordSemiring.word (FreeMonoid.ofList l) hu
      else 0 := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      have hof : FreeSemigroup.ofList [a] hl = FreeSemigroup.of a := rfl
      have ha : FreeMonoid.ofList [a] ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := by
        simpa using of_mem_abacdc a
      rw [hof, FreeSemigroup.toTerm_of, Term.realize_var]
      simp only [ha, ↓reduceDIte]
      exact FlatMonoidWordSemiring.word_inj.mpr (freeMonoid_eq_of_toList_eq (by simp))
    | cons b s =>
      have hmul : FreeSemigroup.ofList (a :: b :: s) hl =
          FreeSemigroup.of a * FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) :=
        FreeSemigroup.toList_injective (by simp)
      have ha : FreeMonoid.of a ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := of_mem_abacdc a
      have hprod : FreeMonoid.of a * FreeMonoid.ofList (b :: s) =
          FreeMonoid.ofList (a :: b :: s) :=
        freeMonoid_eq_of_toList_eq (by simp)
      rw [hmul, FreeSemigroup.realize_toTerm, map_mul, FreeSemigroup.lift_of,
        ← FreeSemigroup.realize_toTerm, ih (List.cons_ne_nil b s)]
      change FlatMonoidWordSemiring.word (FreeMonoid.of a) ha *
        (if hu : FreeMonoid.ofList (b :: s) ∈
            monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) then
          FlatMonoidWordSemiring.word (FreeMonoid.ofList (b :: s)) hu
        else 0) =
        if hu : FreeMonoid.ofList (a :: b :: s) ∈
            monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) then
          FlatMonoidWordSemiring.word (FreeMonoid.ofList (a :: b :: s)) hu
        else 0
      by_cases hs : FreeMonoid.ofList (b :: s) ∈
          monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4)))
      · simp only [hs, ↓reduceDIte]
        by_cases has : FreeMonoid.ofList (a :: b :: s) ∈
            monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4)))
        · simp only [has, ↓reduceDIte,
            FlatMonoidWordSemiring.mul_word_word_of_mem ha hs (hprod ▸ has)]
          exact FlatMonoidWordSemiring.word_inj.mpr hprod
        · simp only [has, ↓reduceDIte,
            FlatMonoidWordSemiring.mul_word_word_of_notMem ha hs (hprod ▸ has)]
      · simp only [hs, ↓reduceDIte, mul_zero]
        have hnot : FreeMonoid.ofList (a :: b :: s) ∉
            monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := by
          intro has
          rw [← hprod] at has
          exact hs (right_mem_monoidWordSubwords_of_mul has)
        simp only [hnot, ↓reduceDIte]

private lemma xyxztz_isIsoterm_abacdc : IsIsoterm abacdcSemiring xyxztzWord := by
  rw [← isMinimalWord_iff_isIsoterm]
  refine abacdcSemiring_isMinimalWord_of_fin4 xyxztzWord
    (by change xyxztzWord.toList.length ≤ 6; rw [toList_xyxztzWord]; decide) ?_
  intro u _ _ habsorb
  have hw_mem : FreeMonoid.ofList xyxztzWord.toList ∈
      monoidWordSubwords ({abacdcWord} : Set (FreeMonoid (Fin 4))) := by
    rw [toList_xyxztzWord]
    exact subset_monoidWordSubwords _ rfl
  have hw_eval : xyxztzWord.toTerm.realize abacdcLetterAssign =
      FlatMonoidWordSemiring.word (FreeMonoid.ofList xyxztzWord.toList) hw_mem := by
    have hof : xyxztzWord = FreeSemigroup.ofList xyxztzWord.toList xyxztzWord.toList_ne_nil :=
      (FreeSemigroup.ofList_toList xyxztzWord).symm
    conv_lhs => rw [hof]
    rw [realize_ofList_abacdcLetterAssign]
    simp only [hw_mem, ↓reduceDIte]
  have hrel := habsorb abacdcLetterAssign
  rw [hw_eval] at hrel
  have hu_eval : u.toTerm.realize abacdcLetterAssign =
      FlatMonoidWordSemiring.word (FreeMonoid.ofList xyxztzWord.toList) hw_mem := by
    by_contra hne
    rw [FlatMonoidWordSemiring.add_eq_of_ne hne] at hrel
    exact FlatMonoidWordSemiring.word_ne_zero _ hw_mem hrel.symm
  have hu_of : u = FreeSemigroup.ofList u.toList u.toList_ne_nil :=
    (FreeSemigroup.ofList_toList u).symm
  conv_lhs at hu_eval => rw [hu_of]
  rw [realize_ofList_abacdcLetterAssign] at hu_eval
  split_ifs at hu_eval with hu_mem
  · have hfm := FlatMonoidWordSemiring.word_inj.mp hu_eval
    have hlist : u.toList = xyxztzWord.toList := by
      simpa using congrArg FreeMonoid.toList hfm
    exact FreeSemigroup.toList_injective hlist

/-- **Corollary (`GRY.tex:540-542`)**: the variety interval `[V(S_7), V(M(abacdc))]` has the
cardinality of the continuum `𝔠`. -/
theorem card_varietyInterval_S7_abacdc_eq_continuum :
    #(VarietyInterval addIdempSemiring
        (AddIdempSemiring.variety S7) (AddIdempSemiring.variety abacdcSemiring)) = 𝔠 :=
  card_varietyInterval_S7_eq_continuum abacdcSemiring
    (bundled_addIdemp_mem_variety_of_emb s7EmbAbacdc)
    (isIsoterm_wWord_of_xyxztz (bundled_M2_mem_variety_of_emb m2EmbAbacdc)
      xyxztz_isIsoterm_abacdc)

/-! ### Main Theorems 1.1 and 1.2 -/

/-- **Theorem 1.1**: the interval `[V(S_7), V(B_2^1)]` of ai-semiring varieties
has the cardinality of the continuum `𝔠`. -/
theorem card_varietyInterval_S7_B21_eq_continuum :
    #(VarietyInterval addIdempSemiring
        (AddIdempSemiring.variety S7) (AddIdempSemiring.variety B21)) = 𝔠 :=
  card_varietyInterval_S7_eq_continuum B21
    (bundled_addIdemp_mem_variety_of_emb s7EmbB21)
    wWord_isIsoterm_B21

private lemma semigroupVariety_subset_of_bundled_mem {S T : Type} [Semigroup S] [Semigroup T]
    (hST : bundledSemigroup S ∈ semigroupVariety T) :
    semigroupVariety S ⊆ semigroupVariety T := by
  have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_semigroupVariety T)
  rw [semigroupVariety_def]
  exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.singleton_subset_iff.mpr hST)

private lemma bundled_semigroup_mem_variety_of_emb {S T : Type} [Semigroup S] [Semigroup T]
    (e : S ↪[semigroupLang] T) :
    bundledSemigroup S ∈ semigroupVariety T := by
  rw [semigroupVariety_def, mem_classHSP_iff]
  exact subset_classH _
    (mem_classS_of_embedding (subset_classP _ (Set.mem_singleton _)) e)

private lemma realize_semigroup_prod {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂]
    {α : Type*} (t : semigroupLang.Term α) (v : α → S₁ × S₂) :
    @Term.realize semigroupLang (S₁ × S₂) (toSemigroupStructure _) _ v t =
      (t.realize (fun a ↦ (v a).1), t.realize (fun a ↦ (v a).2)) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f
    have h1 := ih 0
    have h2 := ih 1
    change (@Structure.funMap semigroupLang (S₁ × S₂) (toSemigroupStructure _) 2 .mul
        (fun i ↦ @Term.realize semigroupLang (S₁ × S₂) (toSemigroupStructure _) _ v (ts i))) =
      (Structure.funMap semigroupMulFunc (fun i ↦ (ts i).realize (fun a ↦ (v a).1)),
        Structure.funMap semigroupMulFunc (fun i ↦ (ts i).realize (fun a ↦ (v a).2)))
    rw [CompatibleSemigroup.funMap_mul, CompatibleSemigroup.funMap_mul, h1, h2]
    rfl

private lemma satisfiesEquation_semigroup_prod_iff {S₁ S₂ : Type*} [Semigroup S₁]
    [Semigroup S₂] [Nonempty S₁] [Nonempty S₂] {α : Type*}
    {t₁ t₂ : semigroupLang.Term α} :
    @SatisfiesEquation semigroupLang (S₁ × S₂) (toSemigroupStructure _) _ t₁ t₂ ↔
      SatisfiesEquation S₁ t₁ t₂ ∧ SatisfiesEquation S₂ t₁ t₂ := by
  refine ⟨fun h ↦ ⟨fun v₁ ↦ ?_, fun v₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ v ↦ ?_⟩
  · obtain ⟨y₂⟩ := ‹Nonempty S₂›
    have hv := h (fun a ↦ (v₁ a, y₂))
    rw [realize_semigroup_prod, realize_semigroup_prod] at hv
    exact (Prod.mk.inj hv).1
  · obtain ⟨y₁⟩ := ‹Nonempty S₁›
    have hv := h (fun a ↦ (y₁, v₂ a))
    rw [realize_semigroup_prod, realize_semigroup_prod] at hv
    exact (Prod.mk.inj hv).2
  · rw [realize_semigroup_prod, realize_semigroup_prod]
    exact Prod.ext (h₁ _) (h₂ _)

private lemma bundled_semigroup_prod_mem_variety {S₁ S₂ T : Type} [Semigroup S₁]
    [Semigroup S₂] [Semigroup T] [Nonempty S₁] [Nonempty S₂]
    (h₁ : bundledSemigroup S₁ ∈ semigroupVariety T)
    (h₂ : bundledSemigroup S₂ ∈ semigroupVariety T) :
    bundledSemigroup (S₁ × S₂) ∈ semigroupVariety T := by
  have hmod := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp
    (isEquationalVariety_semigroupVariety T)
  rw [hmod, mem_modelsFinEquations_iff]
  intro eq heq
  have hs₁ : SatisfiesEquation (bundledSemigroup S₁) eq.2.1 eq.2.2 :=
    mem_finEquationalTheory_iff.mp heq (bundledSemigroup S₁) h₁
  have hs₂ : SatisfiesEquation (bundledSemigroup S₂) eq.2.1 eq.2.2 :=
    mem_finEquationalTheory_iff.mp heq (bundledSemigroup S₂) h₂
  change @SatisfiesEquation semigroupLang (S₁ × S₂) (toSemigroupStructure _) _ eq.2.1 eq.2.2
  exact satisfiesEquation_semigroup_prod_iff.mpr ⟨hs₁, hs₂⟩

private def s7SemigroupEmbB21 : S7 ↪[semigroupLang] B21 :=
  mkSemigroupEmbedding
    { toFun := s7EmbB21
      map_mul' := fun x y ↦ by cases x <;> cases y <;> rfl }
    s7EmbB21.injective

private def s7SemigroupEmbProd (n : ℕ+) :
    @Language.Embedding semigroupLang S7
      (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
      (toSemigroupStructure S7) (toSemigroupStructure _) :=
  @Language.Embedding.mk semigroupLang S7
    (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
    (toSemigroupStructure S7) (toSemigroupStructure _)
    ⟨fun x ↦ (x, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    (fun {_} f xs ↦ by
      cases f
      change (xs 0 * xs 1, (0 : FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))) =
          (xs 0, 0) * (xs 1, 0)
      exact Prod.ext rfl (zero_mul 0).symm)
    (fun {_} r _ ↦ r.elim)

/-- **Theorem 1.2**: the interval `[V_s(S_7), V_s(B_2^1)]` of semigroup
varieties has the cardinality of the continuum `𝔠`. -/
theorem card_semigroupVarietyInterval_S7_B21_eq_continuum :
    #(VarietyInterval semigroupLang (semigroupVariety S7) (semigroupVariety B21)) = 𝔠 := by
  have : ∀ n : ℕ+, Nonempty (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) :=
    fun _ ↦ ⟨0⟩
  have hS7_B21 : bundledSemigroup S7 ∈ semigroupVariety B21 :=
    bundled_semigroup_mem_variety_of_emb s7SemigroupEmbB21
  let A : ℕ+ → Bundled.{0} semigroupLang.Structure := fun n ↦
    bundledSemigroup (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
  have hAV : ∀ n : ℕ+, A n ∈ semigroupVariety B21 := fun n ↦
    bundled_semigroup_prod_mem_variety hS7_B21
      ((semigroupIsIsoterm_iff_flatWordSemiring_mem_variety B21 (wWord n)).mp
        (SemigroupIsIsoterm.of_isIsoterm (wWord_isIsoterm_B21 n)))
  have hWA : ∀ n : ℕ+, semigroupVariety S7 ⊆ classHSP {A n} := by
    intro n
    have hvar : classHSP {A n} =
        semigroupVariety (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) :=
      (semigroupVariety_def _).symm
    rw [hvar]
    exact semigroupVariety_subset_of_bundled_mem
      (bundled_semigroup_mem_variety_of_emb (s7SemigroupEmbProd n))
  have hsep : ∀ n m : ℕ+,
      SatisfiesEquation (A n) (wSemigroupFinEquation m).2.1
        (wSemigroupFinEquation m).2.2 ↔ n ≠ m := by
    intro n m
    change @SatisfiesEquation semigroupLang
        (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
        (toSemigroupStructure _) _
        (wSemigroupFinEquation m).2.1 (wSemigroupFinEquation m).2.2 ↔ n ≠ m
    rw [satisfiesEquation_wSemigroupFinEquation_iff, satisfiesEquation_semigroup_prod_iff]
    simp only [s7_satisfies_semigroup_wWord_eq_wWord' m, true_and]
    exact flatWordSemiring_wWord_satisfies_semigroup_eq_wWord'_iff m n
  exact card_varietyInterval_eq_continuum_of_family instCountableSemigroupFunc
    (isEquationalVariety_semigroupVariety B21)
    (semigroupVariety_subset_of_bundled_mem hS7_B21)
    A hAV hWA wSemigroupFinEquation hsep

end VarietyIntervalTheorems

end Papers.arxiv_2601_07116
