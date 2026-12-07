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

import Papers.arxiv_2601_07116.LatticeEmbeddingCounterexample
public import Papers.arxiv_2601_07116.SubvarietyLattice
import Papers.arxiv_2601_07116.WWordCombinatorics
public import Papers.arxiv_2601_07116.ZiminWordsB21

/-!
# Source Discrepancies in Proposition 1.3 and Joint Non-Vacuity Witnesses

Formalizes counterexamples to the lattice-embedding claim and auxiliary proof steps in
Proposition 1.3 (`GRY.tex:316-360`) of Zidong Gao, Miaomiao Ren, and Mengya Yue,
*The Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
the Continuum* (`arXiv:2601.07116`), together with joint non-vacuity of the main hypotheses on
$B_2^1$, all proved unconditionally under standard Lean axioms:

1. `semantics_latticeEmbedding_false`: the existential lattice-embedding claim `(b) => (a)` of
   Proposition 1.3 (`GRY.tex:316-325`) is **false**: for the countable algebraic
   language `actLang` and variety `vN` of pointed left `NMonoid`-acts, there exists a countably
   infinite separated family `(aN, sigmaN)` in `vN` (`exists_separated_family_V_N`), yet **no**
   injective map `ψ : Set ℕ → Subvariety vN` preserves binary joins and binary meets
   (`no_latticeEmbedding_V_N`).
2. `semantics_varphi_not_meet_preserving`: the proof's specific map
   $\varphi(M) = \mathsf{V}(\{A_m \mid m \in M\})$ induced by a separated family
   $(A_i, \sigma_i)_{i \in \mathbb{N}}$ is an order embedding (`subvarietyOrderEmbeddingOfFamily`)
   and preserves arbitrary suprema (`subvarietyMapOfFamily_sSup`), **but does not preserve binary
   meets** in general (`GRY.tex:343-350`), because $\varphi(M_1 \cap M_2)$ can be strictly smaller
   than $\varphi(M_1) \wedge \varphi(M_2)$.
3. `semantics_varphi_empty_not_mem_interval`: even when $\mathcal{W} \subseteq \mathsf{V}(A_i)$
   for every $i \in I$, $\varphi(\emptyset) = \mathsf{V}(\emptyset)$ consists solely of trivial
   (one-element) algebras (`subsingleton_of_mem_classHSP_empty`), so $\varphi(\emptyset)$ does not
   belong to the interval $[\mathcal{W}, \mathcal{V}]$ whenever $\mathcal{W}$ is nontrivial
   (`GRY.tex:357-360`).
4. `nonVacuity_S7_B21_hypotheses`: $B_2^1$ (with `B21.mulOneClass`) jointly satisfies
   $S_7 \in \mathsf{V}(B_2^1)$, $M_2 \in \mathsf{V}(B_2^1)$, and the isoterm property for
   $xyxztz$ and every $\mathbf{w}_n$ ($n \in \mathbb{N}+$).

## Main declarations

- `semantics_latticeEmbedding_false`
- `semantics_varphi_not_meet_preserving`
- `semantics_varphi_empty_not_mem_interval`
- `nonVacuity_S7_B21_hypotheses`

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 1 (Proposition 1.3,
  `GRY.tex:316-360`) and Section 3.

## Formalization Notes

See `README.md#formalization-notes` for the discussion of all items in
Proposition 1.3.
-/

public section

namespace Papers.arxiv_2601_07116

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Semigroup Helpers and Separated Family for `semantics_varphi_not_meet_preserving` -/

section MeetCounterexample

private def leftZeroZeroMul : Option Bool → Option Bool → Option Bool
  | some i, some _ => some i
  | _, _ => none

@[instance_reducible]
private def leftZeroZeroSemigroup : Semigroup (Option Bool) where
  mul := leftZeroZeroMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

private def rightZeroZeroMul : Option Bool → Option Bool → Option Bool
  | some _, some j => some j
  | _, _ => none

@[instance_reducible]
private def rightZeroZeroSemigroup : Semigroup (Option Bool) where
  mul := rightZeroZeroMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

private def semilatticeBoolMul : Bool → Bool → Bool := (· && ·)

@[instance_reducible]
private def semilatticeBoolSemigroup : Semigroup Bool where
  mul := semilatticeBoolMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

private lemma lift_leftZeroZero_eq_none {α : Type*} [DecidableEq α] (v : α → Option Bool)
    (w : FreeSemigroup α) (h : ∃ a ∈ w.vars, v a = none) :
    @FreeSemigroup.lift α (Option Bool) leftZeroZeroSemigroup v w = none := by
  let _ : Semigroup (Option Bool) := leftZeroZeroSemigroup
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rcases h with ⟨b, hb, hvb⟩
    have hba : b = a := by simpa using hb
    subst hba
    simpa [FreeSemigroup.lift_of] using hvb
  | ih2 a y _ ih =>
    rcases h with ⟨b, hb, hvb⟩
    simp only [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union,
      Finset.mem_singleton] at hb
    rw [map_mul, FreeSemigroup.lift_of]
    change leftZeroZeroMul (v a) (FreeSemigroup.lift v y) = none
    rcases hb with rfl | hby
    · rw [hvb]; rfl
    · rw [ih ⟨b, hby, hvb⟩]; cases v a <;> rfl

private lemma lift_leftZeroZero_of_ne_none {α : Type*} [DecidableEq α] (v : α → Option Bool)
    (w : FreeSemigroup α) (h : ∀ a ∈ w.vars, v a ≠ none) :
    @FreeSemigroup.lift α (Option Bool) leftZeroZeroSemigroup v w = v w.head := by
  let _ : Semigroup (Option Bool) := leftZeroZeroSemigroup
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.lift_of]
  | ih2 a y _ ih =>
    have hva : v a ≠ none := h a (FreeSemigroup.mem_vars.mpr (by simp))
    have hvy : ∀ b ∈ y.vars, v b ≠ none :=
      fun b hb ↦ h b (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.mem_vars.mp hb]))
    have hhead : (FreeSemigroup.of a * y).head = a := rfl
    rw [hhead, map_mul, FreeSemigroup.lift_of]
    change leftZeroZeroMul (v a) (FreeSemigroup.lift v y) = v a
    rw [ih hvy]
    have hvy_head : v y.head ≠ none :=
      hvy y.head (FreeSemigroup.mem_vars.mpr (List.head_mem y.toList_ne_nil))
    cases h1 : v a <;> cases h2 : v y.head <;> simp_all [leftZeroZeroMul]

private lemma lift_rightZeroZero_eq_reverse {α : Type*} (v : α → Option Bool)
    (w : FreeSemigroup α) :
    @FreeSemigroup.lift α (Option Bool) rightZeroZeroSemigroup v w =
      @FreeSemigroup.lift α (Option Bool) leftZeroZeroSemigroup v w.reverse := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.reverse_of,
      @FreeSemigroup.lift_of _ _ rightZeroZeroSemigroup,
      @FreeSemigroup.lift_of _ _ leftZeroZeroSemigroup]
  | ih2 a y _ ih =>
    rw [FreeSemigroup.reverse_mul, FreeSemigroup.reverse_of]
    have hR : @FreeSemigroup.lift α (Option Bool) rightZeroZeroSemigroup v
        (FreeSemigroup.of a * y) =
        rightZeroZeroMul (v a)
          (@FreeSemigroup.lift α (Option Bool) rightZeroZeroSemigroup v y) := by
      let _ : Semigroup (Option Bool) := rightZeroZeroSemigroup
      rw [map_mul, FreeSemigroup.lift_of]; rfl
    have hL : @FreeSemigroup.lift α (Option Bool) leftZeroZeroSemigroup v
        (y.reverse * FreeSemigroup.of a) =
        leftZeroZeroMul (@FreeSemigroup.lift α (Option Bool) leftZeroZeroSemigroup v y.reverse)
          (v a) := by
      let _ : Semigroup (Option Bool) := leftZeroZeroSemigroup
      rw [map_mul, FreeSemigroup.lift_of]; rfl
    rw [hR, hL, ih]
    cases v a <;>
      cases @FreeSemigroup.lift α (Option Bool) leftZeroZeroSemigroup v y.reverse <;> rfl

private def semigroupTermToWord {β : Type*} : semigroupLang.Term β → FreeSemigroup β
  | .var a => FreeSemigroup.of a
  | .func .mul ts => semigroupTermToWord (ts 0) * semigroupTermToWord (ts 1)

private lemma realize_semigroupTerm_eq_lift {T β : Type*} [Semigroup T]
    [semigroupLang.Structure T] [CompatibleSemigroup T]
    (t : semigroupLang.Term β) (v : β → T) :
    t.realize v = FreeSemigroup.lift v (semigroupTermToWord t) := by
  induction t with
  | var a => simp [semigroupTermToWord]
  | func g ts ih =>
    cases g
    change Structure.funMap semigroupMulFunc (fun i ↦ (ts i).realize v) =
      FreeSemigroup.lift v (semigroupTermToWord (ts 0) * semigroupTermToWord (ts 1))
    rw [CompatibleSemigroup.funMap_mul, map_mul, ih 0, ih 1]

private lemma satisfiesEquation_bundledSemigroup_iff (S : Type*) [Semigroup S]
    {β : Type*} {t₁ t₂ : semigroupLang.Term β} :
    SatisfiesEquation (bundledSemigroup S) t₁ t₂ ↔
      ∀ v : β → S, FreeSemigroup.lift v (semigroupTermToWord t₁) =
        FreeSemigroup.lift v (semigroupTermToWord t₂) := by
  rw [bundledSemigroup_def, satisfiesEquation_iff]
  exact forall_congr' fun v ↦ by
    change @Term.realize semigroupLang S (toSemigroupStructure S) β v t₁ =
        @Term.realize semigroupLang S (toSemigroupStructure S) β v t₂ ↔ _
    rw [@realize_semigroupTerm_eq_lift S β _ (toSemigroupStructure S)
          (instCompatibleToSemigroupStructure S),
        @realize_semigroupTerm_eq_lift S β _ (toSemigroupStructure S)
          (instCompatibleToSemigroupStructure S)]

private lemma satisfiesEquation_bundledSemigroup_word_iff (S : Type*) [Semigroup S]
    {β : Type*} {p q : FreeSemigroup β} :
    SatisfiesEquation (bundledSemigroup S) (semigroupWordTerm p) (semigroupWordTerm q) ↔
      ∀ v : β → S, FreeSemigroup.lift v p = FreeSemigroup.lift v q := by
  rw [bundledSemigroup_def, satisfiesEquation_iff]
  exact forall_congr' fun v ↦ by
    change @Term.realize semigroupLang S (toSemigroupStructure S) β v (semigroupWordTerm p) =
        @Term.realize semigroupLang S (toSemigroupStructure S) β v (semigroupWordTerm q) ↔ _
    rw [@realize_semigroupWordTerm S β _ (toSemigroupStructure S)
          (instCompatibleToSemigroupStructure S),
        @realize_semigroupWordTerm S β _ (toSemigroupStructure S)
          (instCompatibleToSemigroupStructure S)]

private lemma vars_subset_of_satisfiesLift_leftZeroZero {n : ℕ} (p q : FreeSemigroup (Fin n))
    (hsat : ∀ v : Fin n → Option Bool,
      @FreeSemigroup.lift _ _ leftZeroZeroSemigroup v p =
        @FreeSemigroup.lift _ _ leftZeroZeroSemigroup v q) :
    p.vars ⊆ q.vars := by
  intro a ha
  by_contra hna
  let v : Fin n → Option Bool := fun x ↦ if x = a then none else some false
  have hp := lift_leftZeroZero_eq_none v p ⟨a, ha, by simp [v]⟩
  have hq := lift_leftZeroZero_of_ne_none v q fun b hb ↦ by
    have hba : b ≠ a := fun h ↦ hna (h ▸ hb)
    simp [v, hba]
  have heq := hsat v
  rw [hp, hq] at heq
  have hba : q.head ≠ a := fun h ↦ hna (h ▸ FreeSemigroup.mem_vars.mpr
    (List.head_mem q.toList_ne_nil))
  exact (by simp [v, hba] : v q.head ≠ none) heq.symm

private lemma satisfiesLift_leftZeroZero_iff {n : ℕ} (p q : FreeSemigroup (Fin n)) :
    (∀ v : Fin n → Option Bool,
      @FreeSemigroup.lift _ _ leftZeroZeroSemigroup v p =
        @FreeSemigroup.lift _ _ leftZeroZeroSemigroup v q) ↔
      p.vars = q.vars ∧ p.head = q.head := by
  refine ⟨fun hsat ↦ ⟨?_, ?_⟩, fun ⟨hvars, hhead⟩ v ↦ ?_⟩
  · exact Finset.Subset.antisymm (vars_subset_of_satisfiesLift_leftZeroZero p q hsat)
      (vars_subset_of_satisfiesLift_leftZeroZero q p (fun v ↦ (hsat v).symm))
  · let v : Fin n → Option Bool := fun x ↦ some (decide (x = p.head))
    have hp := lift_leftZeroZero_of_ne_none v p (fun _ _ ↦ by simp [v])
    have hq := lift_leftZeroZero_of_ne_none v q (fun _ _ ↦ by simp [v])
    have heq := hsat v
    rw [hp, hq] at heq
    have hdec : decide (q.head = p.head) = true := by
      simpa [v] using (Option.some.inj heq).symm
    exact (decide_eq_true_iff.mp hdec).symm
  · by_cases hall : ∀ a ∈ p.vars, v a ≠ none
    · have hall' : ∀ a ∈ q.vars, v a ≠ none := hvars ▸ hall
      rw [lift_leftZeroZero_of_ne_none v p hall, lift_leftZeroZero_of_ne_none v q hall', hhead]
    · push Not at hall
      have hall' : ∃ a ∈ q.vars, v a = none := hvars ▸ hall
      rw [lift_leftZeroZero_eq_none v p hall, lift_leftZeroZero_eq_none v q hall']

private lemma satisfiesLift_rightZeroZero_iff {n : ℕ} (p q : FreeSemigroup (Fin n)) :
    (∀ v : Fin n → Option Bool,
      @FreeSemigroup.lift _ _ rightZeroZeroSemigroup v p =
        @FreeSemigroup.lift _ _ rightZeroZeroSemigroup v q) ↔
      p.vars = q.vars ∧ p.last = q.last := by
  simp only [lift_rightZeroZero_eq_reverse]
  rw [satisfiesLift_leftZeroZero_iff p.reverse q.reverse,
    FreeSemigroup.vars_reverse, FreeSemigroup.vars_reverse,
    FreeSemigroup.head_reverse, FreeSemigroup.head_reverse]

private lemma lift_semilatticeBool_eq_true_iff {α : Type*} [DecidableEq α] (v : α → Bool)
    (w : FreeSemigroup α) :
    @FreeSemigroup.lift α Bool semilatticeBoolSemigroup v w = true ↔
      ∀ a ∈ w.vars, v a = true := by
  let _ : Semigroup Bool := semilatticeBoolSemigroup
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.lift_of]
  | ih2 a y _ ih =>
    rw [map_mul, FreeSemigroup.lift_of]
    change semilatticeBoolMul (v a) (FreeSemigroup.lift v y) = true ↔ _
    simp [semilatticeBoolMul, ih]

private lemma xVar_eq (i : ℕ) : xVar i = 2 * i := rfl
private lemma yVar_eq (i : ℕ) : yVar i = 2 * i + 1 := rfl

private lemma mem_midBlocksList_iff (k c : ℕ) :
    c ∈ midBlocksList k → ∃ i, 1 ≤ i ∧ i ≤ k ∧ (c = yVar i ∨ c = xVar (i + 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [midBlocksList_succ, List.mem_append, midBlockList_def]
    rintro (hk | hblk)
    · obtain ⟨i, hi1, hik, h⟩ := ih hk
      exact ⟨i, hi1, by omega, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact ⟨k + 1, by omega, le_rfl, Or.inl rfl⟩
      · exact ⟨k + 1, by omega, le_rfl, Or.inr rfl⟩
      · exact ⟨k + 1, by omega, le_rfl, Or.inl rfl⟩

private lemma count_midBlocksList_le_two (k c : ℕ) : (midBlocksList k).count c ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [midBlocksList_succ, List.count_append, midBlockList_def]
    by_cases hc : c = yVar (k + 1) ∨ c = xVar (k + 3)
    · have hnot : c ∉ midBlocksList k := fun hmem ↦ by
        obtain ⟨i, _, hik, rfl | rfl⟩ := mem_midBlocksList_iff k c hmem <;>
          rcases hc with h | h <;>
          simp only [yVar_inj, xVar_inj, yVar_ne_xVar, xVar_ne_yVar] at h <;> omega
      rw [List.count_eq_zero.mpr hnot, zero_add]
      rcases hc with rfl | rfl <;> simp [yVar_ne_xVar, xVar_ne_yVar]
    · push Not at hc
      have h0 : [yVar (k + 1), xVar (k + 1 + 2), yVar (k + 1)].count c = 0 :=
        List.count_eq_zero.mpr (by simp [hc.1, hc.2])
      omega

private lemma count_wWordList_le_two (m : ℕ+) (c : ℕ) : (wWordList m).count c ≤ 2 := by
  rw [wWordList_def, List.count_append, List.count_append]
  let pre := [yVar 0, xVar 1, xVar 2, yVar 0]
  let suf := [yVar (m.1 + 1), xVar (m.1 + 3), xVar (m.1 + 4), yVar (m.1 + 1)]
  have hpre_le : pre.count c ≤ 2 := by
    rcases eq_or_ne c (yVar 0) with rfl | h0
    · simp [pre, yVar_ne_xVar]
    · rcases eq_or_ne c (xVar 1) with rfl | h1
      · simp [pre, xVar_ne_yVar, xVar_inj]
      · rcases eq_or_ne c (xVar 2) with rfl | h2
        · simp [pre, xVar_ne_yVar, xVar_inj]
        · rw [List.count_eq_zero.mpr (by simp [pre, h0, h1, h2])]; omega
  have hsuf_le : suf.count c ≤ 2 := by
    rcases eq_or_ne c (yVar (m.1 + 1)) with rfl | h0
    · simp [suf, yVar_ne_xVar]
    · rcases eq_or_ne c (xVar (m.1 + 3)) with rfl | h1
      · simp [suf, xVar_ne_yVar, xVar_inj]
      · rcases eq_or_ne c (xVar (m.1 + 4)) with rfl | h2
        · simp [suf, xVar_ne_yVar, xVar_inj]
        · rw [List.count_eq_zero.mpr (by simp [suf, h0, h1, h2])]; omega
  have hmid_le := count_midBlocksList_le_two m.1 c
  by_cases hp : c ∈ pre
  · have hm0 : (midBlocksList m.1).count c = 0 := List.count_eq_zero.mpr fun h ↦ by
      obtain ⟨i, hi1, _, hmem⟩ := mem_midBlocksList_iff m.1 c h
      rcases hmem with rfl | rfl <;>
        simp only [pre, List.mem_cons, List.not_mem_nil, or_false, yVar_inj, xVar_inj,
          yVar_ne_xVar, xVar_ne_yVar] at hp <;> rcases hp with hp | hp | hp | hp <;> omega
    have hs0 : suf.count c = 0 := List.count_eq_zero.mpr fun h ↦ by
      simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hp
      simp only [suf, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases hp with rfl | rfl | rfl | rfl <;> rcases h with h | h | h | h <;>
        simp only [yVar_inj, xVar_inj, yVar_ne_xVar, xVar_ne_yVar] at h <;> omega
    change pre.count c + (midBlocksList m.1).count c + suf.count c ≤ 2
    omega
  · rw [List.count_eq_zero.mpr hp, zero_add]
    by_cases hm : c ∈ midBlocksList m.1
    · have hs0 : suf.count c = 0 := List.count_eq_zero.mpr fun h ↦ by
        obtain ⟨i, hi1, him, hmem⟩ := mem_midBlocksList_iff m.1 c hm
        rcases hmem with rfl | rfl <;>
          simp only [suf, List.mem_cons, List.not_mem_nil, or_false, yVar_inj, xVar_inj,
            yVar_ne_xVar, xVar_ne_yVar] at h <;> rcases h with h | h | h | h <;> omega
      change (midBlocksList m.1).count c + suf.count c ≤ 2
      omega
    · rw [List.count_eq_zero.mpr hm, zero_add]
      exact hsuf_le

private lemma flatWordSemiring_wWord_cube_eq_zero (m : ℕ+)
    (s : FlatWordSemiring ({wWord m} : Set (FreeSemigroup ℕ))) : s * s * s = 0 := by
  cases s with
  | zero => simp [FlatWordSemiring.zero_eq]
  | word u hu =>
    by_cases huu : u * u ∈ wordSubwords ({wWord m} : Set (FreeSemigroup ℕ))
    · rw [FlatWordSemiring.mul_word_word_of_mem hu hu huu]
      apply FlatWordSemiring.mul_word_word_of_notMem
      rintro ⟨w, hw, hsub⟩
      rw [Set.mem_singleton_iff.mp hw, FreeSemigroup.isSubword_iff, toList_wWord] at hsub
      have hcnt_le : ((u * u * u).toList).count u.head ≤ (wWordList m).count u.head :=
        hsub.count_le u.head
      have hcnt_u : 1 ≤ u.toList.count u.head :=
        List.count_pos_iff.mpr (List.head_mem u.toList_ne_nil)
      have hcnt_triple : ((u * u * u).toList).count u.head = 3 * u.toList.count u.head := by
        simp [FreeSemigroup.toList_mul, List.count_append]; omega
      have hw_le := count_wWordList_le_two m u.head
      omega
    · rw [FlatWordSemiring.mul_word_word_of_notMem hu hu huu, zero_mul]

private lemma lift_flatWordSemiring_eq_zero_of_isWordFree {α : Type*} {u v : FreeSemigroup α}
    (hfree : IsWordFree u v) (val : α → FlatWordSemiring ({v} : Set (FreeSemigroup α))) :
    FreeSemigroup.lift val u = 0 := by
  classical
  have hz := (isWordFree_iff_satisfiesAiZero u v).mp hfree
  have h1 := hz.1 (fun o ↦ o.elim 0 val)
  rw [AddIdempSemiring.realize_mulTerm, Term.realize_var, FreeSemigroup.realize_toTerm] at h1
  have hmap : FreeSemigroup.lift (fun o : Option α ↦ o.elim (0 : FlatWordSemiring {v}) val)
      (u.map Option.some) = FreeSemigroup.lift val u :=
    DFunLike.congr_fun
      (FreeSemigroup.hom_ext
        (f := (FreeSemigroup.lift _).comp (FreeSemigroup.map Option.some))
        (g := FreeSemigroup.lift val)
        (funext fun a ↦ by simp [FreeSemigroup.map_of])) u
  rw [hmap] at h1
  change FreeSemigroup.lift val u * 0 = FreeSemigroup.lift val u at h1
  rw [mul_zero] at h1
  exact h1.symm

private def pnatSucc (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩

private def finBound (n : ℕ) : ℕ := 2 * (n + 1) + 10

private instance instNeZeroFinBound (n : ℕ) : NeZero (finBound n) := ⟨by simp [finBound]⟩

private def natToFin (K : ℕ) [NeZero K] (a : ℕ) : Fin K :=
  if h : a < K then ⟨a, h⟩ else 0

private lemma wWord_vars_lt (m : ℕ+) {a : ℕ} (ha : a ∈ (wWord m).vars) :
    a < 2 * m.1 + 10 := by
  rw [FreeSemigroup.mem_vars, toList_wWord, wWordList_def, List.mem_append, List.mem_append] at ha
  rcases ha with (hpre | hmid) | hsuf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
    rcases hpre with rfl | rfl | rfl | rfl <;> simp only [xVar_eq, yVar_eq] <;> omega
  · obtain ⟨i, _, him, rfl | rfl⟩ := mem_midBlocksList_iff m.1 a hmid <;>
      simp only [xVar_eq, yVar_eq] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
    rcases hsuf with rfl | rfl | rfl | rfl <;> simp only [xVar_eq, yVar_eq] <;> omega

private lemma wWord_vars_lt_finBound (m : ℕ) {a : ℕ} (ha : a ∈ (wWord (pnatSucc m)).vars) :
    a < finBound m :=
  wWord_vars_lt (pnatSucc m) ha

private lemma wWord'_vars_eq_wWord_vars (m : ℕ+) : (wWord' m).vars = (wWord m).vars := by
  ext x
  simp only [FreeSemigroup.mem_vars, toList_wWord', toList_wWord, wWordList'_def, wWordList_def,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private lemma vars_map_freeSemigroup {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (w : FreeSemigroup α) : (w.map f).vars = w.vars.image f := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.map_of]
  | ih2 a y _ ih => simp [FreeSemigroup.map_of, ih]

private lemma head_map_freeSemigroup {α β : Type*} (f : α → β) (w : FreeSemigroup α) :
    (w.map f).head = f w.head := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.map_of]
  | ih2 a y _ _ => rw [map_mul, FreeSemigroup.map_of]; rfl

private lemma last_map_freeSemigroup {α β : Type*} (f : α → β) (w : FreeSemigroup α) :
    (w.map f).last = f w.last := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.map_of, FreeSemigroup.last_of]
  | ih2 a y _ ih =>
    rw [map_mul, FreeSemigroup.map_of, FreeSemigroup.last_mul, FreeSemigroup.last_mul, ih]

private lemma last_wWord'_eq_wWord (m : ℕ+) : (wWord' m).last = (wWord m).last := by
  simp [FreeSemigroup.last_def, toList_wWord', toList_wWord, wWordList'_def, wWordList_def]

private lemma head_wWord'_eq_wWord (m : ℕ+) : (wWord' m).head = (wWord m).head := by
  have h : ((wWord' m).toList).head? = ((wWord m).toList).head? := by
    simp [toList_wWord', toList_wWord, wWordList'_def, wWordList_def]
  exact Option.some.inj h

private lemma lift_eq_of_eqOn_vars' {α S : Type*} [Semigroup S] [DecidableEq α] {f g : α → S}
    {w : FreeSemigroup α} (h : ∀ a ∈ w.vars, f a = g a) :
    FreeSemigroup.lift f w = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]; exact h a (by simp)
  | ih2 a y _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      h a (by simp), ih (fun b hb ↦ h b (by simp [hb]))]

private lemma satisfiesEquation_bundled_map_natToFin_iff (S : Type*) [Semigroup S]
    {K : ℕ} [NeZero K] {u w : FreeSemigroup ℕ}
    (hu : ∀ a ∈ u.vars, a < K) (hw : ∀ a ∈ w.vars, a < K) :
    SatisfiesEquation (bundledSemigroup S) (semigroupWordTerm (u.map (natToFin K)))
      (semigroupWordTerm (w.map (natToFin K))) ↔
      SatisfiesEquation (bundledSemigroup S) (semigroupWordTerm u) (semigroupWordTerm w) := by
  rw [satisfiesEquation_bundledSemigroup_word_iff S, satisfiesEquation_bundledSemigroup_word_iff S]
  have hcomp : ∀ (z : FreeSemigroup ℕ) (v : Fin K → S),
      FreeSemigroup.lift v (z.map (natToFin K)) = FreeSemigroup.lift (v ∘ natToFin K) z := fun z v ↦
    DFunLike.congr_fun
      (FreeSemigroup.hom_ext
        (f := (FreeSemigroup.lift v).comp (FreeSemigroup.map (natToFin K)))
        (g := FreeSemigroup.lift (v ∘ natToFin K))
        (funext fun a ↦ by simp [FreeSemigroup.map_of])) z
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (fun i : Fin K ↦ v i.1)
    rw [hcomp, hcomp] at hv
    rw [← lift_eq_of_eqOn_vars' (f := (fun i : Fin K ↦ v i.1) ∘ natToFin K) (g := v)
          (fun a ha ↦ by simp [natToFin, hu a ha]),
        ← lift_eq_of_eqOn_vars' (f := (fun i : Fin K ↦ v i.1) ∘ natToFin K) (g := v)
          (fun a ha ↦ by simp [natToFin, hw a ha])]
    exact hv
  · rw [hcomp, hcomp]
    exact h (v ∘ natToFin K)

private lemma flatWordSemiring_length_lt_of_lift_ne_zero {α : Type*} (W : Set (FreeSemigroup α))
    (v : α → FlatWordSemiring W) (u : FreeSemigroup α) (hne : FreeSemigroup.lift v u ≠ 0) :
    ∃ w ∈ W, u.length ≤ w.length := by
  have aux : ∀ (z q : FreeSemigroup α) (hq : q ∈ wordSubwords W),
      FreeSemigroup.lift v z = FlatWordSemiring.word q hq → z.length ≤ q.length := by
    intro z
    induction z using FreeSemigroup.recOnMul with
    | ih1 a =>
      intro q _ _
      have hpos : 0 < q.length := by
        simpa [FreeSemigroup.length_toList] using List.length_pos_of_ne_nil q.toList_ne_nil
      exact hpos
    | ih2 a y _ ih =>
      intro q hq heq
      rw [map_mul, FreeSemigroup.lift_of] at heq
      cases hva : v a with
      | zero =>
        rw [hva, FlatWordSemiring.zero_eq, zero_mul] at heq
        exact absurd heq (FlatWordSemiring.word_ne_zero q hq).symm
      | word qa hqa =>
        cases hvy : FreeSemigroup.lift v y with
        | zero =>
          rw [hva, hvy, FlatWordSemiring.zero_eq, mul_zero] at heq
          exact absurd heq (FlatWordSemiring.word_ne_zero q hq).symm
        | word qy hqy =>
          rw [hva, hvy] at heq
          by_cases hqay : qa * qy ∈ wordSubwords W
          · rw [FlatWordSemiring.mul_word_word_of_mem hqa hqy hqay] at heq
            have hq_eq : qa * qy = q := FlatWordSemiring.word_inj.mp heq
            have hqa_pos : 1 ≤ qa.length := by
              have h0 : 0 < qa.length := by
                simpa [FreeSemigroup.length_toList] using
                  List.length_pos_of_ne_nil qa.toList_ne_nil
              omega
            have hqy_le : y.length ≤ qy.length := ih qy hqy hvy
            have hlen_mul : (qa * qy).length = qa.length + qy.length := FreeSemigroup.length_mul _ _
            rw [← hq_eq, hlen_mul]
            have hlen_ay : (FreeSemigroup.of a * y).length = 1 + y.length :=
              FreeSemigroup.length_mul _ _
            omega
          · rw [FlatWordSemiring.mul_word_word_of_notMem hqa hqy hqay] at heq
            exact absurd heq (FlatWordSemiring.word_ne_zero q hq).symm
  cases hres : FreeSemigroup.lift v u with
  | zero => exact (hne hres).elim
  | word q hq =>
    rcases hq with ⟨w, hw, hsub⟩
    exact ⟨w, hw, (aux u q ⟨w, hw, hsub⟩ hres).trans hsub.length_le⟩

/-- **Counterexample to meet-preservation in Proposition 1.3 (`GRY.tex:343-350`)**:
there exists a countably infinite separated family $(A_i, \sigma_i)_{i \in \mathbb{N}}$ of
semigroups such that $\varphi(\{0, 2\} \cap \{1, 2\}) < \varphi(\{0, 2\}) \wedge \varphi(\{1, 2\})$,
witnessed by the two-element semilattice $S_2$. -/
theorem semantics_varphi_not_meet_preserving :
    let V : Set (Bundled.{0} semigroupLang.Structure) :=
      modelsFinEquations (∅ : Set semigroupLang.FinEquation)
    let hV : IsEquationalVariety V :=
      isEquationalVariety_modelsFinEquations (∅ : Set semigroupLang.FinEquation)
    ∃ (A : ℕ → Bundled.{0} semigroupLang.Structure)
      (hAV : ∀ i, A i ∈ V)
      (σ : ℕ → semigroupLang.FinEquation),
      (∀ i j : ℕ, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j) ∧
        subvarietyMapOfFamily hV A hAV ({0, 2} ∩ {1, 2}) <
          (subvarietyMapOfFamily hV A hAV {0, 2}).meet
            (subvarietyMapOfFamily hV A hAV {1, 2}) := by
  intro V hV
  let A : ℕ → Bundled.{0} semigroupLang.Structure
    | 0 => @bundledSemigroup (Option Bool) leftZeroZeroSemigroup
    | 1 => @bundledSemigroup (Option Bool) rightZeroZeroSemigroup
    | n + 2 =>
      bundledSemigroup (FlatWordSemiring ({wWord (pnatSucc n)} : Set (FreeSemigroup ℕ)))
  let hAV : ∀ i, A i ∈ V := fun _ ↦ fun _ he ↦ he.elim
  let x₀ : FreeSemigroup (Fin 3) := FreeSemigroup.of 0
  let x₁ : FreeSemigroup (Fin 3) := FreeSemigroup.of 1
  let x₂ : FreeSemigroup (Fin 3) := FreeSemigroup.of 2
  let σ : ℕ → semigroupLang.FinEquation
    | 0 => ⟨3, semigroupWordTerm (x₀ * x₀ * x₀ * x₁ * x₂),
              semigroupWordTerm (x₁ * x₁ * x₁ * x₀ * x₂)⟩
    | 1 => ⟨3, semigroupWordTerm (x₀ * x₁ * x₁ * x₁ * x₂),
              semigroupWordTerm (x₀ * x₂ * x₂ * x₂ * x₁)⟩
    | n + 2 =>
      ⟨finBound n, semigroupWordTerm ((wWord (pnatSucc n)).map (natToFin (finBound n))),
          semigroupWordTerm ((wWord' (pnatSucc n)).map (natToFin (finBound n)))⟩
  have hsep : ∀ i j : ℕ, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j := by
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero =>
        refine iff_of_false (fun h ↦ ?_) (by decide)
        dsimp only [A, σ] at h
        let _ : Semigroup (Option Bool) := leftZeroZeroSemigroup
        rw [satisfiesEquation_bundledSemigroup_word_iff (Option Bool)] at h
        have h01 : (0 : Fin 3) = 1 := ((satisfiesLift_leftZeroZero_iff _ _).mp h).2
        exact absurd h01 (by decide)
      | succ j =>
        cases j with
        | zero =>
          refine iff_of_true ?_ (by decide)
          dsimp only [A, σ]
          let _ : Semigroup (Option Bool) := leftZeroZeroSemigroup
          rw [satisfiesEquation_bundledSemigroup_word_iff (Option Bool)]
          exact (satisfiesLift_leftZeroZero_iff _ _).mpr ⟨by decide, rfl⟩
        | succ m =>
          refine iff_of_true ?_ (by omega)
          dsimp only [A, σ]
          let _ : Semigroup (Option Bool) := leftZeroZeroSemigroup
          rw [satisfiesEquation_bundledSemigroup_word_iff (Option Bool)]
          refine (satisfiesLift_leftZeroZero_iff _ _).mpr ⟨?_, ?_⟩
          · rw [vars_map_freeSemigroup, vars_map_freeSemigroup, wWord'_vars_eq_wWord_vars]
          · rw [head_map_freeSemigroup, head_map_freeSemigroup, head_wWord'_eq_wWord]
    | succ i =>
      cases i with
      | zero =>
        cases j with
        | zero =>
          refine iff_of_true ?_ (by decide)
          dsimp only [A, σ]
          let _ : Semigroup (Option Bool) := rightZeroZeroSemigroup
          rw [satisfiesEquation_bundledSemigroup_word_iff (Option Bool)]
          exact (satisfiesLift_rightZeroZero_iff _ _).mpr ⟨by decide, by decide⟩
        | succ j =>
          cases j with
          | zero =>
            refine iff_of_false (fun h ↦ ?_) (by decide)
            dsimp only [A, σ] at h
            let _ : Semigroup (Option Bool) := rightZeroZeroSemigroup
            rw [satisfiesEquation_bundledSemigroup_word_iff (Option Bool)] at h
            have h21 : (2 : Fin 3) = 1 := by
              simpa [x₀, x₁, x₂, FreeSemigroup.last_mul, FreeSemigroup.last_of] using
                ((satisfiesLift_rightZeroZero_iff _ _).mp h).2
            exact absurd h21 (by decide)
          | succ m =>
            refine iff_of_true ?_ (by omega)
            dsimp only [A, σ]
            let _ : Semigroup (Option Bool) := rightZeroZeroSemigroup
            rw [satisfiesEquation_bundledSemigroup_word_iff (Option Bool)]
            refine (satisfiesLift_rightZeroZero_iff _ _).mpr ⟨?_, ?_⟩
            · rw [vars_map_freeSemigroup, vars_map_freeSemigroup, wWord'_vars_eq_wWord_vars]
            · rw [last_map_freeSemigroup, last_map_freeSemigroup, last_wWord'_eq_wWord]
      | succ n =>
        cases j with
        | zero =>
          refine iff_of_true ?_ (by omega)
          dsimp only [A, σ]
          rw [satisfiesEquation_bundledSemigroup_word_iff]
          intro v
          simp only [map_mul, FreeSemigroup.lift_of, x₀, x₁, x₂]
          rw [flatWordSemiring_wWord_cube_eq_zero, flatWordSemiring_wWord_cube_eq_zero,
            zero_mul, zero_mul, zero_mul, zero_mul]
        | succ j =>
          cases j with
          | zero =>
            refine iff_of_true ?_ (by omega)
            dsimp only [A, σ]
            rw [satisfiesEquation_bundledSemigroup_word_iff]
            intro v
            simp only [map_mul, FreeSemigroup.lift_of, x₀, x₁, x₂]
            have hL : v 0 * v 1 * v 1 * v 1 * v 2 = 0 := by
              have h1 : v 0 * v 1 * v 1 * v 1 = v 0 * (v 1 * v 1 * v 1) := by simp [mul_assoc]
              rw [h1, flatWordSemiring_wWord_cube_eq_zero, mul_zero, zero_mul]
            have hR : v 0 * v 2 * v 2 * v 2 * v 1 = 0 := by
              have h1 : v 0 * v 2 * v 2 * v 2 = v 0 * (v 2 * v 2 * v 2) := by simp [mul_assoc]
              rw [h1, flatWordSemiring_wWord_cube_eq_zero, mul_zero, zero_mul]
            exact hL.trans hR.symm
          | succ m =>
            dsimp only [A, σ]
            rw [satisfiesEquation_bundled_map_natToFin_iff
              (FlatWordSemiring ({wWord (pnatSucc n)} : Set (FreeSemigroup ℕ)))
              (K := finBound m) (u := wWord (pnatSucc m)) (w := wWord' (pnatSucc m))
              (fun a ha ↦ wWord_vars_lt_finBound m ha)
              (fun a ha ↦ wWord_vars_lt_finBound m (wWord'_vars_eq_wWord_vars _ ▸ ha))]
            by_cases hnm : n = m
            · subst hnm
              refine iff_of_false ?_ (by simp)
              exact flatWordSemiring_not_satisfies_semigroup_wWord_eq_wWord' (pnatSucc n)
            · have hpnm : pnatSucc m ≠ pnatSucc n := fun h ↦ hnm (by cases h; rfl)
              refine iff_of_true ?_ (by omega)
              rw [satisfiesEquation_bundledSemigroup_word_iff]
              intro v
              rw [lift_flatWordSemiring_eq_zero_of_isWordFree (wWord_isWordFree hpnm) v,
                lift_flatWordSemiring_eq_zero_of_isWordFree (wWord'_isWordFree hpnm) v]
  refine ⟨A, hAV, σ, hsep, lt_of_le_of_ne ?_ ?_⟩
  · rw [Subvariety.le_iff, Subvariety.meet_carrier, subvarietyMapOfFamily_carrier,
      subvarietyMapOfFamily_carrier, subvarietyMapOfFamily_carrier]
    exact Set.subset_inter
      (classHSP_mono (Set.image_mono Set.inter_subset_left))
      (classHSP_mono (Set.image_mono Set.inter_subset_right))
  · intro heq
    let B : Bundled.{0} semigroupLang.Structure :=
      @bundledSemigroup Bool semilatticeBoolSemigroup
    have hB_meet : B ∈ ((subvarietyMapOfFamily hV A hAV {0, 2}).meet
        (subvarietyMapOfFamily hV A hAV {1, 2})).carrier := by
      rw [Subvariety.meet_carrier, subvarietyMapOfFamily_carrier, subvarietyMapOfFamily_carrier]
      refine ⟨?_, ?_⟩
      · rw [← modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, 0},
          mem_modelsFinEquations_iff]
        intro e he
        have hA0 : SatisfiesEquation (A 0) e.2.1 e.2.2 :=
          mem_finEquationalTheory_iff.mp he (A 0) ⟨0, Or.inl rfl, rfl⟩
        dsimp only [A] at hA0
        dsimp only [B]
        let _ : Semigroup (Option Bool) := leftZeroZeroSemigroup
        let _ : Semigroup Bool := semilatticeBoolSemigroup
        rw [satisfiesEquation_bundledSemigroup_iff (Option Bool)] at hA0
        rw [satisfiesEquation_bundledSemigroup_iff Bool]
        have hvars := ((satisfiesLift_leftZeroZero_iff _ _).mp hA0).1
        intro v
        apply Bool.eq_iff_iff.mpr
        rw [lift_semilatticeBool_eq_true_iff, lift_semilatticeBool_eq_true_iff, hvars]
      · rw [← modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, 0},
          mem_modelsFinEquations_iff]
        intro e he
        have hA1 : SatisfiesEquation (A 1) e.2.1 e.2.2 :=
          mem_finEquationalTheory_iff.mp he (A 1) ⟨1, Or.inl rfl, rfl⟩
        dsimp only [A] at hA1
        dsimp only [B]
        let _ : Semigroup (Option Bool) := rightZeroZeroSemigroup
        let _ : Semigroup Bool := semilatticeBoolSemigroup
        rw [satisfiesEquation_bundledSemigroup_iff (Option Bool)] at hA1
        rw [satisfiesEquation_bundledSemigroup_iff Bool]
        have hvars := ((satisfiesLift_rightZeroZero_iff _ _).mp hA1).1
        intro v
        apply Bool.eq_iff_iff.mpr
        rw [lift_semilatticeBool_eq_true_iff, lift_semilatticeBool_eq_true_iff, hvars]
    have hB_inter : B ∈ (subvarietyMapOfFamily hV A hAV ({0, 2} ∩ {1, 2})).carrier := by
      rwa [heq]
    rw [subvarietyMapOfFamily_carrier,
      ← modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, 0},
      mem_modelsFinEquations_iff] at hB_inter
    let wL : FreeSemigroup (Fin 13) :=
      FreeSemigroup.ofList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide)
    let wR : FreeSemigroup (Fin 13) :=
      FreeSemigroup.ofList [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12] (by decide)
    let e12 : semigroupLang.FinEquation := ⟨13, semigroupWordTerm wL, semigroupWordTerm wR⟩
    have he12_mem : e12 ∈ finEquationalTheory (A '' ({0, 2} ∩ {1, 2})) := by
      rw [mem_finEquationalTheory_iff]
      rintro _ ⟨k, hk, rfl⟩
      have hk2 : k = 2 := by
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
        omega
      subst hk2
      dsimp only [A, e12]
      rw [satisfiesEquation_bundledSemigroup_word_iff]
      intro v
      have hzero : ∀ z : FreeSemigroup (Fin 13), z.length = 12 →
          FreeSemigroup.lift v z = 0 := by
        intro z hz
        by_contra hnz
        obtain ⟨w, hw, hle⟩ :=
          flatWordSemiring_length_lt_of_lift_ne_zero
            ({wWord (pnatSucc 0)} : Set (FreeSemigroup ℕ)) (fun a ↦ v (natToFin 13 a))
            (z.map Fin.val) (by
              have hmap : FreeSemigroup.lift (fun a ↦ v (natToFin 13 a)) (z.map Fin.val) =
                  FreeSemigroup.lift v z :=
                DFunLike.congr_fun
                  (FreeSemigroup.hom_ext
                    (f := (FreeSemigroup.lift (fun a ↦ v (natToFin 13 a))).comp
                      (FreeSemigroup.map Fin.val))
                    (g := FreeSemigroup.lift v)
                    (funext fun i ↦ by simp [FreeSemigroup.map_of, natToFin, i.2])) z
              rwa [hmap])
        rw [Set.mem_singleton_iff.mp hw, length_wWord, FreeSemigroup.length_map, hz] at hle
        simp only [pnatSucc] at hle
        omega
      rw [hzero wL rfl, hzero wR rfl]
    have hBe12 := hB_inter e12 he12_mem
    dsimp only [B, e12] at hBe12
    let _ : Semigroup Bool := semilatticeBoolSemigroup
    rw [satisfiesEquation_bundledSemigroup_word_iff Bool] at hBe12
    have hval := hBe12 (fun i : Fin 13 ↦ decide (i.1 < 12))
    have hL_true : FreeSemigroup.lift (fun i : Fin 13 ↦ decide (i.1 < 12)) wL = true :=
      (lift_semilatticeBool_eq_true_iff _ wL).mpr (by decide)
    have hR_false : FreeSemigroup.lift (fun i : Fin 13 ↦ decide (i.1 < 12)) wR = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      have h12 := (lift_semilatticeBool_eq_true_iff _ wR).mp htrue 12 (by decide)
      simp at h12
    rw [hL_true, hR_false] at hval
    exact Bool.noConfusion hval

end MeetCounterexample

/-! ### Empty-Subset Interval Failure and Joint Non-Vacuity on `B_2^1` -/

section IntervalAndNonVacuity

private lemma subsingleton_of_mem_classHSP_empty {L : Language.{0, 0}}
    {C : Bundled.{0} L.Structure} (hC : C ∈ classHSP (∅ : Set (Bundled.{0} L.Structure))) :
    Subsingleton C := by
  rcases hC with ⟨D, ⟨B, ⟨ι, F, hF, ⟨eP⟩⟩, ⟨eS⟩⟩, f, hf⟩
  have hemp : IsEmpty ι := ⟨fun i ↦ hF i⟩
  have hsubPi : Subsingleton (∀ i, F i) := ⟨fun _ _ ↦ funext fun i ↦ hemp.elim i⟩
  have hsubB : Subsingleton B := eP.injective.subsingleton
  have hsubD : Subsingleton D := eS.injective.subsingleton
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  exact congrArg f (Subsingleton.elim a b)

private lemma bundled_mem_variety_of_emb {S T : Type} [AddIdempSemiring S] [AddIdempSemiring T]
    (e : S ↪[addIdempSemiring] T) :
    AddIdempSemiring.bundled S ∈ AddIdempSemiring.variety T := by
  rw [AddIdempSemiring.mem_variety_iff]
  intro eq hsat v
  exact e.injective ((HomClass.realize_term e.toHom (t := eq.2.1) (v := v)).symm.trans
    ((hsat (e ∘ v)).trans (HomClass.realize_term e.toHom (t := eq.2.2) (v := v))))

/-- **Counterexample to interval containment at `M = ∅` in Proposition 1.3
(`GRY.tex:357-360`)**: for `W = V(S_7)`, `V = V(B_2^1)`, and `A_n = S_7 × S(w_n)` (`n : ℕ+`),
every `A_n` lies in `V` and satisfies `W ⊆ V(A_n)`, yet `φ(∅) = V(∅)` does not contain `W` since
`S_7 ∈ W` has three elements while every algebra in `HSP(∅)` is subsingleton. -/
theorem semantics_varphi_empty_not_mem_interval :
    let W : Set (Bundled.{0} addIdempSemiring.Structure) := AddIdempSemiring.variety S7
    let V : Set (Bundled.{0} addIdempSemiring.Structure) := AddIdempSemiring.variety B21
    let hV : IsEquationalVariety V := AddIdempSemiring.isEquationalVariety_variety B21
    let A : ℕ+ → Bundled.{0} addIdempSemiring.Structure :=
      fun n ↦ AddIdempSemiring.bundled (S7 × FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
    ∃ (hAV : ∀ n : ℕ+, A n ∈ V),
      (∀ n : ℕ+, W ⊆ classHSP {A n}) ∧
        ¬ (W ⊆ (subvarietyMapOfFamily hV A hAV (∅ : Set ℕ+)).carrier) := by
  intro W V hV A
  have hS7_V : AddIdempSemiring.bundled S7 ∈ V := bundled_mem_variety_of_emb s7EmbB21
  have hprod_eq : ∀ n : ℕ+,
      classHSP {A n} =
        classHSP ({AddIdempSemiring.bundled S7,
          AddIdempSemiring.bundled (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))} :
            Set (Bundled.{0} addIdempSemiring.Structure)) := fun n ↦ by
    have h := @classHSP_singleton_prod.{0, 0} addIdempSemiring _ S7
      (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ)))
      AddIdempSemiring.toStructure AddIdempSemiring.toStructure inferInstance inferInstance
    dsimp only [A]
    rw [AddIdempSemiring.bundled_def, AddIdempSemiring.bundled_def,
      AddIdempSemiring.bundled_def, AddIdempSemiring.toStructure_prod_eq_prodStructure]
    exact h
  have hAV : ∀ n : ℕ+, A n ∈ V := by
    intro n
    have hSw_V :
        AddIdempSemiring.bundled (FlatWordSemiring ({wWord n} : Set (FreeSemigroup ℕ))) ∈ V :=
      (isIsoterm_iff_flatWordSemiring_mem_variety B21 (wWord n)).mp (wWord_isIsoterm_B21 n)
    have hcl := isEquationalVariety_iff_closed.mp hV
    have hsub : classHSP {A n} ⊆ V := by
      rw [hprod_eq n, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2]
      rintro X (rfl | hX)
      · exact hS7_V
      · rw [Set.mem_singleton_iff.mp hX]; exact hSw_V
    exact hsub (subset_classHSP _ (Set.mem_singleton _))
  refine ⟨hAV, fun n ↦ ?_, fun hsub ↦ ?_⟩
  · have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_classHSP {A n})
    change AddIdempSemiring.variety S7 ⊆ classHSP {A n}
    rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
      Set.singleton_subset_iff, hprod_eq n]
    exact subset_classHSP _ (Or.inl rfl)
  · have hS7_W : AddIdempSemiring.bundled S7 ∈ W := by
      change AddIdempSemiring.bundled S7 ∈ AddIdempSemiring.variety S7
      rw [AddIdempSemiring.variety_def]
      exact subset_classHSP _ (Set.mem_singleton _)
    have hS7_empty : AddIdempSemiring.bundled S7 ∈ classHSP (∅ : Set _) := by
      have hmem := hsub hS7_W
      simpa only [subvarietyMapOfFamily_carrier, Set.image_empty] using hmem
    have : Subsingleton S7 := subsingleton_of_mem_classHSP_empty hS7_empty
    exact absurd (Subsingleton.elim S7.zero S7.one) (by decide)

/-- **Joint non-vacuity of the main hypotheses on `B_2^1`**: with multiplicative identity `1`
given by `B21.mulOneClass`, `B_2^1` simultaneously contains `S_7` and `M_2` in its generated
ai-semiring variety `V(B_2^1)` and admits both `xyxztz` and every test word `w_n` (`n : ℕ+`) as
isoterms. -/
theorem nonVacuity_S7_B21_hypotheses :
    B21.mulOneClass.one = B21.one ∧
      AddIdempSemiring.bundled S7 ∈ AddIdempSemiring.variety B21 ∧
      AddIdempSemiring.bundled AddIdempSemiring.M2 ∈ AddIdempSemiring.variety B21 ∧
      IsIsoterm B21 xyxztzWord ∧
      ∀ n : ℕ+, IsIsoterm B21 (wWord n) :=
  ⟨rfl, bundled_mem_variety_of_emb s7EmbB21, bundled_M2_mem_variety_of_emb m2EmbB21,
    xyxztz_isIsoterm_B21, wWord_isIsoterm_B21⟩

end IntervalAndNonVacuity

/-! ### Refutation of the Existential Lattice-Embedding Claim in Proposition 1.3 -/

section LatticeEmbeddingRefutation

/-- **Refutation of `(b) => (a)` as a lattice embedding in Proposition 1.3
(`GRY.tex:316-325`)**: there exist a countable algebraic language `L`, an equational variety `V`,
and a countably infinite separated family `(A_i, σ_i)_{i ∈ ℕ}` in `V`, yet **no** injective map
`ψ : Set ℕ → Subvariety L V` preserves binary joins (`Subvariety.join`) and binary meets
(`Subvariety.meet`). -/
theorem semantics_latticeEmbedding_false :
    ∃ (L : Language.{0, 0}) (_ : L.IsAlgebraic) (V : Set (Bundled.{0} L.Structure))
      (hV : IsEquationalVariety V),
      Countable (Σ l : ℕ, L.Functions l) ∧
      (∃ (A : ℕ → Bundled.{0} L.Structure) (σ : ℕ → L.FinEquation),
        (∀ i, A i ∈ V) ∧ (∀ i j, SatisfiesEquation (A i) (σ j).2.1 (σ j).2.2 ↔ i ≠ j)) ∧
      ¬ ∃ ψ : Set ℕ → Subvariety L V,
        Function.Injective ψ ∧
        (∀ S T : Set ℕ, ψ (S ∪ T) = (ψ S).join hV (ψ T)) ∧
        (∀ S T : Set ℕ, ψ (S ∩ T) = (ψ S).meet (ψ T)) := by
  refine ⟨actLang, instIsAlgebraicActLang, vN, isEquationalVariety_V_N,
    instCountableActLangFunctions, ⟨aN, sigmaN, exists_separated_family_V_N⟩, ?_⟩
  rintro ⟨ψ, hinj, hjoin, hmeet⟩
  let e := Subvariety.orderIsoPaperLib actLang vN
  let ψ' : Set ℕ → FirstOrder.Language.Subvariety vN := fun S ↦ e (ψ S)
  let L := FirstOrder.Language.Subvariety.completeLattice isEquationalVariety_V_N
  have hle_iff : ∀ {U₁ U₂ : FirstOrder.Language.Subvariety vN},
      @LE.le _ L.toLE U₁ U₂ ↔ U₁ ≤ U₂ := fun {U₁ U₂} ↦
    (@inf_eq_left (FirstOrder.Language.Subvariety vN) L.toSemilatticeInf U₁ U₂).symm.trans
      ⟨fun h ↦ Set.inter_eq_left.mp
        ((FirstOrder.Language.Subvariety.completeLattice_inf_coe
          isEquationalVariety_V_N U₁ U₂).symm.trans
          (congrArg (fun S : FirstOrder.Language.Subvariety vN ↦ S.1) h)),
       fun h ↦ FirstOrder.Language.Subvariety.ext
        ((FirstOrder.Language.Subvariety.completeLattice_inf_coe
          isEquationalVariety_V_N U₁ U₂).trans (Set.inter_eq_left.mpr h))⟩
  refine no_latticeEmbedding_V_N ψ' (e.injective.comp hinj) ?_ ?_
  · intro S T
    have hsup : ψ (S ∪ T) = (ψ S).join isEquationalVariety_V_N (ψ T) := hjoin S T
    have hle1 : ψ' S ≤ ψ' (S ∪ T) := e.map_rel_iff.mpr
      (hsup ▸ (Set.subset_union_left.trans (subset_classHSP _)))
    have hle2 : ψ' T ≤ ψ' (S ∪ T) := e.map_rel_iff.mpr
      (hsup ▸ (Set.subset_union_right.trans (subset_classHSP _)))
    apply @le_antisymm _ L.toPartialOrder
    · refine hle_iff.mpr ?_
      rw [FirstOrder.Language.Subvariety.le_iff_subset]
      have hcl := isEquationalVariety_iff_closed.mp (@SemilatticeSup.sup _ L.toSemilatticeSup
        (ψ' S) (ψ' T)).2.1
      change (ψ (S ∪ T)).carrier ⊆ (@SemilatticeSup.sup _ L.toSemilatticeSup (ψ' S) (ψ' T)).1
      rw [hsup, Subvariety.join_def]
      refine (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.union_subset ?_ ?_)
      · exact FirstOrder.Language.Subvariety.le_iff_subset.mp
          (hle_iff.mp (@le_sup_left _ L.toSemilatticeSup (ψ' S) (ψ' T)))
      · exact FirstOrder.Language.Subvariety.le_iff_subset.mp
          (hle_iff.mp (@le_sup_right _ L.toSemilatticeSup (ψ' S) (ψ' T)))
    · exact @sup_le _ L.toSemilatticeSup (ψ' S) (ψ' T) (ψ' (S ∪ T))
        (hle_iff.mpr hle1) (hle_iff.mpr hle2)
  · intro S T
    have hinf : ψ (S ∩ T) = (ψ S).meet (ψ T) := hmeet S T
    apply FirstOrder.Language.Subvariety.ext
    change (ψ' (S ∩ T)).1 =
      (@SemilatticeInf.inf _ L.toSemilatticeInf (ψ' S) (ψ' T)).1
    rw [FirstOrder.Language.Subvariety.completeLattice_inf_coe]
    change (ψ (S ∩ T)).carrier = (ψ S).carrier ∩ (ψ T).carrier
    rw [hinf, Subvariety.meet_carrier]

end LatticeEmbeddingRefutation

end Papers.arxiv_2601_07116
