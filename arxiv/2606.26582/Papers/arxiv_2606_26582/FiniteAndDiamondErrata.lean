module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Set.Instances
public import Papers.arxiv_2606_26582.QuotientTimeStructure
public import Papers.arxiv_2606_26582.WalksAndStabilization

import Mathlib.Data.Rat.Encodable

/-!
# Finite, Countable, and Diamond Counterexamples for Source Discrepancies (`arXiv:2606.26582v3`)

Explicit, compiling counterexamples on genuine combinatorial and order-theoretic carriers for
compiled-source discrepancies in Sections 5 and 6 (and their Appendix proofs) of Shravan Luckraz,
"Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`,
`newtreeinfinite.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). See `ErrataCounterexamples.lean` for Errata 1–2,
`ContinuumErrataCounterexamples.lean` for Errata 5–7, `BorelKrnCounterexample.lean` for Erratum 9,
and `Papers/arxiv_2606_26582/README.md` (`## Formalization Notes`) for detailed notes.

## Main declarations

- Erratum 3 (Sec 5.1 & Appendix):
  `ratIccLtDigraph`, `ratIccLtDigraph_isAcyclic`, `erratum3a_sec5_no_maximal_chain_rat`,
  `omegaPlusOneDigraph`, `omegaPlusOneDigraph_isAcyclic`,
  `erratum3b_app_no_maximal_walk_omegaPlusOne`, `erratum3c_app_omegaPlusOne_no_transitiveReduction`.
- Erratum 4 (Sec 6 Corollary):
  `HeightTwoDiamond`, `HeightTwoDiamond.le`, `HeightTwoDiamond.lt`,
  `heightTwoDiamond_covBy_iff`, `erratum4a_sec6_heightTwoDiamond_countable_unique_TR`,
  `erratum4b_sec6_heightTwoDiamond_not_intervalFinite`.
- Erratum 8 (Sec 5.2 & Appendix "Algorithm correctness"):
  `erratum8_app_finiteCandidateReduction_cycleDigraph_three_eq_bot`,
  `erratum8b_sec5_finiteCandidateReduction_symQuot_cycleDigraph_three_eq_bot`.
-/

public section

namespace Papers.arxiv_2606_26582

open Function Relation Set

private lemma reachable_mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u v : V}
    (h : Reachable D₁ u v) : Reachable D₂ u v :=
  reachable_iff.mpr (ReflTransGen.mono hle _ _ (reachable_iff.mp h))

/-! ### Erratum 3: Section 5.1 & Appendix, Nonexistence of Maximal Chains and Walks -/

section Erratum3

/-- Strict-order digraph `(· < ·)` on the countable rational unit interval `Set.Icc (0 : ℚ) 1`. -/
def ratIccLtDigraph : Digraph (Set.Icc (0 : ℚ) 1) where
  Adj x y := x < y

/-- Definitional expansion of `ratIccLtDigraph`. -/
lemma ratIccLtDigraph_def :
    ratIccLtDigraph = ⟨fun x y : Set.Icc (0 : ℚ) 1 ↦ x < y⟩ := by
  unfold ratIccLtDigraph
  rfl

/-- Adjacency characterization for `ratIccLtDigraph`. -/
@[simp, grind =]
lemma ratIccLtDigraph_adj (x y : Set.Icc (0 : ℚ) 1) :
    ratIccLtDigraph.Adj x y ↔ x < y := by
  unfold ratIccLtDigraph
  rfl

/-- `ratIccLtDigraph` is acyclic (and its symmetric quotient is acyclic). -/
theorem ratIccLtDigraph_isAcyclic :
    ratIccLtDigraph.IsAcyclic ∧ SymQuot.IsAcyclic ratIccLtDigraph := by
  have htrans : ∀ {x y : Set.Icc (0 : ℚ) 1},
      TransGen ratIccLtDigraph.Adj x y → x < y := by
    intro x y h
    induction h with
    | single hxy => exact hxy
    | tail _ hbc ih => exact ih.trans hbc
  have hacyc : ratIccLtDigraph.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro x hx
    exact lt_irrefl x (htrans hx)
  have hsym : SymQuot.IsAcyclic ratIccLtDigraph := by
    rw [symQuot_isAcyclic_iff_reachable_symRel]
    intro x y hxy hyx
    have hxle : x ≤ y := by
      rcases reflTransGen_iff_eq_or_transGen.mp (reachable_iff.mp hxy) with rfl | h
      · exact le_rfl
      · exact (htrans h).le
    have hyle : y ≤ x := by
      rcases reflTransGen_iff_eq_or_transGen.mp (reachable_iff.mp hyx) with rfl | h
      · exact le_rfl
      · exact (htrans h).le
    rw [le_antisymm hxle hyle]
    exact symRel_refl ratIccLtDigraph y
  exact ⟨hacyc, hsym⟩

/-- **Erratum 3a** (Sec 5.1 Lemma "Maximal chains on the quotient"): on the countable poset
`Set.Icc (0 : ℚ) 1`, every finite strictly increasing chain from `0` to `1` admits a strictly
longer sublist extension from `0` to `1`. -/
theorem erratum3a_sec5_no_maximal_chain_rat :
    Countable (Set.Icc (0 : ℚ) 1) ∧
      ratIccLtDigraph.IsAcyclic ∧
      (0 : Set.Icc (0 : ℚ) 1) ≤ 1 ∧
      ∀ l : List (Set.Icc (0 : ℚ) 1),
        l.IsChain (· < ·) → l.head? = some 0 → l.getLast? = some 1 →
        ∃ l' : List (Set.Icc (0 : ℚ) 1),
          l'.IsChain (· < ·) ∧ l'.head? = some 0 ∧ l'.getLast? = some 1 ∧
          List.Sublist l l' ∧ l ≠ l' := by
  refine ⟨inferInstance, ratIccLtDigraph_isAcyclic.1,
    show (0 : ℚ) ≤ 1 from zero_le_one, fun l hchain hhead hlast ↦ ?_⟩
  cases l with
  | nil => simp at hhead
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      have h01 : (0 : Set.Icc (0 : ℚ) 1) = 1 := hhead.symm.trans hlast
      have : (0 : ℚ) = 1 := congrArg Subtype.val h01
      norm_num at this
    | cons b t' =>
      have hab : a < b := (List.isChain_cons_cons.mp hchain).1
      have hbt' : (b :: t').IsChain (· < ·) := (List.isChain_cons.mp hchain).2
      let m : Set.Icc (0 : ℚ) 1 :=
        ⟨(a.1 + b.1) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
      have ham : a < m := show a.1 < (a.1 + b.1) / 2 by linarith [show a.1 < b.1 from hab]
      have hmb : m < b := show (a.1 + b.1) / 2 < b.1 by linarith [show a.1 < b.1 from hab]
      refine ⟨a :: m :: b :: t', ?_, hhead, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨ham, List.isChain_cons_cons.mpr ⟨hmb, hbt'⟩⟩
      · simpa [List.getLast?_cons_cons] using hlast
      · exact List.Sublist.cons_cons a (List.Sublist.cons m (List.Sublist.refl (b :: t')))
      · intro heq
        have hlen := congrArg List.length heq
        simp at hlen

/-- Countable acyclic digraph on `Option ℕ` (`ω + 1` top-augmented successor graph) with arcs
`some n → some (n + 1)` and `some n → none`. -/
def omegaPlusOneDigraph : Digraph (Option ℕ) where
  Adj u v := ∃ n : ℕ, u = some n ∧ (v = some (n + 1) ∨ v = none)

/-- Definitional expansion of `omegaPlusOneDigraph`. -/
lemma omegaPlusOneDigraph_def :
    omegaPlusOneDigraph =
      ⟨fun u v : Option ℕ ↦ ∃ n : ℕ, u = some n ∧ (v = some (n + 1) ∨ v = none)⟩ := by
  unfold omegaPlusOneDigraph
  rfl

/-- Adjacency characterization for `omegaPlusOneDigraph`. -/
@[simp, grind =]
lemma omegaPlusOneDigraph_adj (u v : Option ℕ) :
    omegaPlusOneDigraph.Adj u v ↔
      ∃ n : ℕ, u = some n ∧ (v = some (n + 1) ∨ v = none) := by
  unfold omegaPlusOneDigraph
  rfl

/-- `omegaPlusOneDigraph` is acyclic. -/
theorem omegaPlusOneDigraph_isAcyclic : omegaPlusOneDigraph.IsAcyclic := by
  have htrans : ∀ {u v : Option ℕ}, TransGen omegaPlusOneDigraph.Adj u v →
      ∃ a : ℕ, u = some a ∧ ∀ b : ℕ, v = some b → a < b := by
    intro u v huv
    induction huv with
    | single h =>
      rw [omegaPlusOneDigraph_adj] at h
      obtain ⟨a, rfl, h1 | h2⟩ := h
      · cases h1; exact ⟨a, rfl, fun c hc ↦ by cases hc; omega⟩
      · exact ⟨a, rfl, fun _ hc ↦ by cases h2; cases hc⟩
    | @tail b c _ hbc ih =>
      obtain ⟨a, rfl, ha⟩ := ih
      rw [omegaPlusOneDigraph_adj] at hbc
      obtain ⟨m, rfl, h1 | h2⟩ := hbc
      · exact ⟨a, rfl, fun e he ↦ by cases h1; cases he; have := ha m rfl; omega⟩
      · exact ⟨a, rfl, fun _ hc ↦ by cases h2; cases hc⟩
  rw [Digraph.isAcyclic_iff]
  intro u hu
  obtain ⟨a, rfl, ha⟩ := htrans hu
  exact lt_irrefl a (ha a rfl)

/-- **Erratum 3b** (Appendix Lemma "Existence of maximal walks"): in the countable acyclic digraph
`omegaPlusOneDigraph`, `none` is reachable from `some 0`, yet every walk from `some 0` to `none`
admits a strictly longer walk extending it as a vertex subsequence. -/
theorem erratum3b_app_no_maximal_walk_omegaPlusOne :
    Countable (Option ℕ) ∧
      omegaPlusOneDigraph.IsAcyclic ∧
      Reachable omegaPlusOneDigraph (some 0) none ∧
      ∀ p : TauCeti.ArrowWalk omegaPlusOneDigraph.AdjHom (some 0) none,
        ∃ q : TauCeti.ArrowWalk omegaPlusOneDigraph.AdjHom (some 0) none,
          p.length < q.length ∧ List.Sublist p.vertices q.vertices := by
  refine ⟨inferInstance, omegaPlusOneDigraph_isAcyclic,
    Reachable.single ((omegaPlusOneDigraph_adj _ _).mpr ⟨0, rfl, Or.inr rfl⟩), fun p ↦ ?_⟩
  cases p with
  | @cons x _ p₀ e =>
    cases x with
    | none =>
      obtain ⟨_, hnone, -⟩ := (omegaPlusOneDigraph_adj none none).mp e.down
      cases hnone
    | some k =>
      let e₁ : omegaPlusOneDigraph.AdjHom (some k) (some (k + 1)) :=
        ⟨(omegaPlusOneDigraph_adj _ _).mpr ⟨k, rfl, Or.inl rfl⟩⟩
      let e₂ : omegaPlusOneDigraph.AdjHom (some (k + 1)) none :=
        ⟨(omegaPlusOneDigraph_adj _ _).mpr ⟨k + 1, rfl, Or.inr rfl⟩⟩
      let p₀' : TauCeti.ArrowWalk omegaPlusOneDigraph.AdjHom (some 0) (some k) := p₀
      let q : TauCeti.ArrowWalk omegaPlusOneDigraph.AdjHom (some 0) none :=
        TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons p₀' e₁) e₂
      refine ⟨q, ?_, ?_⟩
      · change TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons p₀' e) <
          TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons p₀' e₁) e₂)
        simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons]
        omega
      · change List.Sublist (TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons p₀' e))
          (TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons p₀' e₁) e₂))
        rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
          TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.concat_eq_append,
          List.concat_eq_append, List.append_assoc]
        exact (List.Sublist.cons (some (k + 1)) (List.Sublist.refl [none])).append_left _

private lemma reachable_deleteEdge_of_not_reachable_left {V : Type*} {D H : Digraph V}
    (hle : H ≤ D) (u v : V) {a b : V} (hab : Reachable H a b) (hnot : ¬ Reachable D a u) :
    Reachable (deleteEdge H u v) a b := by
  rw [reachable_iff] at hab ⊢
  induction hab using ReflTransGen.head_induction_on with
  | refl => exact ReflTransGen.refl
  | @head x y hxy _ ih =>
    have hx_ne : x ≠ u := fun heq ↦ hnot (heq ▸ reachable_refl D x)
    have hnot_y : ¬ Reachable D y u := fun hyu ↦ hnot ((Reachable.single (hle hxy)).trans hyu)
    exact ReflTransGen.head (deleteEdge_adj _ _ _ _ _ |>.mpr ⟨hxy, fun hpair ↦ hx_ne hpair.1⟩)
      (ih hnot_y)

private lemma reachable_deleteEdge_of_not_reachable_right {V : Type*} {D H : Digraph V}
    (hle : H ≤ D) (u v : V) {a b : V} (hab : Reachable H a b) (hnot : ¬ Reachable D v b) :
    Reachable (deleteEdge H u v) a b := by
  rw [reachable_iff] at hab ⊢
  induction hab with
  | refl => exact ReflTransGen.refl
  | @tail x y _ hxy ih =>
    have hy_ne : y ≠ v := fun heq ↦ hnot (heq ▸ reachable_refl D y)
    have hnot_x : ¬ Reachable D v x := fun hvx ↦ hnot (hvx.trans (Reachable.single (hle hxy)))
    exact (ih hnot_x).tail (deleteEdge_adj _ _ _ _ _ |>.mpr ⟨hxy, fun hpair ↦ hy_ne hpair.2⟩)

private lemma isDigraphTransitiveReduction_le_minimalEdges {V : Type*} {D H : Digraph V}
    (hacyc : D.IsAcyclic) (hTR : IsDigraphTransitiveReduction D H) :
    H ≤ minimalEdges D := by
  intro u v huv
  have hTR' := isDigraphTransitiveReduction_iff.mp hTR
  refine (minimalEdges_adj D u v).mpr ⟨hTR'.1 huv, ?_⟩
  rintro ⟨w, hwu, hwv, huw, hwv_r⟩
  let H' : Digraph V := deleteEdge H u v
  have hle' : H' ≤ H := deleteEdge_le H u v
  have hnot_wu : ¬ Reachable D w u := fun hwu_r ↦
    hwu (hacyc.eq_of_reflTransGen (reachable_iff.mp huw) (reachable_iff.mp hwu_r)).symm
  have hnot_vw : ¬ Reachable D v w := fun hvw_r ↦
    hwv (hacyc.eq_of_reflTransGen (reachable_iff.mp hwv_r) (reachable_iff.mp hvw_r))
  have hreach_uv : Reachable H' u v :=
    (reachable_deleteEdge_of_not_reachable_right hTR'.1 u v
        ((hTR'.2.1 u w).mpr huw) hnot_vw).trans
      (reachable_deleteEdge_of_not_reachable_left hTR'.1 u v
        ((hTR'.2.1 w v).mpr hwv_r) hnot_wu)
  have hreach' : ∀ x y : V, Reachable H' x y ↔ Reachable D x y := by
    intro x y
    refine ⟨fun h ↦ (hTR'.2.1 x y).mp (reachable_mono hle' h), fun h ↦ ?_⟩
    have hxy := reachable_iff.mp ((hTR'.2.1 x y).mpr h)
    clear h
    induction hxy with
    | refl => exact reachable_refl H' x
    | @tail a b _ hab ih =>
      refine ih.trans ?_
      by_cases hpair : a = u ∧ b = v
      · obtain ⟨rfl, rfl⟩ := hpair; exact hreach_uv
      · exact Reachable.single ((deleteEdge_adj H u v a b).mpr ⟨hab, hpair⟩)
  have hHle := hTR'.2.2 H' hle' hreach'
  have huv' : H'.Adj u v := hHle.symm ▸ huv
  exact ((deleteEdge_adj H u v u v).mp huv').2 ⟨rfl, rfl⟩

/-- **Erratum 3c** (Appendix Lemma "Unique transitive reduction"): on the countable acyclic digraph
`omegaPlusOneDigraph`, `minimalEdges omegaPlusOneDigraph` eliminates every arc `(some n, none)`,
breaks reachability from `some 0` to `none`, and `omegaPlusOneDigraph` admits no digraph transitive
reduction at all. -/
theorem erratum3c_app_omegaPlusOne_no_transitiveReduction :
    (∀ u v : Option ℕ, (minimalEdges omegaPlusOneDigraph).Adj u v →
      ∃ n : ℕ, u = some n ∧ v = some (n + 1)) ∧
      ¬ Reachable (minimalEdges omegaPlusOneDigraph) (some 0) none ∧
      ¬ ∃ H : Digraph (Option ℕ), IsDigraphTransitiveReduction omegaPlusOneDigraph H := by
  have hadj : ∀ u v : Option ℕ, (minimalEdges omegaPlusOneDigraph).Adj u v →
      ∃ n : ℕ, u = some n ∧ v = some (n + 1) := by
    intro u v huv
    rw [minimalEdges_adj, omegaPlusOneDigraph_adj] at huv
    rcases huv.1 with ⟨n, rfl, rfl | rfl⟩
    · exact ⟨n, rfl, rfl⟩
    · exfalso
      apply huv.2
      exact ⟨some (n + 1), by simp, by simp,
        Reachable.single ((omegaPlusOneDigraph_adj _ _).mpr ⟨n, rfl, Or.inl rfl⟩),
        Reachable.single ((omegaPlusOneDigraph_adj _ _).mpr ⟨n + 1, rfl, Or.inr rfl⟩)⟩
  have hnot_reach : ¬ Reachable (minimalEdges omegaPlusOneDigraph) (some 0) none := by
    intro h
    have hsome : ∀ v : Option ℕ,
        Reachable (minimalEdges omegaPlusOneDigraph) (some 0) v → ∃ k : ℕ, v = some k := by
      intro v hv
      rw [reachable_iff] at hv
      induction hv with
      | refl => exact ⟨0, rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨_, rfl⟩ := ih
        obtain ⟨k, _, rfl⟩ := hadj _ b hab
        exact ⟨k + 1, rfl⟩
    obtain ⟨k, hk⟩ := hsome none h
    cases hk
  refine ⟨hadj, hnot_reach, ?_⟩
  rintro ⟨H, hTR⟩
  have hle : H ≤ minimalEdges omegaPlusOneDigraph :=
    isDigraphTransitiveReduction_le_minimalEdges omegaPlusOneDigraph_isAcyclic hTR
  have h0_none : Reachable H (some 0) none :=
    ((isDigraphTransitiveReduction_iff.mp hTR).2.1 (some 0) none).mpr
      (Reachable.single ((omegaPlusOneDigraph_adj _ _).mpr ⟨0, rfl, Or.inr rfl⟩))
  exact hnot_reach (reachable_mono hle h0_none)

end Erratum3

/-! ### Erratum 4: Section 6 Corollary, Interval-Finiteness vs Unique Transitive Reduction -/

section Erratum4

/-- Countable height-2 diamond poset with bottom `bot`, infinitely many pairwise incomparable
middle atoms `mid n` (`n : ℕ`), and top `top`. -/
inductive HeightTwoDiamond : Type
  | bot
  | mid (n : ℕ)
  | top
  deriving DecidableEq, Repr

/-- Order relation `≤` on `HeightTwoDiamond`. -/
def HeightTwoDiamond.le : HeightTwoDiamond → HeightTwoDiamond → Prop
  | .bot, _ => True
  | _, .top => True
  | .mid m, .mid n => m = n
  | _, _ => False

/-- Strict order relation `<` on `HeightTwoDiamond`. -/
def HeightTwoDiamond.lt : HeightTwoDiamond → HeightTwoDiamond → Prop
  | .bot, .mid _ => True
  | .bot, .top => True
  | .mid _, .top => True
  | _, _ => False

instance instPartialOrderHeightTwoDiamond : PartialOrder HeightTwoDiamond where
  le := HeightTwoDiamond.le
  lt := HeightTwoDiamond.lt
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [HeightTwoDiamond.le]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [HeightTwoDiamond.le]
  lt_iff_le_not_ge a b := by
    cases a <;> cases b <;> simp [HeightTwoDiamond.le, HeightTwoDiamond.lt, eq_comm]

instance instCountableHeightTwoDiamond : Countable HeightTwoDiamond := by
  let f : HeightTwoDiamond → Option (Option ℕ)
    | .bot => none
    | .top => some none
    | .mid n => some (some n)
  exact Function.Injective.countable (f := f) fun a b h ↦ by
    cases a <;> cases b <;> simp_all [f]

/-- Characterization of `≤` on `HeightTwoDiamond`. -/
@[simp, grind =]
lemma heightTwoDiamond_le_iff (a b : HeightTwoDiamond) :
    a ≤ b ↔ HeightTwoDiamond.le a b :=
  Iff.rfl

/-- Characterization of `<` on `HeightTwoDiamond`. -/
@[simp, grind =]
lemma heightTwoDiamond_lt_iff (a b : HeightTwoDiamond) :
    a < b ↔ HeightTwoDiamond.lt a b :=
  Iff.rfl

/-- Exact characterization of the cover relation `CovBy` on `HeightTwoDiamond`: `bot` is covered
by every `mid n`, and every `mid n` is covered by `top`. -/
theorem heightTwoDiamond_covBy_iff (a b : HeightTwoDiamond) :
    a ⋖ b ↔ (a = .bot ∧ ∃ n : ℕ, b = .mid n) ∨ (∃ n : ℕ, a = .mid n ∧ b = .top) := by
  rw [CovBy]
  cases a <;> cases b
  · simp [HeightTwoDiamond.lt]
  · rename_i n
    refine ⟨fun _ ↦ Or.inl ⟨rfl, n, rfl⟩, fun _ ↦ ⟨trivial, fun c hbc hc ↦ ?_⟩⟩
    cases c <;> simp_all [HeightTwoDiamond.lt]
  · refine ⟨fun h ↦ absurd (h.2 ((heightTwoDiamond_lt_iff .bot (.mid 0)).mpr trivial)
      ((heightTwoDiamond_lt_iff (.mid 0) .top).mpr trivial)) id, ?_⟩
    rintro (⟨_, _, h⟩ | ⟨_, h, _⟩) <;> cases h
  · simp [HeightTwoDiamond.lt]
  · simp [HeightTwoDiamond.lt]
  · rename_i n
    refine ⟨fun _ ↦ Or.inr ⟨n, rfl, rfl⟩, fun _ ↦ ⟨trivial, fun c hac hct ↦ ?_⟩⟩
    cases c <;> simp_all [HeightTwoDiamond.lt]
  · simp [HeightTwoDiamond.lt]
  · simp [HeightTwoDiamond.lt]
  · simp [HeightTwoDiamond.lt]

/-- **Erratum 4a** (Sec 6 Corollary): `HeightTwoDiamond` is countable and `(· ⋖ ·)` is the unique
transitive reduction of `(· < ·)`. -/
theorem erratum4a_sec6_heightTwoDiamond_countable_unique_TR :
    Countable HeightTwoDiamond ∧
      IsTransitiveReduction (· < · : HeightTwoDiamond → HeightTwoDiamond → Prop) (· ⋖ ·) ∧
      ∀ F : HeightTwoDiamond → HeightTwoDiamond → Prop,
        IsTransitiveReduction (· < ·) F → F = (· ⋖ ·) := by
  have htr : TransGen (· ⋖ · : HeightTwoDiamond → HeightTwoDiamond → Prop) = (· < ·) := by
    ext a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · induction h with
      | single hcov => exact hcov.lt
      | tail _ hbc ih => exact ih.trans hbc.lt
    · cases a <;> cases b <;> simp only [heightTwoDiamond_lt_iff, HeightTwoDiamond.lt] at h
      · exact TransGen.single ((heightTwoDiamond_covBy_iff _ _).mpr (Or.inl ⟨rfl, _, rfl⟩))
      · exact (TransGen.single ((heightTwoDiamond_covBy_iff .bot (.mid 0)).mpr
            (Or.inl ⟨rfl, 0, rfl⟩))).trans
          (TransGen.single ((heightTwoDiamond_covBy_iff (.mid 0) .top).mpr
            (Or.inr ⟨0, rfl, rfl⟩)))
      · exact TransGen.single ((heightTwoDiamond_covBy_iff _ _).mpr (Or.inr ⟨_, rfl, rfl⟩))
  have hTR :
      IsTransitiveReduction (· < · : HeightTwoDiamond → HeightTwoDiamond → Prop) (· ⋖ ·) :=
    isTransitiveReduction_iff_covBy_and_transGen.mpr ⟨rfl, htr⟩
  exact ⟨inferInstance, hTR, fun F hF ↦ eq_covBy_of_isTransitiveReduction hF⟩

/-- **Erratum 4b** (Sec 6 Corollary): despite having a unique transitive reduction,
`HeightTwoDiamond` fails interval-finiteness since `[bot, top]` is infinite. -/
theorem erratum4b_sec6_heightTwoDiamond_not_intervalFinite :
    ¬ IsIntervalFinite HeightTwoDiamond ∧
      (Set.Icc HeightTwoDiamond.bot HeightTwoDiamond.top).Infinite := by
  have hinf : (Set.Icc HeightTwoDiamond.bot HeightTwoDiamond.top).Infinite := by
    intro hfin
    have hnat : Finite ℕ :=
      @Finite.of_injective ℕ (Set.Icc HeightTwoDiamond.bot HeightTwoDiamond.top) hfin.to_subtype
        (fun n ↦ ⟨.mid n, trivial, trivial⟩) fun m n h ↦ by
          injection h with hm
          injection hm
    exact not_finite ℕ
  refine ⟨fun h ↦ hinf ((isIntervalFinite_iff HeightTwoDiamond).mp h .bot .top trivial), hinf⟩

end Erratum4

/-! ### Erratum 8: Section 5.2 & Appendix Proposition, Candidate Reduction on Cyclic Graphs -/

section Erratum8

private lemma cycleDigraph_three_symRel_iff (u v : Fin 3) :
    symRel (cycleDigraph 3) u v ↔ u = v := by
  constructor
  · intro h
    rw [symRel_iff] at h
    induction h with
    | rel a b hab =>
      rw [symGen_iff] at hab
      rcases hab with rfl | ⟨h₁, h₂⟩
      · rfl
      · rw [cycleDigraph_adj] at h₁ h₂
        fin_cases a <;> fin_cases b <;> simp_all
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact symRel_refl (cycleDigraph 3) u

/-- Decidability of adjacency in `cycleDigraph n`. -/
scoped instance instDecidableRelCycleDigraph (n : ℕ) : DecidableRel (cycleDigraph n).Adj :=
  fun u v ↦ decidable_of_iff (v.val = (u.val + 1) % n) (cycleDigraph_adj n u v).symm

/-- Finiteness of `SymQuot (cycleDigraph 3)`. -/
noncomputable scoped instance instFintypeSymQuotCycle3 :
    Fintype (SymQuot (cycleDigraph 3)) :=
  @Fintype.ofFinite _
    (Finite.of_surjective (SymQuot.mk (cycleDigraph 3)) (SymQuot.mk_surjective (cycleDigraph 3)))

/-- Classical decidable equality on `SymQuot (cycleDigraph 3)`. -/
noncomputable scoped instance instDecidableEqSymQuotCycle3 :
    DecidableEq (SymQuot (cycleDigraph 3)) :=
  fun _ _ ↦ Classical.propDecidable _

/-- Classical decidability of adjacency on `SymQuot.toDigraph (cycleDigraph 3)`. -/
noncomputable scoped instance instDecidableRelSymQuotToDigraphCycle3 :
    DecidableRel (SymQuot.toDigraph (cycleDigraph 3)).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- **Erratum 8** (Appendix Prop "Algorithm correctness for recursively presented graphs"):
without acyclicity, `finiteCandidateReduction (cycleDigraph 3)` deletes every edge and equals
`⊥`, failing both reachability preservation and `IsDigraphTransitiveReduction`. -/
theorem erratum8_app_finiteCandidateReduction_cycleDigraph_three_eq_bot :
    finiteCandidateReduction (cycleDigraph 3) = ⊥ ∧
      ¬ (∀ u v : Fin 3,
        Reachable (finiteCandidateReduction (cycleDigraph 3)) u v ↔
          Reachable (cycleDigraph 3) u v) ∧
      ¬ IsDigraphTransitiveReduction (cycleDigraph 3)
        (finiteCandidateReduction (cycleDigraph 3)) := by
  have hbot : finiteCandidateReduction (cycleDigraph 3) = ⊥ := by
    rw [finiteCandidateReduction_eq_minimalEdges]
    ext u v
    rw [minimalEdges_adj]
    simp only [Digraph.bot_adj, iff_false, not_and, not_not]
    intro huv
    fin_cases u <;> fin_cases v
    · simp at huv
    · exact ⟨2, by decide, by decide, cycleDigraph_reachable 0 2, cycleDigraph_reachable 2 1⟩
    · simp at huv
    · simp at huv
    · simp at huv
    · exact ⟨0, by decide, by decide, cycleDigraph_reachable 1 0, cycleDigraph_reachable 0 2⟩
    · exact ⟨1, by decide, by decide, cycleDigraph_reachable 2 1, cycleDigraph_reachable 1 0⟩
    · simp at huv
    · simp at huv
  have hnot_reach : ¬ (∀ u v : Fin 3,
      Reachable (finiteCandidateReduction (cycleDigraph 3)) u v ↔
        Reachable (cycleDigraph 3) u v) := by
    intro h
    have h01 : Reachable (⊥ : Digraph (Fin 3)) 0 1 :=
      hbot ▸ (h 0 1).mpr (cycleDigraph_reachable 0 1)
    rw [reachable_iff] at h01
    rcases ReflTransGen.cases_head h01 with h01' | ⟨w, hw, -⟩
    · exact absurd h01' (by decide)
    · simp at hw
  have hnot_tr : ¬ IsDigraphTransitiveReduction (cycleDigraph 3)
      (finiteCandidateReduction (cycleDigraph 3)) := by
    intro htr
    exact hnot_reach (isDigraphTransitiveReduction_iff.mp htr).2.1
  exact ⟨hbot, hnot_reach, hnot_tr⟩

/-- **Erratum 8b** (Sec 5.2 Proposition "Verifiability and termination under finiteness"):
even when the symmetric quotient `SymQuot D` is finite, without `SymQuot.IsAcyclic D` the
quotient candidate `finiteCandidateReduction (SymQuot.toDigraph D)` deletes every arc on
`cycleDigraph 3` and equals `⊥`, failing reachability preservation and transitive reduction. -/
theorem erratum8b_sec5_finiteCandidateReduction_symQuot_cycleDigraph_three_eq_bot :
    Finite (SymQuot (cycleDigraph 3)) ∧
      Nontrivial (SymQuot (cycleDigraph 3)) ∧
      finiteCandidateReduction (SymQuot.toDigraph (cycleDigraph 3)) = ⊥ ∧
      ¬ (∀ x y : SymQuot (cycleDigraph 3),
        Reachable (finiteCandidateReduction (SymQuot.toDigraph (cycleDigraph 3))) x y ↔
          Reachable (SymQuot.toDigraph (cycleDigraph 3)) x y) ∧
      ¬ IsDigraphTransitiveReduction (SymQuot.toDigraph (cycleDigraph 3))
        (finiteCandidateReduction (SymQuot.toDigraph (cycleDigraph 3))) := by
  have hbot : finiteCandidateReduction (SymQuot.toDigraph (cycleDigraph 3)) = ⊥ := by
    rw [finiteCandidateReduction_eq_minimalEdges]
    ext x y
    rw [minimalEdges_adj]
    simp only [Digraph.bot_adj, iff_false, not_and, not_not]
    intro hxy
    obtain ⟨u, rfl⟩ := SymQuot.exists_rep x
    obtain ⟨v, rfl⟩ := SymQuot.exists_rep y
    rw [SymQuot.toDigraph_adj, SymQuot.strictRel_mk_iff, cycleDigraph_three_symRel_iff] at hxy
    have hw : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
      fin_cases u <;> fin_cases v
      · exact absurd rfl hxy.2
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact absurd rfl hxy.2
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact absurd rfl hxy.2
    obtain ⟨w, hwu, hwv⟩ := hw
    refine ⟨SymQuot.mk (cycleDigraph 3) w, ?_, ?_, ?_, ?_⟩
    · intro h; rw [SymQuot.mk_eq_mk_iff, cycleDigraph_three_symRel_iff] at h; exact hwu h
    · intro h; rw [SymQuot.mk_eq_mk_iff, cycleDigraph_three_symRel_iff] at h; exact hwv h
    · refine Reachable.single (SymQuot.toDigraph_adj.mpr (SymQuot.strictRel_mk_iff.mpr
        ⟨cycleDigraph_reachable u w, ?_⟩))
      rw [cycleDigraph_three_symRel_iff]; exact hwu.symm
    · refine Reachable.single (SymQuot.toDigraph_adj.mpr (SymQuot.strictRel_mk_iff.mpr
        ⟨cycleDigraph_reachable w v, ?_⟩))
      rw [cycleDigraph_three_symRel_iff]; exact hwv
  have h01_ne : SymQuot.mk (cycleDigraph 3) 0 ≠ SymQuot.mk (cycleDigraph 3) 1 := by
    intro h
    rw [SymQuot.mk_eq_mk_iff, cycleDigraph_three_symRel_iff] at h
    exact absurd h (by decide)
  have hnot_reach : ¬ (∀ x y : SymQuot (cycleDigraph 3),
      Reachable (finiteCandidateReduction (SymQuot.toDigraph (cycleDigraph 3))) x y ↔
        Reachable (SymQuot.toDigraph (cycleDigraph 3)) x y) := by
    intro h
    have h01_adj : (SymQuot.toDigraph (cycleDigraph 3)).Adj
        (SymQuot.mk (cycleDigraph 3) 0) (SymQuot.mk (cycleDigraph 3) 1) := by
      rw [SymQuot.toDigraph_adj, SymQuot.strictRel_mk_iff, cycleDigraph_three_symRel_iff]
      exact ⟨cycleDigraph_reachable 0 1, by decide⟩
    have hbot01 : Reachable (⊥ : Digraph (SymQuot (cycleDigraph 3)))
        (SymQuot.mk (cycleDigraph 3) 0) (SymQuot.mk (cycleDigraph 3) 1) :=
      hbot ▸ (h _ _).mpr (Reachable.single h01_adj)
    rw [reachable_iff] at hbot01
    rcases ReflTransGen.cases_head hbot01 with heq | ⟨w, hw, -⟩
    · exact h01_ne heq
    · simp at hw
  have hnot_tr : ¬ IsDigraphTransitiveReduction (SymQuot.toDigraph (cycleDigraph 3))
      (finiteCandidateReduction (SymQuot.toDigraph (cycleDigraph 3))) := fun htr ↦
    hnot_reach (isDigraphTransitiveReduction_iff.mp htr).2.1
  exact ⟨inferInstance, ⟨⟨_, _, h01_ne⟩⟩, hbot, hnot_reach, hnot_tr⟩

end Erratum8

end Papers.arxiv_2606_26582
