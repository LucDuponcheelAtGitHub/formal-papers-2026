module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Finite Borel asymptotic
   dimension of bounded-to-one commutative monoid actions", arXiv:2609.17177,
   https://arxiv.org/abs/2609.17177. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17177.LatticeRule
public import Papers.arxiv_2609_17177.SchreierMetric

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Pattern Compression and Local-Freeness Witness

This module formalizes Section 6, Part 2 (`lem:compression` and `cor:local`) of Ruijun Wang,
*Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*
(`arXiv:2609.17177`):

1. **Greedy graph coloring and partial coloring extension**:
   `exists_proper_coloring_of_degree_lt` (transfinite greedy coloring for graphs of uniformly
   bounded degree $< q$) and `exists_extend_proper_coloring_box` (extending a proper coloring of
   $H_R \upharpoonright C_V$ to all of $\mathbb{Z}^r$ when $q \ge (4R + 1)^r$).
2. **Finite-pattern compression (`lem_compression`, Lemma 6.2)**:
   for a submonoid $P \subseteq \mathbb{Z}^r$ ($r \ge 1$) generating $\mathbb{Z}^r$ as a group,
   a bounded-to-one action $P \curvearrowright X$, and any finite $F \subseteq P$, constructs finite
   sets $K, L \subseteq P$ and a map $\lambda : X \to L$ such that
   $|\{m + \lambda(m +ᵥ x) : m \in F\}| \le 3^r$ whenever $p \mapsto p +ᵥ x$ is injective on $K$.
3. **Local-freeness witness (`cor_local`, Corollary 6.4)**:
   at every scale $s \ge 1$, produces a finite injectivity window $K \subseteq P$, a uniform
   displacement bound $B \in \mathbb{N}$, and a map $f : X \to X$ with $d_X(y, f(y)) \le B$
   everywhere and $|f(B_X(x, s))| \le 3^r$ whenever $p \mapsto p +ᵥ x$ is injective on $K$.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2609_17177

open scoped ENNReal

section GreedyColoringAndTranslates

private lemma exists_proper_coloring_extend_of_wellFounded {V : Type*} (G : SimpleGraph V) (q : ℕ)
    (r : V → V → Prop) (hrwf : WellFounded r)
    (hr_tri : ∀ {u v : V}, G.Adj u v → r u v ∨ r v u)
    (S : Set V) (c₀ : V → Fin q)
    (hc₀ : ∀ {u v : V}, u ∈ S → v ∈ S → G.Adj u v → c₀ u ≠ c₀ v)
    (hS_pre : ∀ {u v : V}, G.Adj u v → u ∈ S → v ∉ S → r u v)
    (hdeg : ∀ v : V, v ∉ S → (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard < q) :
    ∃ c : V → Fin q,
      (∀ {u v : V}, G.Adj u v → c u ≠ c v) ∧ (∀ v : V, v ∈ S → c v = c₀ v) := by
  classical
  have hchoice : ∀ (v : V) (hv : v ∉ S) (ih : ∀ u : V, r u v → Fin q),
      ∃ col : Fin q, col ∉
        (((hdeg v hv).1.toFinset.filter (fun u ↦ r u v)).attach.image
          fun ⟨u, hu⟩ ↦ ih u (Finset.mem_filter.mp hu).2) := by
    intro v hv ih
    let N : Finset V := (hdeg v hv).1.toFinset
    let predN : Finset V := N.filter (fun u ↦ r u v)
    let used : Finset (Fin q) :=
      predN.attach.image fun ⟨u, hu⟩ ↦ ih u (Finset.mem_filter.mp hu).2
    have hcard_lt : used.card < (Finset.univ : Finset (Fin q)).card := by
      have hncard : N.card = (G.neighborSet v).ncard := by
        rw [← Set.ncard_coe_finset, (hdeg v hv).1.coe_toFinset]
      calc used.card ≤ predN.attach.card := Finset.card_image_le
        _ = predN.card := Finset.card_attach
        _ ≤ N.card := Finset.card_filter_le _ _
        _ = (G.neighborSet v).ncard := hncard
        _ < q := (hdeg v hv).2
        _ = (Finset.univ : Finset (Fin q)).card := by simp
    obtain ⟨col, _, hnotmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨col, hnotmem⟩
  let step : ∀ (v : V), (∀ u : V, r u v → Fin q) → Fin q := fun v ih ↦
    if hv : v ∈ S then c₀ v else Classical.choose (hchoice v hv ih)
  let c : V → Fin q := WellFounded.fix hrwf step
  have hc_mem : ∀ {v : V} (hv : v ∈ S), c v = c₀ v := by
    intro v hv
    dsimp [c]
    rw [WellFounded.fix_eq]
    simp [step, hv]
  have hc_notMem : ∀ {v : V} (hv : v ∉ S) {u : V}, G.Adj u v → r u v → c u ≠ c v := by
    intro v hv u hadj huv heq
    have hc_eq : c v = Classical.choose (hchoice v hv fun w _ ↦ c w) := by
      dsimp [c]
      rw [WellFounded.fix_eq]
      simp [step, hv]
    have hnotmem := Classical.choose_spec (hchoice v hv fun w _ ↦ c w)
    apply hnotmem
    rw [← hc_eq, ← heq]
    have hu_mem_N : u ∈ (hdeg v hv).1.toFinset := by
      rw [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet]
      exact hadj.symm
    have hu_pred : u ∈ (hdeg v hv).1.toFinset.filter (fun w ↦ r w v) :=
      Finset.mem_filter.mpr ⟨hu_mem_N, huv⟩
    exact Finset.mem_image.mpr ⟨⟨u, hu_pred⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨c, ?_, fun v hv ↦ hc_mem hv⟩
  intro u v hadj
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [hc_mem hu, hc_mem hv]
    exact hc₀ hu hv hadj
  · exact hc_notMem hv hadj (hS_pre hadj hu hv)
  · exact (hc_notMem hu hadj.symm (hS_pre hadj.symm hv hu)).symm
  · rcases hr_tri hadj with huv | hvu
    · exact hc_notMem hv hadj huv
    · exact (hc_notMem hu hadj.symm hvu).symm

/-- **Greedy coloring for graphs of uniformly bounded degree**: if every vertex of a simple graph
`G` has fewer than `q` neighbors (specifically, finite neighborhood of cardinality at most `d < q`),
then `G` admits a proper `q`-coloring `c : V → Fin q`. -/
theorem exists_proper_coloring_of_degree_lt {V : Type*} (G : SimpleGraph V) {d q : ℕ}
    (hdq : d < q) (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ d) :
    ∃ c : V → Fin q, ∀ {u v : V}, G.Adj u v → c u ≠ c v := by
  have hcol0 : Fin q := ⟨0, Nat.zero_lt_of_lt hdq⟩
  obtain ⟨c, hproper, _⟩ := exists_proper_coloring_extend_of_wellFounded G q WellOrderingRel
    (inferInstance : WellFounded WellOrderingRel)
    (fun hadj ↦ by
      rcases trichotomous_of WellOrderingRel _ _ with huv | heq | hvu
      · exact Or.inl huv
      · exact False.elim (G.loopless.irrefl _ (heq ▸ hadj))
      · exact Or.inr hvu)
    (∅ : Set V) (fun _ ↦ hcol0)
    (fun hu _ _ ↦ False.elim hu)
    (fun _ hu _ ↦ False.elim hu)
    (fun v _ ↦ ⟨(hdeg v).1, lt_of_le_of_lt (hdeg v).2 hdq⟩)
  exact ⟨c, hproper⟩

/-- **Partial coloring extension on $\mathbb{Z}^r$**: for $r, R \in \mathbb{N}$ and
$q \ge (4R + 1)^r$, any proper $q$-coloring $c_0 : C_V \to \mathrm{Fin}\,q$ of the induced subgraph
$H_R \upharpoonright C_V$ extends to a proper $q$-coloring $c : \mathbb{Z}^r \to \mathrm{Fin}\,q$
of $H_R$ on all of $\mathbb{Z}^r$. -/
theorem exists_extend_proper_coloring_box {r R q : ℕ}
    (hq : (4 * R + 1) ^ r ≤ q) (V : ℕ) (c₀ : boxFinset r V → Fin q)
    (hc₀ : ∀ {g h : boxFinset r V}, (latticeCloseGraph r R).Adj g.1 h.1 → c₀ g ≠ c₀ h) :
    ∃ c : (Fin r → ℤ) → Fin q,
      (∀ {g h : Fin r → ℤ}, (latticeCloseGraph r R).Adj g h → c g ≠ c h) ∧
        ∀ g : boxFinset r V, c g.1 = c₀ g := by
  have hpow_pos : 1 ≤ (4 * R + 1) ^ r := Nat.one_le_pow r (4 * R + 1) (by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le (by omega) hq
  let key : (Fin r → ℤ) → Bool × (Fin r → ℤ) := fun x ↦ (decide (x ∉ boxFinset r V), x)
  let rBox : (Fin r → ℤ) → (Fin r → ℤ) → Prop :=
    InvImage (Prod.Lex (· < ·) WellOrderingRel) key
  have hrwf : WellFounded rBox :=
    InvImage.wf key (WellFounded.prod_lex wellFounded_lt
      (inferInstance : WellFounded WellOrderingRel))
  let c₀Ext : (Fin r → ℤ) → Fin q := fun x ↦
    if hx : x ∈ boxFinset r V then c₀ ⟨x, hx⟩ else ⟨0, hq_pos⟩
  obtain ⟨c, hproper, hext⟩ := exists_proper_coloring_extend_of_wellFounded
    (latticeCloseGraph r R) q rBox hrwf
    (by
      intro u v hadj
      by_cases hu : u ∈ boxFinset r V <;> by_cases hv : v ∈ boxFinset r V
      · rcases trichotomous_of WellOrderingRel u v with huv | heq | hvu
        · refine Or.inl ?_
          change Prod.Lex (· < ·) WellOrderingRel (decide (u ∉ _), u) (decide (v ∉ _), v)
          simp only [hu, hv, not_true_eq_false, decide_false]
          exact Prod.Lex.right false huv
        · exact False.elim ((latticeCloseGraph r R).loopless.irrefl _ (heq ▸ hadj))
        · refine Or.inr ?_
          change Prod.Lex (· < ·) WellOrderingRel (decide (v ∉ _), v) (decide (u ∉ _), u)
          simp only [hu, hv, not_true_eq_false, decide_false]
          exact Prod.Lex.right false hvu
      · exact Or.inl (Prod.Lex.left _ _ (by simp [hu, hv]))
      · exact Or.inr (Prod.Lex.left _ _ (by simp [hu, hv]))
      · rcases trichotomous_of WellOrderingRel u v with huv | heq | hvu
        · refine Or.inl ?_
          change Prod.Lex (· < ·) WellOrderingRel (decide (u ∉ _), u) (decide (v ∉ _), v)
          simp only [hu, hv, not_false_eq_true, decide_true]
          exact Prod.Lex.right true huv
        · exact False.elim ((latticeCloseGraph r R).loopless.irrefl _ (heq ▸ hadj))
        · refine Or.inr ?_
          change Prod.Lex (· < ·) WellOrderingRel (decide (v ∉ _), v) (decide (u ∉ _), u)
          simp only [hu, hv, not_false_eq_true, decide_true]
          exact Prod.Lex.right true hvu)
    (boxFinset r V : Set (Fin r → ℤ)) c₀Ext
    (by
      intro u v hu hv hadj
      simp only [Finset.mem_coe] at hu hv
      simp only [c₀Ext, hu, hv, ↓reduceDIte]
      exact hc₀ hadj)
    (by
      intro u v _ hu hv
      simp only [Finset.mem_coe] at hu hv
      exact Prod.Lex.left _ _ (by simp [hu, hv]))
    (by
      intro v _
      refine ⟨finite_neighborSet_latticeCloseGraph r R v, ?_⟩
      have hle := ncard_neighborSet_latticeCloseGraph_le (R := R) v
      omega)
  refine ⟨c, hproper, fun g ↦ ?_⟩
  rw [hext g.1 (Finset.mem_coe.mpr g.2)]
  simp only [c₀Ext, g.2, ↓reduceDIte]

/-- **Positive translates of finite sets (`lem:translate`)**: if an additive submonoid
$P \subseteq \mathbb{Z}^r$ generates $\mathbb{Z}^r$ as a group, then every finite subset
$F \subseteq \mathbb{Z}^r$ can be translated into $P$ by some $b \in P$. -/
private lemma exists_add_finset_subset_of_closure_eq_top {r : ℕ}
    {P : AddSubmonoid (Fin r → ℤ)} (hP : AddSubgroup.closure (P : Set (Fin r → ℤ)) = ⊤)
    (F : Finset (Fin r → ℤ)) :
    ∃ b ∈ P, ∀ f ∈ F, b + f ∈ P := by
  have hdiff : ∀ f : Fin r → ℤ, ∃ a ∈ P, ∃ c ∈ P, f = a - c := by
    intro f
    have hf : f ∈ AddSubgroup.closure (P : Set (Fin r → ℤ)) := hP ▸ trivial
    induction hf using AddSubgroup.closure_induction with
    | mem p hp =>
      exact ⟨p, hp, 0, P.zero_mem, (sub_zero p).symm⟩
    | zero =>
      exact ⟨0, P.zero_mem, 0, P.zero_mem, (sub_zero 0).symm⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨ax, hax, cx, hcx, rfl⟩ := ihx
      obtain ⟨ay, hay, cy, hcy, rfl⟩ := ihy
      exact ⟨ax + ay, P.add_mem hax hay, cx + cy, P.add_mem hcx hcy, by abel⟩
    | neg x _ ihx =>
      obtain ⟨ax, hax, cx, hcx, rfl⟩ := ihx
      exact ⟨cx, hcx, ax, hax, by abel⟩
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨0, P.zero_mem, by simp⟩
  | @insert f F' hfNotMem ih =>
    obtain ⟨b', hb'P, hb'F'⟩ := ih
    obtain ⟨af, haf, cf, hcf, rfl⟩ := hdiff f
    refine ⟨b' + cf, P.add_mem hb'P hcf, fun g hg ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · have heq : (b' + cf) + (af - cf) = b' + af := by abel
      rw [heq]
      exact P.add_mem hb'P haf
    · have heq : (b' + cf) + g = cf + (b' + g) := by abel
      rw [heq]
      exact P.add_mem hcf (hb'F' g hg')

end GreedyColoringAndTranslates

section FinitePatternCompression

/-- **Finite-pattern compression** (`lem:compression`, Equation `(eq:compression)`):
let $P \subseteq \mathbb{Z}^r$ generate $\mathbb{Z}^r$ as a group and let
$P \curvearrowright X$ be a bounded-to-one action. For every finite set $F \subseteq P$, there exist
finite sets $K, L \subseteq P$ and a function $\lambda : X \to L$ such that for every $x \in X$,
if $p \mapsto p +ᵥ x$ is injective on $K$, then $|\{m + \lambda(m +ᵥ x) : m \in F\}| \le 3^r$. -/
theorem lem_compression {r : ℕ} {P : AddSubmonoid (Fin r → ℤ)}
    (hP : AddSubgroup.closure (P : Set (Fin r → ℤ)) = ⊤)
    {X : Type*} [AddAction P X] (hAct : IsBoundedToOneAction P X) (F : Finset P) :
    ∃ (K L : Finset P) (lam : X → L),
      ∀ x : X, Set.InjOn (fun p : P ↦ p +ᵥ x) (K : Set P) →
        (F.image (fun m : P ↦ m + (lam (m +ᵥ x) : P))).card ≤ 3 ^ r := by
  classical
  let R : ℕ := 1 + F.sup (fun m : P ↦ Descriptive.intVecSupNorm m.1)
  have hR : 1 ≤ R := by omega
  have hFR : ∀ m ∈ F, m.1 ∈ boxFinset r R := by
    intro m hm
    rw [mem_boxFinset_iff]
    have hsup : Descriptive.intVecSupNorm m.1 ≤
        F.sup (fun n : P ↦ Descriptive.intVecSupNorm n.1) :=
      Finset.le_sup (f := fun n : P ↦ Descriptive.intVecSupNorm n.1) hm
    omega
  obtain ⟨a, haP, haBox⟩ := exists_add_finset_subset_of_closure_eq_top hP (boxFinset r (2 * R))
  let aP : P := ⟨a, haP⟩
  let B₂ : Finset (Fin r → ℤ) := (boxFinset r (2 * R)).erase 0
  let avP : ∀ (v : Fin r → ℤ), v ∈ B₂ → P := fun v hv ↦
    ⟨a + v, haBox v (Finset.mem_of_mem_erase hv)⟩
  let auxGraph : SimpleGraph X :=
    { Adj := fun x y ↦ x ≠ y ∧ ∃ (z : X) (v : Fin r → ℤ) (hv : v ∈ B₂),
        (aP +ᵥ z = x ∧ avP v hv +ᵥ z = y) ∨ (aP +ᵥ z = y ∧ avP v hv +ᵥ z = x)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hv ↦ hv.imp fun _ hhv ↦
        ⟨hhv.1, hhv.2.symm⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  obtain ⟨ka, hka⟩ := hAct aP
  let kv : ∀ (v : Fin r → ℤ), v ∈ B₂ → ℕ := fun v hv ↦ Classical.choose (hAct (avP v hv))
  have hkv : ∀ (v : Fin r → ℤ) (hv : v ∈ B₂),
      Function.IsBoundedToOne (kv v hv) (fun w : X ↦ avP v hv +ᵥ w) := fun v hv ↦
    Classical.choose_spec (hAct (avP v hv))
  let degBound : ℕ := ∑ v ∈ B₂.attach, (ka + kv v.1 v.2)
  have hdeg :
      ∀ x : X, (auxGraph.neighborSet x).Finite ∧ (auxGraph.neighborSet x).ncard ≤ degBound := by
    intro x
    rw [← Set.encard_le_coe_iff_finite_ncard_le]
    let E : B₂ → Set X := fun v ↦
      ((fun w : X ↦ avP v.1 v.2 +ᵥ w) '' ((fun w : X ↦ aP +ᵥ w) ⁻¹' {x})) ∪
        ((fun w : X ↦ aP +ᵥ w) '' ((fun w : X ↦ avP v.1 v.2 +ᵥ w) ⁻¹' {x}))
    have hsub : auxGraph.neighborSet x ⊆ ⋃ v ∈ B₂.attach, E v := by
      intro y hy
      rw [SimpleGraph.mem_neighborSet] at hy
      obtain ⟨_, z, v, hv, hdir⟩ := hy
      refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Set.mem_iUnion.mpr ⟨Finset.mem_attach _ _, ?_⟩⟩
      rcases hdir with ⟨hxz, hyz⟩ | ⟨hyz, hxz⟩
      · exact Or.inl ⟨z, hxz, hyz⟩
      · exact Or.inr ⟨z, hxz, hyz⟩
    have hE_card : ∀ v : B₂, (E v).encard ≤ ((ka + kv v.1 v.2 : ℕ) : ℕ∞) := by
      intro v
      have h1 : ((fun w : X ↦ avP v.1 v.2 +ᵥ w) '' ((fun w : X ↦ aP +ᵥ w) ⁻¹' {x})).encard ≤
          (ka : ℕ∞) :=
        (Set.encard_image_le _ _).trans (hka x)
      have h2 : ((fun w : X ↦ aP +ᵥ w) '' ((fun w : X ↦ avP v.1 v.2 +ᵥ w) ⁻¹' {x})).encard ≤
          (kv v.1 v.2 : ℕ∞) :=
        (Set.encard_image_le _ _).trans (hkv v.1 v.2 x)
      calc (E v).encard
          ≤ ((fun w : X ↦ avP v.1 v.2 +ᵥ w) '' ((fun w : X ↦ aP +ᵥ w) ⁻¹' {x})).encard +
              ((fun w : X ↦ aP +ᵥ w) '' ((fun w : X ↦ avP v.1 v.2 +ᵥ w) ⁻¹' {x})).encard :=
            Set.encard_union_le _ _
        _ ≤ (ka : ℕ∞) + (kv v.1 v.2 : ℕ∞) := add_le_add h1 h2
        _ = ((ka + kv v.1 v.2 : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
    have hunion : (⋃ v ∈ B₂.attach, E v).encard ≤ (degBound : ℕ∞) := by
      have hsum : ∀ (T : Finset B₂),
          (⋃ v ∈ T, E v).encard ≤ ((∑ v ∈ T, (ka + kv v.1 v.2) : ℕ) : ℕ∞) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert v T' hvNotMem ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hvNotMem, Nat.cast_add]
          exact (Set.encard_union_le _ _).trans (add_le_add (hE_card v) ih)
      exact hsum B₂.attach
    exact (Set.encard_mono hsub).trans hunion
  let q : ℕ := max (degBound + 1) ((4 * R + 1) ^ r)
  have hdeg_lt : degBound < q := lt_of_lt_of_le (Nat.lt_succ_self degBound) (le_max_left _ _)
  have hq_ge : (4 * R + 1) ^ r ≤ q := le_max_right _ _
  obtain ⟨c, hc⟩ := exists_proper_coloring_of_degree_lt auxGraph hdeg_lt hdeg
  let W : ℕ := 2 * R * (q + 1)
  let V : ℕ := R + W
  obtain ⟨b, hbP, hbWindow⟩ :=
    exists_add_finset_subset_of_closure_eq_top hP ((boxFinset r V).image (fun g ↦ g - a))
  have hbSub : ∀ g ∈ boxFinset r V, b + (g - a) ∈ P := fun g hg ↦
    hbWindow (g - a) (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
  have hbAddV : ∀ g ∈ boxFinset r V, b + g ∈ P := by
    intro g hg
    have heq : b + g = a + (b + (g - a)) := by abel
    rw [heq]
    exact P.add_mem haP (hbSub g hg)
  have hpow_pos : 1 ≤ (4 * R + 1) ^ r := Nat.one_le_pow r (4 * R + 1) (by omega)
  have h2R_le_W : 2 * R ≤ W := by
    dsimp [W]
    nlinarith
  have h2R_le_V : 2 * R ≤ V := by omega
  have hW_le_V : W ≤ V := by omega
  have hbAdd2R : ∀ g ∈ boxFinset r (2 * R), b + g ∈ P := fun g hg ↦
    hbAddV g (boxFinset_mono h2R_le_V hg)
  have hbAddW : ∀ g ∈ boxFinset r W, b + g ∈ P := fun g hg ↦
    hbAddV g (boxFinset_mono hW_le_V hg)
  let K : Finset P := (boxFinset r V).attach.image fun ⟨g, hg⟩ ↦ ⟨b + g, hbAddV g hg⟩
  let L : Finset P := (boxFinset r (2 * R)).attach.image fun ⟨g, hg⟩ ↦ ⟨b + g, hbAdd2R g hg⟩
  let lam : X → L := fun y ↦
    let disp : boxFinset r (2 * R) :=
      latticeWindowRule r R q (fun v : boxFinset r W ↦ c ((⟨b + v.1, hbAddW v.1 v.2⟩ : P) +ᵥ y))
    ⟨⟨b + disp.1, hbAdd2R disp.1 disp.2⟩,
      Finset.mem_image.mpr ⟨⟨disp.1, disp.2⟩, Finset.mem_attach _ _, rfl⟩⟩
  refine ⟨K, L, lam, fun x hinj ↦ ?_⟩
  let c₀ : boxFinset r V → Fin q := fun g ↦ c ((⟨b + g.1, hbAddV g.1 g.2⟩ : P) +ᵥ x)
  have hc₀ : ∀ {g h : boxFinset r V}, (latticeCloseGraph r R).Adj g.1 h.1 → c₀ g ≠ c₀ h := by
    intro g h hadj
    have hv_mem : h.1 - g.1 ∈ B₂ := (latticeCloseGraph_adj_iff_sub_mem).mp hadj
    let zP : P := ⟨b + (g.1 - a), hbSub g.1 g.2⟩
    let pg : P := ⟨b + g.1, hbAddV g.1 g.2⟩
    let ph : P := ⟨b + h.1, hbAddV h.1 h.2⟩
    have hpgK : pg ∈ K := Finset.mem_image.mpr ⟨g, Finset.mem_attach _ _, rfl⟩
    have hphK : ph ∈ K := Finset.mem_image.mpr ⟨h, Finset.mem_attach _ _, rfl⟩
    have hneP : pg ≠ ph := by
      intro heq
      have hval : b + g.1 = b + h.1 := congrArg Subtype.val heq
      exact hadj.1 (add_left_cancel hval)
    have hneX : pg +ᵥ x ≠ ph +ᵥ x := fun heq ↦ hneP (hinj hpgK hphK heq)
    have h1 : aP + zP = pg := Subtype.ext (by dsimp [aP, zP, pg]; abel)
    have h2 : avP (h.1 - g.1) hv_mem + zP = ph :=
      Subtype.ext (by dsimp [avP, zP, ph]; abel)
    have hadjX : auxGraph.Adj (pg +ᵥ x) (ph +ᵥ x) := by
      refine ⟨hneX, zP +ᵥ x, h.1 - g.1, hv_mem, Or.inl ⟨?_, ?_⟩⟩
      · rw [← add_vadd, h1]
      · rw [← add_vadd, h2]
    exact hc hadjX
  obtain ⟨ctilde, hctilde, hctilde_ext⟩ :=
    exists_extend_proper_coloring_box hq_ge V c₀ hc₀
  have hshift_eq : ∀ m ∈ F,
      (m + (lam (m +ᵥ x) : P)).1 = b + latticeWindowShift r R q ctilde m.1 := by
    intro m hm
    have hmR : m.1 ∈ boxFinset r R := hFR m hm
    have hwin_eq :
        (fun v : boxFinset r W ↦ c ((⟨b + v.1, hbAddW v.1 v.2⟩ : P) +ᵥ (m +ᵥ x))) =
          (fun v : boxFinset r W ↦ ctilde (m.1 + v.1)) := by
      funext v
      have hmvV : m.1 + v.1 ∈ boxFinset r V := add_mem_boxFinset hmR v.2
      have hp_eq : (⟨b + v.1, hbAddW v.1 v.2⟩ : P) + m = ⟨b + (m.1 + v.1), hbAddV _ hmvV⟩ := by
        apply Subtype.ext
        change (b + v.1) + m.1 = b + (m.1 + v.1)
        abel
      rw [← add_vadd, hp_eq, hctilde_ext ⟨m.1 + v.1, hmvV⟩]
    dsimp [lam]
    rw [latticeWindowShift_def, hwin_eq]
    change m.1 + (b + _) = b + (m.1 + _)
    abel
  let imgP : Finset P := F.image (fun m : P ↦ m + (lam (m +ᵥ x) : P))
  let imgBox : Finset (Fin r → ℤ) :=
    Finset.univ.image (fun g : boxFinset r R ↦ latticeWindowShift r R q ctilde g.1)
  have hsub_val : imgP.image Subtype.val ⊆ imgBox.image (fun u ↦ b + u) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    rw [hshift_eq m hm]
    refine Finset.mem_image.mpr ⟨latticeWindowShift r R q ctilde m.1, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨m.1, hFR m hm⟩, Finset.mem_univ _, rfl⟩
  calc imgP.card
      = (imgP.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (imgBox.image (fun u ↦ b + u)).card := Finset.card_le_card hsub_val
    _ ≤ imgBox.card := Finset.card_image_le
    _ ≤ 3 ^ r := lem_lattice_rule hctilde

end FinitePatternCompression

section LocalFreenessWitness

private lemma exists_list_of_wordLength_le_nat {M : Type*} [AddCommMonoid M] {S : Finset M}
    {p : M} {s : ℕ} (hp : wordLength S p ≤ (s : ℕ∞)) :
    ∃ l : List M, (∀ u ∈ l, u ∈ S) ∧ l.sum = p ∧ l.length ≤ s := by
  have hne_top : wordLength S p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hp (ENat.natCast_lt_top s))
  let L : Set ℕ∞ :=
    {n : ℕ∞ | ∃ l : List M, (∀ u ∈ l, u ∈ S) ∧ l.sum = p ∧ (l.length : ℕ∞) = n}
  have hne : L.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : wordLength S p = ⊤ := by
      change sInf L = ⊤
      rw [hemp, sInf_empty]
    exact hne_top htop
  obtain ⟨l, hlS, hlsum, hllen⟩ := csInf_mem hne
  refine ⟨l, hlS, hlsum, ?_⟩
  rw [← Nat.cast_le (α := ℕ∞), hllen]
  exact hp

private lemma exists_add_eq_length_nsmul_sum {M : Type*} [AddCommMonoid M] (S : Finset M)
    (l : List M) (hl : ∀ u ∈ l, u ∈ S) :
    ∃ b' : M, l.sum + b' = l.length • (∑ u ∈ S, u) := by
  classical
  induction l with
  | nil =>
    exact ⟨0, by simp⟩
  | cons u tl ih =>
    have hu : u ∈ S := hl u (List.mem_cons_self ..)
    have htl : ∀ w ∈ tl, w ∈ S := fun w hw ↦ hl w (List.mem_cons_of_mem u hw)
    obtain ⟨tl', htl'⟩ := ih htl
    refine ⟨(∑ w ∈ S.erase u, w) + tl', ?_⟩
    have hu_sum : u + ∑ w ∈ S.erase u, w = ∑ w ∈ S, w := Finset.add_sum_erase S id hu
    calc (u :: tl).sum + ((∑ w ∈ S.erase u, w) + tl')
        = (u + ∑ w ∈ S.erase u, w) + (tl.sum + tl') := by
          rw [List.sum_cons]
          ac_rfl
      _ = (∑ w ∈ S, w) + tl.length • (∑ w ∈ S, w) := by rw [hu_sum, htl']
      _ = (tl.length + 1) • (∑ w ∈ S, w) := by rw [succ_nsmul, add_comm]
      _ = (u :: tl).length • (∑ w ∈ S, w) := by simp

private lemma exists_add_eq_nsmul_sum_of_wordLength_le {M : Type*} [AddCommMonoid M]
    (S : Finset M) {b : M} {s : ℕ} (hb : wordLength S b ≤ (s : ℕ∞)) :
    ∃ b' : M, b + b' = s • (∑ u ∈ S, u) := by
  obtain ⟨l, hlS, rfl, hlen⟩ := exists_list_of_wordLength_le_nat hb
  obtain ⟨b', hb'⟩ := exists_add_eq_length_nsmul_sum S l hlS
  refine ⟨b' + (s - l.length) • (∑ u ∈ S, u), ?_⟩
  calc l.sum + (b' + (s - l.length) • (∑ u ∈ S, u))
      = (l.sum + b') + (s - l.length) • (∑ u ∈ S, u) := (add_assoc _ _ _).symm
    _ = l.length • (∑ u ∈ S, u) + (s - l.length) • (∑ u ∈ S, u) := by rw [hb']
    _ = (l.length + (s - l.length)) • (∑ u ∈ S, u) := (add_nsmul _ _ _).symm
    _ = s • (∑ u ∈ S, u) := by rw [Nat.add_sub_of_le hlen]

private lemma list_sum_eq_fin_sum {M : Type*} [AddCommMonoid M] (l : List M) :
    (∑ i : Fin l.length, l[i]) = l.sum := by
  induction l with
  | nil => simp
  | cons u tl _ =>
    simp [Fin.sum_univ_succ]

/-- **Local-freeness witness** (`cor:local`, Equations `(eq:displacement)` and
`(eq:local-multiplicity)`): let $P \subseteq \mathbb{Z}^r$ be finitely generated by $S$ and
generate $\mathbb{Z}^r$ as a group, and let $P \curvearrowright X$ be bounded-to-one. For every
scale $s \in \mathbb{N}$, there exist a finite set $K \subseteq P$, a bound $B \in \mathbb{N}$,
and a function $f : X \to X$ with $d_X(y, f(y)) \le B$ for all $y \in X$ and
$|f(B_X(x, s))| \le 3^r$ whenever $p \mapsto p +ᵥ x$ is injective on $K$. -/
theorem cor_local {r : ℕ} {P : AddSubmonoid (Fin r → ℤ)}
    (hP : AddSubgroup.closure (P : Set (Fin r → ℤ)) = ⊤)
    (S : Finset P) (hS : AddSubmonoid.closure (S : Set P) = ⊤)
    {X : Type*} [AddAction P X] (hAct : IsBoundedToOneAction P X)
    (s : ℕ) :
    ∃ (K : Finset P) (B : ℕ) (f : X → X),
      (∀ y : X, (schreierGraph S X).edist y (f y) ≤ (B : ℕ∞)) ∧
      (∀ x : X, Set.InjOn (fun p : P ↦ p +ᵥ x) (K : Set P) →
        (f '' {y : X | (schreierGraph S X).edist x y ≤ (s : ℕ∞)}).encard ≤ (3 ^ r : ℕ∞)) := by
  classical
  let h : P := ∑ u ∈ S, u
  let ballP : Finset P :=
    (Finset.univ : Finset (Σ k : Fin (s + 1), (Fin k → S))).image
      fun ⟨k, w⟩ ↦ ∑ i : Fin k, (w i).1
  have hmem_ballP : ∀ p : P, wordLength S p ≤ (s : ℕ∞) → p ∈ ballP := by
    intro p hp
    obtain ⟨l, hlS, hlsum, hlen⟩ := exists_list_of_wordLength_le_nat hp
    let k : Fin (s + 1) := ⟨l.length, Nat.lt_succ_of_le hlen⟩
    let w : Fin k → S := fun i ↦ ⟨l[i.1], hlS l[i.1] (List.getElem_mem i.2)⟩
    refine Finset.mem_image.mpr ⟨⟨k, w⟩, Finset.mem_univ _, ?_⟩
    dsimp [k, w]
    exact (list_sum_eq_fin_sum l).trans hlsum
  let F : Finset P :=
    (ballP ×ˢ ballP).biUnion fun ab ↦
      if hex : ∃ b' : P, ab.2 + b' = s • h then {ab.1 + Classical.choose hex} else ∅
  have hmem_F : ∀ {a b b' : P},
      wordLength S a + wordLength S b ≤ (s : ℕ∞) → b + b' = s • h → a + b' ∈ F := by
    intro a b b' hlen hb'
    have ha_ball : a ∈ ballP := hmem_ballP a (le_trans le_self_add hlen)
    have hb_ball : b ∈ ballP := hmem_ballP b (le_trans le_add_self hlen)
    have hex : ∃ c : P, b + c = s • h := ⟨b', hb'⟩
    have hchoose : Classical.choose hex = b' := by
      have hspec : b + Classical.choose hex = s • h := Classical.choose_spec hex
      have hval : (b + Classical.choose hex).1 = (b + b').1 :=
        congrArg Subtype.val (hspec.trans hb'.symm)
      exact Subtype.ext (add_left_cancel hval)
    refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha_ball, hb_ball⟩, ?_⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton, hchoose]
  obtain ⟨K, L, lam, hcomp⟩ := lem_compression hP hAct F
  let f : X → X := fun y ↦ (lam ((s • h) +ᵥ y) : P) +ᵥ ((s • h) +ᵥ y)
  let B : ℕ := finWordLength S (s • h) + L.sup (fun l : P ↦ finWordLength S l)
  refine ⟨K, B, f, ?_, ?_⟩
  · intro y
    have hsh_mem : s • h ∈ AddSubmonoid.closure (S : Set P) := hS ▸ trivial
    have hlam_mem : (lam ((s • h) +ᵥ y) : P) ∈ AddSubmonoid.closure (S : Set P) := hS ▸ trivial
    have hsup : (finWordLength S (lam ((s • h) +ᵥ y) : P) : ℕ∞) ≤
        ((L.sup (fun l : P ↦ finWordLength S l) : ℕ) : ℕ∞) :=
      Nat.cast_le.mpr (Finset.le_sup (f := fun l : P ↦ finWordLength S l)
        (lam ((s • h) +ᵥ y)).2)
    calc (schreierGraph S X).edist y (f y)
        ≤ (schreierGraph S X).edist y ((s • h) +ᵥ y) +
            (schreierGraph S X).edist ((s • h) +ᵥ y) (f y) := SimpleGraph.edist_triangle
      _ ≤ wordLength S (s • h) + wordLength S (lam ((s • h) +ᵥ y) : P) :=
          add_le_add (schreierGraph_edist_vadd_le_wordLength S (s • h) y)
            (schreierGraph_edist_vadd_le_wordLength S (lam ((s • h) +ᵥ y) : P) ((s • h) +ᵥ y))
      _ = (finWordLength S (s • h) : ℕ∞) +
            (finWordLength S (lam ((s • h) +ᵥ y) : P) : ℕ∞) := by
          rw [coe_finWordLength_of_mem_closure hsh_mem, coe_finWordLength_of_mem_closure hlam_mem]
      _ ≤ (finWordLength S (s • h) : ℕ∞) +
            ((L.sup (fun l : P ↦ finWordLength S l) : ℕ) : ℕ∞) := add_le_add le_rfl hsup
      _ = (B : ℕ∞) := (Nat.cast_add _ _).symm
  · intro x hinj
    let imgP : Finset P := F.image (fun m : P ↦ m + (lam (m +ᵥ x) : P))
    have hsub : f '' {y : X | (schreierGraph S X).edist x y ≤ (s : ℕ∞)} ⊆
        (fun p : P ↦ p +ᵥ x) '' (imgP : Set P) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Set.mem_ofPred_eq, schreierGraph_edist_eq_iInf_wordLength] at hy
      let T : Set ℕ∞ :=
        {n : ℕ∞ | ∃ a b : P, a +ᵥ x = b +ᵥ y ∧ wordLength S a + wordLength S b = n}
      have hT_ne : T.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have htop : sInf T = ⊤ := by rw [hemp, sInf_empty]
        change sInf T ≤ (s : ℕ∞) at hy
        rw [htop] at hy
        exact not_lt_of_ge hy (ENat.natCast_lt_top s)
      obtain ⟨a, b, hab, hlen_eq⟩ := csInf_mem hT_ne
      have hlen : wordLength S a + wordLength S b ≤ (s : ℕ∞) := by
        rw [hlen_eq]
        exact hy
      obtain ⟨b', hb'⟩ := exists_add_eq_nsmul_sum_of_wordLength_le S (le_trans le_add_self hlen)
      let m : P := a + b'
      have hmF : m ∈ F := hmem_F hlen hb'
      have hmx : m +ᵥ x = (s • h) +ᵥ y := by
        calc (a + b') +ᵥ x = (b' + a) +ᵥ x := by rw [add_comm]
          _ = b' +ᵥ (a +ᵥ x) := add_vadd b' a x
          _ = b' +ᵥ (b +ᵥ y) := by rw [hab]
          _ = (b' + b) +ᵥ y := (add_vadd b' b y).symm
          _ = (b + b') +ᵥ y := by rw [add_comm]
          _ = (s • h) +ᵥ y := by rw [hb']
      refine ⟨m + (lam (m +ᵥ x) : P), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hmF), ?_⟩
      dsimp only [f]
      rw [← hmx, ← add_vadd, add_comm (lam (m +ᵥ x) : P) m]
    calc (f '' {y : X | (schreierGraph S X).edist x y ≤ (s : ℕ∞)}).encard
        ≤ ((fun p : P ↦ p +ᵥ x) '' (imgP : Set P)).encard := Set.encard_mono hsub
      _ ≤ (imgP : Set P).encard := Set.encard_image_le _ _
      _ = (imgP.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard imgP
      _ ≤ ((3 ^ r : ℕ) : ℕ∞) := Nat.cast_le.mpr (hcomp x hinj)
      _ = (3 ^ r : ℕ∞) := by norm_cast

end LocalFreenessWitness

end Papers.arxiv_2609_17177
