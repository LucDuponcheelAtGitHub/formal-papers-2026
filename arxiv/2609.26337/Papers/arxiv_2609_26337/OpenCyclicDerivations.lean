module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_26337.ProofTheory.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Open Cyclic Derivations, Bud Grafting, and Alpha-Equivalence in $\mathrm{SC}_{\mathrm{FO(ID)}}$

This module develops open cyclic derivations (`CycDerivableFrom`) with unassigned premise buds in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$, proves closure under bud grafting
(`CycDerivableFrom.trans`) and concrete rule applications (`RuleApp.isCycProvable_of_premises`),
and establishes finite bud-free derivability (`PureFOProves`) for capture-avoiding
$\alpha$-equivalence (`AlphaEquiv`) and polarized induction-hypothesis replacement.

## Main declarations

- `Papers.arxiv_2609_26337.CycDerivableFrom`: Existence of a finite cyclic derivation of a
  conclusion sequent from a set of allowed bud sequents whose internal infinite branches satisfy
  the global trace condition.
- `Papers.arxiv_2609_26337.CycDerivableFrom.trans`: Grafting of open cyclic derivations at all
  unassigned buds while preserving the global trace condition.
- `Papers.arxiv_2609_26337.RuleApp.isCycProvable_of_premises`: Preservation of cyclic
  provability across every concrete rule application.
- `Papers.arxiv_2609_26337.PureFOProves`, `Papers.arxiv_2609_26337.AlphaEquiv`: Finite
  bud-free $\mathrm{SC}_{\mathrm{FO}}$-derivability and syntactic $\alpha$-equivalence.
- `Papers.arxiv_2609_26337.alphaEquiv_substIH_simulSubst`,
  `Papers.arxiv_2609_26337.AlphaEquiv.substIH`,
  `Papers.arxiv_2609_26337.AlphaEquiv.pureFOProves`: Compatibility of $\alpha$-equivalence with
  simultaneous substitution, polarized induction-hypothesis replacement, and cut-free
  $\mathrm{SC}_{\mathrm{FO}}$-derivations.

## Source correspondence

- `relation-finitary-cyclic.tex`: Section 8, Lemma 8.1, Theorem 8.2.
- `app-relation.tex`: Appendix E.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Open Cyclic Derivations With Unassigned Premise Buds -/

/-- A cyclic derivation of a sequent `S` with unassigned buds restricted to `B` consists of a
finite rooted tree derivation `D` together with a partial repeat function `rep` assigning non-bud
companions to internal buds, such that all unassigned buds have labels in `B` and every infinite
branch in the induced graph has an infinitely progressing trace. -/
def CycDerivableFrom (B : Set FOIDSequent) (S : FOIDSequent) : Prop :=
  ∃ (Node : Type) (_ : Fintype Node) (_ : DecidableEq Node)
    (D : InfDerivation Node) (depth : Node → ℕ) (rep : Node → Option Node),
    D.label D.root = S ∧
    depth D.root = 0 ∧
    (∀ {n m : Node}, D.edge n m → depth m = depth n + 1) ∧
    (∀ n : Node, n ≠ D.root → ∃! p : Node, D.edge p n) ∧
    (∀ b c : Node, rep b = some c → D.IsBud b ∧ ¬ D.IsBud c ∧ D.label c = D.label b) ∧
    (∀ b : Node, D.IsBud b → rep b = none → D.label b ∈ B) ∧
    ∀ π : ℕ → Node, π 0 = D.root →
      (∀ i : ℕ, D.edge ((rep (π i)).getD (π i)) (π (i + 1))) →
      ∃ (k : ℕ) (τ : ℕ → FOFormula),
        (∀ i : ℕ, D.IsEdgeTrace ((rep (π (k + i))).getD (π (k + i))) (π (k + i + 1))
          (τ i) (τ (i + 1))) ∧
        (∀ m : ℕ, ∃ i ≥ m,
          D.IsEdgeProgress ((rep (π (k + i))).getD (π (k + i))) (π (k + i + 1))
            (τ i) (τ (i + 1)))

/-- Derivability from the empty set of unassigned buds coincides with cyclic provability. -/
@[simp]
theorem cycDerivableFrom_empty_iff (S : FOIDSequent) :
    CycDerivableFrom ∅ S ↔ S.IsCycProvable := by
  constructor
  · rintro ⟨Node, hFin, hDec, D, depth, rep, hroot, hd0, hdedge, huniq, hrep, hbudB, htr⟩
    let rFun : Node → Node := fun n ↦ (rep n).getD n
    have hrnotbud : ∀ b : Node, D.IsBud b → ¬ D.IsBud (rFun b) := fun b hb ↦ by
      cases hrb : rep b with
      | none => exact False.elim (hbudB b hb hrb)
      | some c => simpa [rFun, hrb] using (hrep b c hrb).2.1
    have hrcomp : ∀ b : Node, D.IsBud b → D.label (rFun b) = D.label b := fun b hb ↦ by
      cases hrb : rep b with
      | none => exact False.elim (hbudB b hb hrb)
      | some c => simpa [rFun, hrb] using (hrep b c hrb).2.2
    let P : CycPreProof Node :=
      ⟨D, depth, hd0, hdedge, huniq, rFun, hrnotbud, hrcomp⟩
    have hsrc : ∀ n : Node,
        (if D.ruleApp n = none then rFun n else n) = (rep n).getD n := fun n ↦ by
      by_cases hn : D.ruleApp n = none
      · simp [hn, rFun]
      · cases hrn : rep n with
        | none => simp [hn]
        | some c => exact False.elim (hn (D.rule_eq_none_iff n |>.mp (hrep n c hrn).1))
    have hruleApp_eq : ∀ n : Node, P.toGraph.ruleApp n = D.ruleApp ((rep n).getD n) := fun n ↦ by
      change (if D.ruleApp n = none then D.ruleApp (rFun n) else D.ruleApp n) = _
      by_cases hn : D.ruleApp n = none
      · simp [hn, rFun]
      · cases hrn : rep n with
        | none => simp [hn]
        | some c => exact False.elim (hn (D.rule_eq_none_iff n |>.mp (hrep n c hrn).1))
    refine ⟨Node, hFin, hDec, P, hroot, fun π ⟨hπ0, hπedge⟩ ↦ ?_⟩
    have hπedge' : ∀ i : ℕ, D.edge ((rep (π i)).getD (π i)) (π (i + 1)) := fun i ↦ by
      have hi := hπedge i
      change (D.edgeTag (if D.ruleApp (π i) = none then rFun (π i) else π i) (π (i + 1))).isSome
        at hi
      rwa [hsrc (π i)] at hi
    obtain ⟨k, τ, htr_s, hpr_s⟩ := htr π hπ0 hπedge'
    refine ⟨k, τ, fun i ↦ ?_, fun m ↦ ?_⟩
    · rcases htr_s i with ⟨app, tag, happ, htag, hs⟩
      refine ⟨app, tag, (hruleApp_eq (π (k + i))).trans happ, ?_, hs⟩
      change D.edgeTag (if D.ruleApp _ = none then _ else _) _ = some tag
      rwa [hsrc]
    · obtain ⟨i, him, app, tag, happ, htag, hs⟩ := hpr_s m
      refine ⟨i, him, app, tag, (hruleApp_eq (π (k + i))).trans happ, ?_, hs⟩
      change D.edgeTag (if D.ruleApp _ = none then _ else _) _ = some tag
      rwa [hsrc]
  · rintro ⟨Node, hFin, hDec, P, hroot, htr⟩
    let rep : Node → Option Node := fun n ↦
      if P.deriv.ruleApp n = none then some (P.repeatFun n) else none
    have hgetD : ∀ n : Node,
        (rep n).getD n = if P.deriv.ruleApp n = none then P.repeatFun n else n := fun n ↦ by
      by_cases hn : P.deriv.ruleApp n = none <;> simp [rep, hn]
    refine ⟨Node, hFin, hDec, P.deriv, P.depth, rep, hroot, P.depth_root,
      P.depth_edge, P.unique_parent, ?_, ?_, ?_⟩
    · intro b c hbc
      by_cases hb : P.deriv.ruleApp b = none
      · simp only [rep, hb, ↓reduceIte, Option.some.injEq] at hbc
        subst hbc
        have hb' : P.deriv.IsBud b := P.deriv.rule_eq_none_iff b |>.mpr hb
        exact ⟨hb', P.repeat_not_bud b hb', P.repeat_companion b hb'⟩
      · simp [rep, hb] at hbc
    · intro b hb hrb
      have hb' : P.deriv.ruleApp b = none := P.deriv.rule_eq_none_iff b |>.mp hb
      simp [rep, hb'] at hrb
    · intro π hπ0 hπedge
      have hbr : P.toGraph.IsInfBranch π := ⟨hπ0, fun i ↦ by
        change (P.deriv.edgeTag (if P.deriv.ruleApp (π i) = none then P.repeatFun (π i) else π i)
          (π (i + 1))).isSome
        rw [← hgetD (π i)]; exact hπedge i⟩
      obtain ⟨k, τ, htr_s, hpr_s⟩ := htr π hbr
      refine ⟨k, τ, fun i ↦ ?_, fun m ↦ ?_⟩
      · rcases htr_s i with ⟨app, tag, happ, htag, hs⟩
        refine ⟨app, tag, ?_, ?_, hs⟩
        · rw [hgetD]; by_cases hn : P.deriv.ruleApp (π (k + i)) = none <;>
            simpa [CycPreProof.toGraph, hn] using happ
        · rw [hgetD]; exact htag
      · obtain ⟨i, him, app, tag, happ, htag, hs⟩ := hpr_s m
        refine ⟨i, him, app, tag, ?_, ?_, hs⟩
        · rw [hgetD]; by_cases hn : P.deriv.ruleApp (π (k + i)) = none <;>
            simpa [CycPreProof.toGraph, hn] using happ
        · rw [hgetD]; exact htag

/-- Any sequent in `B` is trivially derivable from `B` as a single unassigned bud. -/
theorem CycDerivableFrom.self {B : Set FOIDSequent} {S : FOIDSequent} (hS : S ∈ B) :
    CycDerivableFrom B S := by
  let D : InfDerivation Unit :=
    { edgeTag := fun _ _ ↦ none
      root := ()
      label := fun _ ↦ S
      ruleApp := fun _ ↦ none
      valid_step := fun _ _ h ↦ by cases h
      bud_no_child := fun _ _ _ ↦ rfl }
  refine ⟨Unit, inferInstance, inferInstance, D, fun _ ↦ 0, fun _ ↦ none,
    rfl, rfl, ?_, ?_, ?_, fun _ _ _ ↦ hS, ?_⟩
  · intro _ _ h; simp [InfDerivation.edge, D] at h
  · intro n hn; exact False.elim (hn (Subsingleton.elim n ()))
  · intro _ _ h; cases h
  · intro _ _ hπ; have h0 := hπ 0; simp [InfDerivation.edge, D] at h0

/-- Monotonicity of `CycDerivableFrom` in the allowed bud set. -/
theorem CycDerivableFrom.mono {B₁ B₂ : Set FOIDSequent} {S : FOIDSequent}
    (hsub : B₁ ⊆ B₂) (h : CycDerivableFrom B₁ S) : CycDerivableFrom B₂ S := by
  obtain ⟨Node, hFin, hDec, D, depth, rep, hroot, hd0, hdedge, huniq, hrep, hbudB, htr⟩ := h
  exact ⟨Node, hFin, hDec, D, depth, rep, hroot, hd0, hdedge, huniq, hrep,
    fun b hb hrb ↦ hsub (hbudB b hb hrb), htr⟩

/-- A single concrete `RuleApp` derives its conclusion from its active premise sequents. -/
theorem CycDerivableFrom.of_ruleApp (app : RuleApp) :
    CycDerivableFrom { S' | ∃ tag, app.premSequent tag = some S' } app.conclusion := by
  let Child := { tag : PremTag // tag ∈ app.premTags }
  let Node := Option Child
  have hSome : ∀ c : Child, (app.premSequent c.1).isSome :=
    fun c ↦ app.premSequent_isSome_iff c.1 |>.mpr c.2
  let D : InfDerivation Node :=
    { edgeTag := fun n m ↦ match n, m with
        | none, some c => some c.1
        | _, _ => none
      root := none
      label := fun n ↦ match n with
        | none => app.conclusion
        | some c => (app.premSequent c.1).get (hSome c)
      ruleApp := fun n ↦ match n with
        | none => some app
        | some _ => none
      valid_step := by
        intro n app' happ'
        cases n with
        | none =>
          injection happ' with happ'; subst happ'
          refine ⟨rfl, ?_, ?_⟩
          · intro m tag htag
            cases m with
            | none => cases htag
            | some c =>
              injection htag with htag; subst htag
              exact Option.some_get (hSome c) |>.symm
          · intro tag S' hS'
            have hmem : tag ∈ app.premTags :=
              app.premSequent_isSome_iff tag |>.mp (hS' ▸ Option.isSome_some)
            exact ⟨some ⟨tag, hmem⟩, rfl⟩
        | some _ => cases happ'
      bud_no_child := by
        intro n hn m; cases n with | none => cases hn | some _ => rfl }
  refine ⟨Node, inferInstance, inferInstance, D,
    fun n ↦ match n with | none => 0 | some _ => 1,
    fun _ ↦ none, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m hm
    cases n with
    | none => cases m with | none => simp [InfDerivation.edge, D] at hm | some _ => rfl
    | some _ => simp [InfDerivation.edge, D] at hm
  · intro n hn
    cases n with
    | none => exact False.elim (hn rfl)
    | some c =>
      refine ⟨none, by simp [InfDerivation.edge, D], fun p hp ↦ ?_⟩
      cases p with | none => rfl | some _ => simp [InfDerivation.edge, D] at hp
  · intro _ _ h; cases h
  · intro b hb _
    cases b with
    | none => simp [InfDerivation.IsBud, InfDerivation.rule, D] at hb
    | some c => exact ⟨c.1, Option.some_get (hSome c) |>.symm⟩
  · intro π hπ0 hπedge
    have h1 := hπedge 0; rw [hπ0] at h1
    cases hπ1 : π 1 with
    | none => rw [hπ1] at h1; simp [InfDerivation.edge, D] at h1
    | some c =>
      have h2 := hπedge 1; rw [hπ1] at h2; simp [InfDerivation.edge, D] at h2

/-- Transitivity of `CycDerivableFrom` obtained by grafting open cyclic derivations at all
unassigned buds. -/
theorem CycDerivableFrom.trans {B C : Set FOIDSequent} {S : FOIDSequent}
    (hS : CycDerivableFrom B S) (hB : ∀ S' ∈ B, CycDerivableFrom C S') :
    CycDerivableFrom C S := by
  classical
  obtain ⟨N₀, hFin₀, hDec₀, D₀, depth₀, rep₀, hroot₀, hd0₀, hdedge₀, huniq₀,
    hrep₀, hbud₀, htr₀⟩ := hS
  let IsGraft (n₀ : N₀) : Prop := D₀.ruleApp n₀ = none ∧ rep₀ n₀ = none
  let U := { b : N₀ // IsGraft b }
  have hU_der : ∀ u : U, CycDerivableFrom C (D₀.label u.1) :=
    fun u ↦ hB (D₀.label u.1) (hbud₀ u.1 (D₀.rule_eq_none_iff u.1 |>.mpr u.2.1) u.2.2)
  choose Nu hFinu hDecu Du depthu repu hrootu hd0u hdedgeu huniqu hrepu hbudu htru using hU_der
  let SubNode (u : U) := { x : Nu u // x ≠ (Du u).root }
  have hFinSub : ∀ u : U, Fintype (SubNode u) := fun u ↦ by
    let _ := hFinu u; let _ := hDecu u; infer_instance
  let Node := N₀ ⊕ Sigma SubNode
  have hFinNode : Fintype Node := by
    let _ := hFin₀; let _ := hDec₀; let _ := hFinSub; infer_instance
  let embed (u : U) (x : Nu u) : Node :=
    if hx : x = (Du u).root then Sum.inl u.1 else Sum.inr ⟨u, ⟨x, hx⟩⟩
  have hembed_root : ∀ u : U, embed u (Du u).root = Sum.inl u.1 := fun u ↦ by simp [embed]
  have hembed_ne : ∀ (u : U) (x : Nu u) (hx : x ≠ (Du u).root),
      embed u x = Sum.inr ⟨u, ⟨x, hx⟩⟩ := fun u x hx ↦ by simp [embed, hx]
  have hembed_inj : ∀ u : U, Function.Injective (embed u) := fun u x y hxy ↦ by
    by_cases hx : x = (Du u).root <;> by_cases hy : y = (Du u).root
    · rw [hx, hy]
    · simp [embed, hx, hy] at hxy
    · simp [embed, hx, hy] at hxy
    · rw [hembed_ne u x hx, hembed_ne u y hy] at hxy
      injection hxy with hsig
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hsig).2)
  have hroot_no_in : ∀ (u : U) (p : Nu u), (Du u).edgeTag p (Du u).root = none := by
    intro u p
    by_contra hne
    have hp : (Du u).edge p (Du u).root := Option.isSome_iff_ne_none.mpr hne
    have hd := hdedgeu u hp; rw [hd0u u] at hd; omega
  let edgeTagN : Node → Node → Option PremTag := fun n m ↦
    match n with
    | Sum.inl n₀ =>
      if h : IsGraft n₀ then
        match m with
        | Sum.inl _ => none
        | Sum.inr ⟨u', y⟩ =>
          if hu : u' = ⟨n₀, h⟩ then (Du ⟨n₀, h⟩).edgeTag (Du ⟨n₀, h⟩).root (hu ▸ y.1) else none
      else
        match m with
        | Sum.inl m₀ => D₀.edgeTag n₀ m₀
        | Sum.inr _ => none
    | Sum.inr ⟨u, x⟩ =>
      match m with
      | Sum.inl _ => none
      | Sum.inr ⟨u', y⟩ =>
        if hu : u' = u then (Du u).edgeTag x.1 (hu ▸ y.1) else none
  let labelN : Node → FOIDSequent := fun n ↦
    match n with
    | Sum.inl n₀ => D₀.label n₀
    | Sum.inr ⟨u, x⟩ => (Du u).label x.1
  let ruleAppN : Node → Option RuleApp := fun n ↦
    match n with
    | Sum.inl n₀ =>
      if h : IsGraft n₀ then (Du ⟨n₀, h⟩).ruleApp (Du ⟨n₀, h⟩).root else D₀.ruleApp n₀
    | Sum.inr ⟨u, x⟩ => (Du u).ruleApp x.1
  have hlabel_embed : ∀ (u : U) (x : Nu u), labelN (embed u x) = (Du u).label x := fun u x ↦ by
    by_cases hx : x = (Du u).root
    · subst hx; simp [embed, labelN, hrootu u]
    · simp [embed, hx, labelN]
  have hruleApp_embed : ∀ (u : U) (x : Nu u),
      ruleAppN (embed u x) = (Du u).ruleApp x := fun ⟨u₀, hu₀⟩ x ↦ by
    by_cases hx : x = (Du ⟨u₀, hu₀⟩).root
    · subst hx; simp [embed, ruleAppN, hu₀]
    · simp [embed, hx, ruleAppN]
  have hedgeTag_embed : ∀ (u : U) (x y : Nu u),
      edgeTagN (embed u x) (embed u y) = (Du u).edgeTag x y := fun ⟨u₀, hu₀⟩ x y ↦ by
    by_cases hy : y = (Du ⟨u₀, hu₀⟩).root
    · subst hy
      rw [hembed_root, hroot_no_in]
      by_cases hx : x = (Du ⟨u₀, hu₀⟩).root <;> simp [embed, hx, edgeTagN, hu₀]
    · by_cases hx : x = (Du ⟨u₀, hu₀⟩).root
      · subst hx; simp [embed, hy, edgeTagN, hu₀]
      · simp [embed, hx, hy, edgeTagN]
  let DN : InfDerivation Node :=
    { edgeTag := edgeTagN
      root := Sum.inl D₀.root
      label := labelN
      ruleApp := ruleAppN
      valid_step := by
        intro n app happ
        cases n with
        | inl n₀ =>
          by_cases h : IsGraft n₀
          · let u : U := ⟨n₀, h⟩
            have happ' : (Du u).ruleApp (Du u).root = some app := by
              simpa [ruleAppN, h] using happ
            obtain ⟨hc, hp, hex⟩ := (Du u).valid_step (Du u).root app happ'
            refine ⟨hc.trans (hrootu u), ?_, ?_⟩
            · intro m tag htag
              cases m with
              | inl _ => simp [edgeTagN, h] at htag
              | inr uy =>
                rcases uy with ⟨u', y⟩
                simp only [edgeTagN, h, ↓reduceDIte] at htag
                split_ifs at htag with hu
                cases hu
                exact hp y.1 tag htag
            · intro tag S' hS'
              obtain ⟨y, hy⟩ := hex tag S' hS'
              refine ⟨embed u y, ?_⟩
              rw [← hembed_root u, hedgeTag_embed]; exact hy
          · have happ' : D₀.ruleApp n₀ = some app := by simpa [ruleAppN, h] using happ
            obtain ⟨hc, hp, hex⟩ := D₀.valid_step n₀ app happ'
            refine ⟨hc, ?_, ?_⟩
            · intro m tag htag
              cases m with
              | inl m₀ =>
                simp only [edgeTagN, h, ↓reduceDIte] at htag; exact hp m₀ tag htag
              | inr _ => simp [edgeTagN, h] at htag
            · intro tag S' hS'
              obtain ⟨m₀, hm₀⟩ := hex tag S' hS'
              exact ⟨Sum.inl m₀, by simpa [edgeTagN, h] using hm₀⟩
        | inr ux =>
          rcases ux with ⟨u, x⟩
          obtain ⟨hc, hp, hex⟩ := (Du u).valid_step x.1 app happ
          refine ⟨hc, ?_, ?_⟩
          · intro m tag htag
            cases m with
            | inl _ => simp [edgeTagN] at htag
            | inr uy =>
              rcases uy with ⟨u', y⟩
              simp only [edgeTagN] at htag
              split_ifs at htag with hu
              cases hu
              exact hp y.1 tag htag
          · intro tag S' hS'
            obtain ⟨y, hy⟩ := hex tag S' hS'
            refine ⟨embed u y, ?_⟩
            rw [← hembed_ne u x.1 x.2, hedgeTag_embed]; exact hy
      bud_no_child := by
        intro n hn m
        cases n with
        | inl n₀ =>
          by_cases h : IsGraft n₀
          · have hn' : (Du ⟨n₀, h⟩).ruleApp (Du ⟨n₀, h⟩).root = none := by
              simpa [ruleAppN, h] using hn
            cases m with
            | inl _ => simp [edgeTagN, h]
            | inr uy =>
              rcases uy with ⟨u', y⟩
              simp only [edgeTagN, h, ↓reduceDIte]
              split_ifs with hu
              · cases hu; exact (Du ⟨n₀, h⟩).bud_no_child _ hn' y.1
              · rfl
          · have hn' : D₀.ruleApp n₀ = none := by simpa [ruleAppN, h] using hn
            cases m with
            | inl m₀ => simpa [edgeTagN, h] using D₀.bud_no_child n₀ hn' m₀
            | inr _ => simp [edgeTagN, h]
        | inr ux =>
          rcases ux with ⟨u, x⟩
          cases m with
          | inl _ => rfl
          | inr uy =>
            rcases uy with ⟨u', y⟩
            simp only [edgeTagN]
            split_ifs with hu
            · cases hu; exact (Du u).bud_no_child x.1 hn y.1
            · rfl }
  let depthN : Node → ℕ := fun n ↦
    match n with
    | Sum.inl n₀ => depth₀ n₀
    | Sum.inr ⟨u, x⟩ => depth₀ u.1 + depthu u x.1
  let repN : Node → Option Node := fun n ↦
    match n with
    | Sum.inl n₀ =>
      if h : IsGraft n₀ then (repu ⟨n₀, h⟩ (Du ⟨n₀, h⟩).root).map (embed ⟨n₀, h⟩)
      else (rep₀ n₀).map Sum.inl
    | Sum.inr ⟨u, x⟩ => (repu u x.1).map (embed u)
  have hrepN_embed : ∀ (u : U) (x : Nu u),
      repN (embed u x) = (repu u x).map (embed u) := fun ⟨u₀, hu₀⟩ x ↦ by
    by_cases hx : x = (Du ⟨u₀, hu₀⟩).root
    · subst hx; simp [embed, repN, hu₀]
    · simp [embed, hx, repN]
  have hgetD_embed : ∀ (u : U) (x : Nu u),
      (repN (embed u x)).getD (embed u x) = embed u ((repu u x).getD x) := fun u x ↦ by
    rw [hrepN_embed]; cases repu u x <;> rfl
  refine ⟨Node, hFinNode, inferInstance, DN, depthN, repN, hroot₀, hd0₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m hnm
    cases n with
    | inl n₀ =>
      by_cases h : IsGraft n₀
      · cases m with
        | inl _ => simp [InfDerivation.edge, DN, edgeTagN, h] at hnm
        | inr uy =>
          rcases uy with ⟨u', y⟩
          simp only [InfDerivation.edge, DN, edgeTagN, h, ↓reduceDIte] at hnm
          split_ifs at hnm with hu
          · cases hu
            have hd := hdedgeu ⟨n₀, h⟩ hnm; rw [hd0u] at hd; simp [depthN]; omega
          · simp at hnm
      · cases m with
        | inl m₀ =>
          simp only [InfDerivation.edge, DN, edgeTagN, h, ↓reduceDIte] at hnm
          exact hdedge₀ hnm
        | inr _ => simp [InfDerivation.edge, DN, edgeTagN, h] at hnm
    | inr ux =>
      rcases ux with ⟨u, x⟩
      cases m with
      | inl _ => simp [InfDerivation.edge, DN, edgeTagN] at hnm
      | inr uy =>
        rcases uy with ⟨u', y⟩
        simp only [InfDerivation.edge, DN, edgeTagN] at hnm
        split_ifs at hnm with hu
        · cases hu; dsimp only [depthN]; rw [hdedgeu u hnm]; omega
        · simp at hnm
  · intro n hn
    cases n with
    | inl n₀ =>
      have hn₀ : n₀ ≠ D₀.root := fun h0 ↦ hn (congrArg Sum.inl h0)
      obtain ⟨p₀, hp₀, huniq_p₀⟩ := huniq₀ n₀ hn₀
      have hp₀_not : ¬ IsGraft p₀ := fun hc ↦
        D₀.bud_not_edge (D₀.rule_eq_none_iff p₀ |>.mpr hc.1) n₀ hp₀
      refine ⟨Sum.inl p₀, by simpa [InfDerivation.edge, DN, edgeTagN, hp₀_not] using hp₀, ?_⟩
      intro q hq
      cases q with
      | inl q₀ =>
        by_cases hq_u : IsGraft q₀
        · simp [InfDerivation.edge, DN, edgeTagN, hq_u] at hq
        · simp only [InfDerivation.edge, DN, edgeTagN, hq_u, ↓reduceDIte] at hq
          exact congrArg Sum.inl (huniq_p₀ q₀ hq)
      | inr _ => simp [InfDerivation.edge, DN, edgeTagN] at hq
    | inr ux =>
      rcases ux with ⟨u, x⟩
      obtain ⟨p, hp, huniq_p⟩ := huniqu u x.1 x.2
      have hpe : DN.edge (embed u p) (Sum.inr ⟨u, x⟩) := by
        rw [← hembed_ne u x.1 x.2]
        simpa [InfDerivation.edge, DN, hedgeTag_embed] using hp
      refine ⟨embed u p, hpe, fun q hq ↦ ?_⟩
      cases q with
      | inl q₀ =>
        by_cases hq_u : IsGraft q₀
        · simp only [InfDerivation.edge, DN, edgeTagN, hq_u, ↓reduceDIte] at hq
          split_ifs at hq with hu
          · cases hu
            have hp_eq : (Du ⟨q₀, hq_u⟩).root = p := huniq_p _ hq
            rw [← hp_eq, hembed_root]
          · simp at hq
        · simp [InfDerivation.edge, DN, edgeTagN, hq_u] at hq
      | inr uy =>
        rcases uy with ⟨u', y⟩
        simp only [InfDerivation.edge, DN, edgeTagN] at hq
        split_ifs at hq with hu
        · cases hu
          have hp_eq : y.1 = p := huniq_p y.1 hq
          subst hp_eq; exact (hembed_ne u y.1 y.2).symm
        · simp at hq
  · intro b c hbc
    cases b with
    | inl b₀ =>
      by_cases h : IsGraft b₀
      · let u : U := ⟨b₀, h⟩
        simp only [repN, h, ↓reduceDIte, Option.map_eq_some_iff] at hbc
        obtain ⟨c', hc', rfl⟩ := hbc
        obtain ⟨hb_r, hnb_c', hlbl_c'⟩ := hrepu u (Du u).root c' hc'
        refine ⟨?_, ?_, ?_⟩
        · simpa [InfDerivation.IsBud, InfDerivation.rule, DN, ruleAppN, h] using hb_r
        · simpa [InfDerivation.IsBud, InfDerivation.rule, DN, hruleApp_embed] using hnb_c'
        · simpa [DN, hlabel_embed, hrootu u] using hlbl_c'
      · simp only [repN, h, ↓reduceDIte, Option.map_eq_some_iff] at hbc
        obtain ⟨c₀, hc₀, rfl⟩ := hbc
        obtain ⟨hb_b₀, hnb_c₀, hlbl_c₀⟩ := hrep₀ b₀ c₀ hc₀
        have hc₀_not : ¬ IsGraft c₀ := fun hc ↦ hnb_c₀ (D₀.rule_eq_none_iff c₀ |>.mpr hc.1)
        refine ⟨?_, ?_, hlbl_c₀⟩
        · simpa [InfDerivation.IsBud, InfDerivation.rule, DN, ruleAppN, h] using hb_b₀
        · simpa [InfDerivation.IsBud, InfDerivation.rule, DN, ruleAppN, hc₀_not] using hnb_c₀
    | inr ux =>
      rcases ux with ⟨u, x⟩
      simp only [repN, Option.map_eq_some_iff] at hbc
      obtain ⟨c', hc', rfl⟩ := hbc
      obtain ⟨hb_x, hnb_c', hlbl_c'⟩ := hrepu u x.1 c' hc'
      refine ⟨hb_x, ?_, ?_⟩
      · simpa [InfDerivation.IsBud, InfDerivation.rule, DN, hruleApp_embed] using hnb_c'
      · simpa [DN, hlabel_embed] using hlbl_c'
  · intro b hb hrb
    cases b with
    | inl b₀ =>
      by_cases h : IsGraft b₀
      · let u : U := ⟨b₀, h⟩
        have hb' : (Du u).IsBud (Du u).root := by
          simpa [InfDerivation.IsBud, InfDerivation.rule, DN, ruleAppN, h] using hb
        have hrb' : repu u (Du u).root = none := by simpa [repN, h] using hrb
        simpa [DN, labelN, hrootu u] using hbudu u (Du u).root hb' hrb'
      · have hb' : D₀.ruleApp b₀ = none := by
          simpa [InfDerivation.IsBud, InfDerivation.rule, DN, ruleAppN, h] using hb
        have hrb' : rep₀ b₀ = none := by simpa [repN, h] using hrb
        exact False.elim (h ⟨hb', hrb'⟩)
    | inr ux =>
      rcases ux with ⟨u, x⟩
      have hrb' : repu u x.1 = none := by simpa [repN] using hrb
      exact hbudu u x.1 hb hrb'
  · intro π hπ0 hπedge
    have htrap : ∀ (u : U) (x : Nu u) (m : Node),
        DN.edge ((repN (embed u x)).getD (embed u x)) m →
        ∃ y : Nu u, m = embed u y ∧ (Du u).edge ((repu u x).getD x) y := by
      intro ⟨u₀, hu₀⟩ x m hm
      rw [hgetD_embed] at hm
      set src := (repu ⟨u₀, hu₀⟩ x).getD x
      cases m with
      | inl m₀ =>
        by_cases hsrc : src = (Du ⟨u₀, hu₀⟩).root <;>
          simp [InfDerivation.edge, DN, embed, hsrc, edgeTagN, hu₀] at hm
      | inr uy =>
        rcases uy with ⟨u', y⟩
        by_cases hsrc : src = (Du ⟨u₀, hu₀⟩).root
        · rw [hsrc, hembed_root] at hm
          simp only [InfDerivation.edge, DN, edgeTagN, hu₀, ↓reduceDIte] at hm
          split_ifs at hm with hu
          · cases hu
            exact ⟨y.1, (hembed_ne ⟨u₀, hu₀⟩ y.1 y.2).symm, by rwa [hsrc]⟩
          · simp at hm
        · rw [hembed_ne ⟨u₀, hu₀⟩ src hsrc] at hm
          simp only [InfDerivation.edge, DN, edgeTagN] at hm
          split_ifs at hm with hu
          · cases hu; exact ⟨y.1, (hembed_ne ⟨u₀, hu₀⟩ y.1 y.2).symm, hm⟩
          · simp at hm
    by_cases henter : ∃ (k₀ : ℕ) (u : U) (x₀ : Nu u), π k₀ = embed u x₀
    · obtain ⟨k₀, u, x₀, hk₀⟩ := henter
      let P_enter (k : ℕ) : Prop := ∃ x : Nu u, π k = embed u x
      have hP_ex : ∃ k, P_enter k := ⟨k₀, x₀, hk₀⟩
      let k₁ := Nat.find hP_ex
      have hk₁_spec : P_enter k₁ := Nat.find_spec hP_ex
      have hk₁_root : π k₁ = embed u (Du u).root := by
        by_cases hk₁_zero : k₁ = 0
        · obtain ⟨x₁, hx₁⟩ := hk₁_spec
          rw [hk₁_zero, hπ0] at hx₁
          by_cases hx₁_r : x₁ = (Du u).root
          · subst hx₁_r; rw [hk₁_zero, hπ0, hx₁]
          · rw [hembed_ne u x₁ hx₁_r] at hx₁; cases hx₁
        · have hk_prev : k₁ - 1 < k₁ := Nat.sub_lt (Nat.pos_of_ne_zero hk₁_zero) Nat.one_pos
          have hnot_prev : ¬ P_enter (k₁ - 1) := Nat.find_min hP_ex hk_prev
          have hedge_prev := hπedge (k₁ - 1)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₁_zero)] at hedge_prev
          obtain ⟨x₁, hx₁⟩ := hk₁_spec
          by_cases hx₁_r : x₁ = (Du u).root
          · subst hx₁_r; exact hx₁
          · rw [hembed_ne u x₁ hx₁_r] at hx₁
            rw [hx₁] at hedge_prev
            cases hprev : π (k₁ - 1) with
            | inl n₀ =>
              rw [hprev] at hedge_prev
              by_cases hn₀ : IsGraft n₀
              · let u' : U := ⟨n₀, hn₀⟩
                have hemb_n₀ : Sum.inl n₀ = embed u' (Du u').root := (hembed_root u').symm
                rw [hemb_n₀] at hedge_prev
                obtain ⟨y', hy'_eq, _⟩ := htrap u' (Du u').root _ hedge_prev
                by_cases hy'_r : y' = (Du u').root
                · rw [hy'_r, hembed_root] at hy'_eq; cases hy'_eq
                · rw [hembed_ne u' y' hy'_r] at hy'_eq
                  injection hy'_eq with hsig
                  have hu_eq : u' = u := (congrArg Sigma.fst hsig).symm
                  subst hu_eq
                  exact False.elim (hnot_prev ⟨(Du u').root, hprev.trans hemb_n₀⟩)
              · cases hrepn : rep₀ n₀ with
                | none =>
                  simp [repN, hn₀, hrepn, InfDerivation.edge, DN, edgeTagN] at hedge_prev
                | some c₀ =>
                  have hc₀_not : ¬ IsGraft c₀ :=
                    fun hc ↦ (hrep₀ n₀ c₀ hrepn).2.1 (D₀.rule_eq_none_iff c₀ |>.mpr hc.1)
                  simp [repN, hn₀, hrepn, InfDerivation.edge, DN, edgeTagN, hc₀_not] at hedge_prev
            | inr u'z =>
              rcases u'z with ⟨u', z⟩
              have hemb_z : Sum.inr ⟨u', z⟩ = embed u' z.1 := (hembed_ne u' z.1 z.2).symm
              rw [hprev, hemb_z] at hedge_prev
              obtain ⟨y', hy'_eq, _⟩ := htrap u' z.1 _ hedge_prev
              by_cases hy'_r : y' = (Du u').root
              · rw [hy'_r, hembed_root] at hy'_eq; cases hy'_eq
              · rw [hembed_ne u' y' hy'_r] at hy'_eq
                injection hy'_eq with hsig
                have hu_eq : u' = u := (congrArg Sigma.fst hsig).symm
                subst hu_eq
                exact False.elim (hnot_prev ⟨z.1, hprev.trans hemb_z⟩)
      have hstay : ∀ i : ℕ, ∃ x : Nu u, π (k₁ + i) = embed u x := by
        intro i; induction i with
        | zero => exact ⟨(Du u).root, hk₁_root⟩
        | succ i ih =>
          obtain ⟨x, hx⟩ := ih
          have hi := hπedge (k₁ + i); rw [hx] at hi
          obtain ⟨y, hy_eq, _⟩ := htrap u x (π (k₁ + i + 1)) hi
          exact ⟨y, hy_eq⟩
      choose πu hπu using hstay
      have hπu0 : πu 0 = (Du u).root := hembed_inj u ((hπu 0).symm.trans hk₁_root)
      have hπu_edge : ∀ i : ℕ, (Du u).edge ((repu u (πu i)).getD (πu i)) (πu (i + 1)) := by
        intro i
        have hi := hπedge (k₁ + i); rw [hπu i] at hi
        obtain ⟨y, hy_eq, hy_edge⟩ := htrap u (πu i) (π (k₁ + (i + 1))) hi
        rwa [hembed_inj u ((hπu (i + 1)).symm.trans hy_eq)]
      obtain ⟨ku, τ, htr_u, hpr_u⟩ := htru u πu hπu0 hπu_edge
      refine ⟨k₁ + ku, τ, fun i ↦ ?_, fun m ↦ ?_⟩
      · rcases htr_u i with ⟨app, tag, happ, htag, hs⟩
        have h1 : k₁ + ku + i = k₁ + (ku + i) := Nat.add_assoc k₁ ku i
        have h2 : k₁ + (ku + i) + 1 = k₁ + (ku + i + 1) := by omega
        rw [h1, h2, hπu (ku + i), hπu (ku + i + 1), hgetD_embed]
        exact ⟨app, tag, by simpa [DN, hruleApp_embed] using happ,
          by simpa [DN, hedgeTag_embed] using htag, hs⟩
      · obtain ⟨i, him, app, tag, happ, htag, hs⟩ := hpr_u m
        have h1 : k₁ + ku + i = k₁ + (ku + i) := Nat.add_assoc k₁ ku i
        have h2 : k₁ + (ku + i) + 1 = k₁ + (ku + i + 1) := by omega
        refine ⟨i, him, ?_⟩
        rw [h1, h2, hπu (ku + i), hπu (ku + i + 1), hgetD_embed]
        exact ⟨app, tag, by simpa [DN, hruleApp_embed] using happ,
          by simpa [DN, hedgeTag_embed] using htag, hs⟩
    · push Not at henter
      have hinl : ∀ i : ℕ, ∃ n₀ : N₀, π i = Sum.inl n₀ ∧ ¬ IsGraft n₀ := fun i ↦ by
        cases hπi : π i with
        | inl n₀ =>
          exact ⟨n₀, rfl, fun hu ↦
            henter i ⟨n₀, hu⟩ (Du ⟨n₀, hu⟩).root (hπi.trans (hembed_root ⟨n₀, hu⟩).symm)⟩
        | inr ux =>
          rcases ux with ⟨u, x⟩
          exact False.elim (henter i u x.1 (hπi.trans (hembed_ne u x.1 x.2).symm))
      choose π₀ hπ₀_eq hπ₀_notU using hinl
      have hπ₀_root : π₀ 0 = D₀.root := Sum.inl.inj ((hπ₀_eq 0).symm.trans hπ0)
      have hgetD₀ : ∀ i : ℕ,
          (repN (π i)).getD (π i) = Sum.inl ((rep₀ (π₀ i)).getD (π₀ i)) ∧
          ¬ IsGraft ((rep₀ (π₀ i)).getD (π₀ i)) := fun i ↦ by
        rw [hπ₀_eq i]; simp only [repN, hπ₀_notU i, ↓reduceDIte]
        cases hrep : rep₀ (π₀ i) with
        | none => exact ⟨rfl, hπ₀_notU i⟩
        | some c₀ =>
          exact ⟨rfl, fun hc ↦
            (hrep₀ (π₀ i) c₀ hrep).2.1 (D₀.rule_eq_none_iff c₀ |>.mpr hc.1)⟩
      have hπ₀_edge : ∀ i : ℕ, D₀.edge ((rep₀ (π₀ i)).getD (π₀ i)) (π₀ (i + 1)) := fun i ↦ by
        have hi := hπedge i
        obtain ⟨hsrc_eq, hsrc_not⟩ := hgetD₀ i
        rw [hsrc_eq, hπ₀_eq (i + 1)] at hi
        simpa [InfDerivation.edge, DN, edgeTagN, hsrc_not] using hi
      obtain ⟨k₀, τ, htr_0, hpr_0⟩ := htr₀ π₀ hπ₀_root hπ₀_edge
      refine ⟨k₀, τ, fun i ↦ ?_, fun m ↦ ?_⟩
      · rcases htr_0 i with ⟨app, tag, happ, htag, hs⟩
        obtain ⟨hsrc_eq, hsrc_not⟩ := hgetD₀ (k₀ + i)
        rw [hsrc_eq, hπ₀_eq (k₀ + i + 1)]
        exact ⟨app, tag, by simpa [DN, ruleAppN, hsrc_not] using happ,
          by simpa [DN, edgeTagN, hsrc_not] using htag, hs⟩
      · obtain ⟨i, him, app, tag, happ, htag, hs⟩ := hpr_0 m
        obtain ⟨hsrc_eq, hsrc_not⟩ := hgetD₀ (k₀ + i)
        refine ⟨i, him, ?_⟩
        rw [hsrc_eq, hπ₀_eq (k₀ + i + 1)]
        exact ⟨app, tag, by simpa [DN, ruleAppN, hsrc_not] using happ,
          by simpa [DN, edgeTagN, hsrc_not] using htag, hs⟩

/-- Step combinator deriving `app.conclusion` from `B` when all premises of `app` are derivable
from `B`. -/
theorem CycDerivableFrom.step {B : Set FOIDSequent} (app : RuleApp)
    (hprems : ∀ (tag : PremTag) (S' : FOIDSequent),
      app.premSequent tag = some S' → CycDerivableFrom B S') :
    CycDerivableFrom B app.conclusion :=
  (CycDerivableFrom.of_ruleApp app).trans fun _ ⟨tag, htag⟩ ↦ hprems tag _ htag

/-- Every concrete rule application preserves cyclic provability: if every premise of `app` is
provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$, then `app.conclusion` is provable in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$. -/
theorem RuleApp.isCycProvable_of_premises (app : RuleApp)
    (hprems : ∀ (tag : PremTag) S',
      app.premSequent tag = some S' → S'.IsCycProvable) :
    app.conclusion.IsCycProvable := by
  rw [← cycDerivableFrom_empty_iff]
  exact CycDerivableFrom.step app fun tag S' hS' ↦
    (cycDerivableFrom_empty_iff S').mpr (hprems tag S' hS')

/-! ### Finite Bud-Free Derivations and Alpha-Equivalence -/

/-- Finite bud-free derivation tree in $\mathrm{SC}_{\mathrm{FO}}$ without `(case)` steps. -/
inductive PureFODeriv : FOIDSequent → Type
  | step (app : RuleApp) (hnc : app.rule ≠ .caseL)
      (child : (tag : PremTag) → (S' : FOIDSequent) →
        app.premSequent tag = some S' → PureFODeriv S') :
      PureFODeriv app.conclusion

/-- Existence of a finite bud-free $\mathrm{SC}_{\mathrm{FO}}$-derivation of `S`. -/
def PureFOProves (S : FOIDSequent) : Prop := Nonempty (PureFODeriv S)

@[simp]
theorem pureFOProves_iff (S : FOIDSequent) : PureFOProves S ↔ Nonempty (PureFODeriv S) := by rfl

/-- Every finite bud-free $\mathrm{SC}_{\mathrm{FO}}$-derivation yields a finitary
$\mathrm{SC}_{\mathrm{FO(ID)}}$-proof. -/
theorem PureFOProves.toFinitaryProves {S : FOIDSequent} (h : PureFOProves S) :
    FinitaryProves S := by
  obtain ⟨d⟩ := h
  induction d with
  | step app hnc _ ih => exact FinitaryProves.step app hnc ih

/-- Every finite bud-free $\mathrm{SC}_{\mathrm{FO}}$-derivation yields an open cyclic derivation
from any allowed bud set `B`. -/
theorem PureFOProves.cycDerivableFrom {B : Set FOIDSequent} {S : FOIDSequent}
    (h : PureFOProves S) : CycDerivableFrom B S := by
  obtain ⟨d⟩ := h
  induction d with
  | step app _ _ ih => exact CycDerivableFrom.step app ih

/-- Zero-premise rule combinator for `PureFOProves`. -/
theorem PureFOProves.step_zero (app : RuleApp) (hnc : app.rule ≠ .caseL)
    (h0 : ∀ tag S', app.premSequent tag ≠ some S') : PureFOProves app.conclusion :=
  ⟨.step app hnc fun tag S' h ↦ False.elim (h0 tag S' h)⟩

/-- Single-premise rule combinator for `PureFOProves`. -/
theorem PureFOProves.step_one (app : RuleApp) (hnc : app.rule ≠ .caseL)
    {S₁ : FOIDSequent} (h1 : ∀ tag S', app.premSequent tag = some S' → S' = S₁)
    (d₁ : PureFOProves S₁) : PureFOProves app.conclusion := by
  obtain ⟨p₁⟩ := d₁
  exact ⟨.step app hnc fun tag S' h ↦ h1 tag S' h ▸ p₁⟩

/-- Binary-premise rule combinator for `PureFOProves`. -/
theorem PureFOProves.step_two (app : RuleApp) (hnc : app.rule ≠ .caseL)
    {S₁ S₂ : FOIDSequent}
    (hL : ∀ S', app.premSequent .left = some S' → S' = S₁)
    (hR : ∀ S', app.premSequent .right = some S' → S' = S₂)
    (hO : ∀ tag S', tag ≠ .left → tag ≠ .right → app.premSequent tag ≠ some S')
    (d₁ : PureFOProves S₁) (d₂ : PureFOProves S₂) : PureFOProves app.conclusion := by
  obtain ⟨p₁⟩ := d₁; obtain ⟨p₂⟩ := d₂
  refine ⟨.step app hnc fun tag S' h ↦ ?_⟩
  cases tag with
  | left => exact hL S' h ▸ p₁
  | right => exact hR S' h ▸ p₂
  | unary => exact False.elim (hO .unary S' (by nofun) (by nofun) h)
  | caseRule r => exact False.elim (hO (.caseRule r) S' (by nofun) (by nofun) h)

/-- Axiom rule combinator for `PureFOProves` when $\varphi \in \Gamma \cap \Delta$. -/
theorem PureFOProves.ax_mem {Φ : FOIDDef} {Γ Δ : Finset FOFormula} {φ : FOFormula}
    (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) : PureFOProves ⟨Φ, Γ, Δ⟩ :=
  PureFOProves.step_zero (.ax Φ Γ Δ (Or.inl ⟨φ, Finset.mem_inter.mpr ⟨hΓ, hΔ⟩⟩))
    (by nofun) (by intro tag S'; cases tag <;> simp [RuleApp.premSequent])

/-- Weakening rule combinator for `PureFOProves`. -/
theorem PureFOProves.wk {Φ : FOIDDef} {Γ Δ Γ' Δ' : Finset FOFormula}
    (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ) (d : PureFOProves ⟨Φ, Γ', Δ'⟩) : PureFOProves ⟨Φ, Γ, Δ⟩ :=
  PureFOProves.step_one (.wk Φ Γ Δ Γ' Δ' hΓ hΔ) (by nofun)
    (by intro tag S' h; cases tag <;> simp [RuleApp.premSequent] at h; exact h.symm) d

/-- Cut rule combinator for `PureFOProves`. -/
theorem PureFOProves.cut {Φ : FOIDDef} {Γ Δ : Finset FOFormula} (φ : FOFormula)
    (dL : PureFOProves ⟨Φ, Γ, insert φ Δ⟩) (dR : PureFOProves ⟨Φ, insert φ Γ, Δ⟩) :
    PureFOProves ⟨Φ, Γ, Δ⟩ :=
  PureFOProves.step_two (.cut Φ Γ Δ φ) (by nofun)
    (by intro S' h; simp [RuleApp.premSequent] at h; exact h.symm)
    (by intro S' h; simp [RuleApp.premSequent] at h; exact h.symm)
    (by intro tag _ hL hR; cases tag <;> simp_all [RuleApp.premSequent]) dL dR

private theorem FOTerm.simulSubst_simulSubst (t : FOTerm) (σ₁ σ₂ : ObjSym → FOTerm) :
    (t.simulSubst σ₁).simulSubst σ₂ = t.simulSubst (fun z ↦ (σ₁ z).simulSubst σ₂) := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args]; rfl
    · simp [FOTerm.simulSubst_app_of_arity_ne_zero hf, ih]

/-- Syntactic $\alpha$-equivalence of first-order formulas up to capture-avoiding renaming of bound
object symbols. -/
inductive AlphaEquiv : FOFormula → FOFormula → Prop
  | top : AlphaEquiv .top .top
  | bot : AlphaEquiv .bot .bot
  | eq (t s : FOTerm) : AlphaEquiv (.eq t s) (.eq t s)
  | atom (P : PredSym) (args : Fin P.arity → FOTerm) : AlphaEquiv (.atom P args) (.atom P args)
  | neg {φ₁ φ₂ : FOFormula} : AlphaEquiv φ₁ φ₂ → AlphaEquiv (.neg φ₁) (.neg φ₂)
  | conj {φ₁ φ₂ ψ₁ ψ₂ : FOFormula} :
      AlphaEquiv φ₁ φ₂ → AlphaEquiv ψ₁ ψ₂ → AlphaEquiv (.conj φ₁ ψ₁) (.conj φ₂ ψ₂)
  | disj {φ₁ φ₂ ψ₁ ψ₂ : FOFormula} :
      AlphaEquiv φ₁ φ₂ → AlphaEquiv ψ₁ ψ₂ → AlphaEquiv (.disj φ₁ ψ₁) (.disj φ₂ ψ₂)
  | imp {φ₁ φ₂ ψ₁ ψ₂ : FOFormula} :
      AlphaEquiv φ₁ φ₂ → AlphaEquiv ψ₁ ψ₂ → AlphaEquiv (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)
  | all (x₁ x₂ : ObjSym) (φ₁ φ₂ : FOFormula) (S : Finset ObjSym) :
      (∀ y ∉ S, AlphaEquiv (φ₁.subst x₁ (.var y)) (φ₂.subst x₂ (.var y))) →
      AlphaEquiv (.all x₁ φ₁) (.all x₂ φ₂)
  | ex (x₁ x₂ : ObjSym) (φ₁ φ₂ : FOFormula) (S : Finset ObjSym) :
      (∀ y ∉ S, AlphaEquiv (φ₁.subst x₁ (.var y)) (φ₂.subst x₂ (.var y))) →
      AlphaEquiv (.ex x₁ φ₁) (.ex x₂ φ₂)

/-- Reflexivity of `AlphaEquiv`. -/
theorem AlphaEquiv.refl (φ : FOFormula) : AlphaEquiv φ φ := by
  suffices ∀ n (ψ : FOFormula), ψ.complexity ≤ n → AlphaEquiv ψ ψ from
    this φ.complexity φ le_rfl
  intro n; induction n with
  | zero =>
    intro ψ h0; cases ψ <;> simp at h0
    · exact .top
    · exact .bot
    · exact .eq _ _
    · exact .atom _ _
  | succ n ih =>
    intro ψ hle; cases ψ with
    | top => exact .top | bot => exact .bot | eq t s => exact .eq t s | atom P args =>
      exact .atom P args
    | neg χ => exact .neg (ih χ (by simp at hle; omega))
    | conj χ₁ χ₂ => exact .conj (ih χ₁ (by simp at hle; omega)) (ih χ₂ (by simp at hle; omega))
    | disj χ₁ χ₂ => exact .disj (ih χ₁ (by simp at hle; omega)) (ih χ₂ (by simp at hle; omega))
    | imp χ₁ χ₂ => exact .imp (ih χ₁ (by simp at hle; omega)) (ih χ₂ (by simp at hle; omega))
    | all x χ =>
      exact .all x x χ χ ∅ fun y _ ↦ ih (χ.subst x (.var y)) (by simp at hle ⊢; omega)
    | ex x χ =>
      exact .ex x x χ χ ∅ fun y _ ↦ ih (χ.subst x (.var y)) (by simp at hle ⊢; omega)

/-- Symmetry of `AlphaEquiv`. -/
theorem AlphaEquiv.symm {φ₁ φ₂ : FOFormula} (h : AlphaEquiv φ₁ φ₂) : AlphaEquiv φ₂ φ₁ := by
  induction h with
  | top => exact .top | bot => exact .bot | eq t s => exact .eq t s | atom P args =>
    exact .atom P args
  | neg _ ih => exact .neg ih
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂
  | disj _ _ ih₁ ih₂ => exact .disj ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | all x₁ x₂ ψ₁ ψ₂ S _ ih => exact .all x₂ x₁ ψ₂ ψ₁ S fun y hy ↦ ih y hy
  | ex x₁ x₂ ψ₁ ψ₂ S _ ih => exact .ex x₂ x₁ ψ₂ ψ₁ S fun y hy ↦ ih y hy

/-- Transitivity of `AlphaEquiv`. -/
theorem AlphaEquiv.trans {φ₁ φ₂ φ₃ : FOFormula}
    (h₁₂ : AlphaEquiv φ₁ φ₂) (h₂₃ : AlphaEquiv φ₂ φ₃) : AlphaEquiv φ₁ φ₃ := by
  suffices ∀ n {ψ₁ ψ₂ ψ₃ : FOFormula}, ψ₁.complexity ≤ n →
      AlphaEquiv ψ₁ ψ₂ → AlphaEquiv ψ₂ ψ₃ → AlphaEquiv ψ₁ ψ₃ from
    this φ₁.complexity le_rfl h₁₂ h₂₃
  intro n; induction n with
  | zero => intro ψ₁ ψ₂ ψ₃ h0 h1 h2; cases h1 <;> simp at h0 <;> exact h2
  | succ n ih =>
    intro ψ₁ ψ₂ ψ₃ hle h1 h2; cases h1 with
    | top | bot | eq _ _ | atom _ _ => exact h2
    | neg ha => cases h2 with | neg hb => exact .neg (ih (by simp at hle; omega) ha hb)
    | conj ha₁ ha₂ =>
      cases h2 with | conj hb₁ hb₂ =>
        exact .conj (ih (by simp at hle; omega) ha₁ hb₁) (ih (by simp at hle; omega) ha₂ hb₂)
    | disj ha₁ ha₂ =>
      cases h2 with | disj hb₁ hb₂ =>
        exact .disj (ih (by simp at hle; omega) ha₁ hb₁) (ih (by simp at hle; omega) ha₂ hb₂)
    | imp ha₁ ha₂ =>
      cases h2 with | imp hb₁ hb₂ =>
        exact .imp (ih (by simp at hle; omega) ha₁ hb₁) (ih (by simp at hle; omega) ha₂ hb₂)
    | all x₁ x₂ χ₁ χ₂ S₁ ha =>
      cases h2 with | all _ x₃ _ χ₃ S₂ hb =>
        refine .all x₁ x₃ χ₁ χ₃ (S₁ ∪ S₂) fun y hy ↦ ?_
        rw [Finset.mem_union, not_or] at hy
        exact ih (by simp at hle ⊢; omega) (ha y hy.1) (hb y hy.2)
    | ex x₁ x₂ χ₁ χ₂ S₁ ha =>
      cases h2 with | ex _ x₃ _ χ₃ S₂ hb =>
        refine .ex x₁ x₃ χ₁ χ₃ (S₁ ∪ S₂) fun y hy ↦ ?_
        rw [Finset.mem_union, not_or] at hy
        exact ih (by simp at hle ⊢; omega) (ha y hy.1) (hb y hy.2)

private theorem AlphaEquiv.complexity_eq {θ₁ θ₂ : FOFormula} (hθ : AlphaEquiv θ₁ θ₂) :
    θ₁.complexity = θ₂.complexity := by
  induction hθ with
  | top | bot | eq _ _ | atom _ _ => rfl
  | neg _ i1 => simp [i1]
  | conj _ _ i1 i2 | disj _ _ i1 i2 | imp _ _ i1 i2 => simp [i1, i2]
  | all _ _ _ _ S' _ i1 | ex _ _ _ _ S' _ i1 =>
    have := i1 (S'.sup id + 1) fun hm ↦ Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hm))
    simpa using this

private theorem simulSubst_all_exists (x : ObjSym) (ψ : FOFormula) (σ : ObjSym → FOTerm) :
    ∃ x' : ObjSym,
      (FOFormula.all x ψ).simulSubst σ = .all x' (ψ.simulSubst (Function.update σ x (.var x'))) ∧
      ∀ z ∈ ψ.freeObjs, z ≠ x → x' ∉ (σ z).freeObjs := by
  dsimp only [FOFormula.simulSubst]
  set cap := (ψ.freeObjs.erase x).biUnion fun z ↦ (σ z).freeObjs
  by_cases hx : x ∉ cap
  · refine ⟨x, by simp [hx], fun z hz hzx hmem ↦ hx ?_⟩
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, hmem⟩
  · let x' := (ψ.freeObjs ∪ cap).sup id + 1
    have hx' : x' ∉ ψ.freeObjs ∪ cap := fun hm ↦
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hm))
    refine ⟨x', by simp [hx, x'], fun z hz hzx hmem ↦ hx' (Finset.mem_union_right _ ?_)⟩
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, hmem⟩

private theorem simulSubst_ex_exists (x : ObjSym) (ψ : FOFormula) (σ : ObjSym → FOTerm) :
    ∃ x' : ObjSym,
      (FOFormula.ex x ψ).simulSubst σ = .ex x' (ψ.simulSubst (Function.update σ x (.var x'))) ∧
      ∀ z ∈ ψ.freeObjs, z ≠ x → x' ∉ (σ z).freeObjs := by
  dsimp only [FOFormula.simulSubst]
  set cap := (ψ.freeObjs.erase x).biUnion fun z ↦ (σ z).freeObjs
  by_cases hx : x ∉ cap
  · refine ⟨x, by simp [hx], fun z hz hzx hmem ↦ hx ?_⟩
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, hmem⟩
  · let x' := (ψ.freeObjs ∪ cap).sup id + 1
    have hx' : x' ∉ ψ.freeObjs ∪ cap := fun hm ↦
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hm))
    refine ⟨x', by simp [hx, x'], fun z hz hzx hmem ↦ hx' (Finset.mem_union_right _ ?_)⟩
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, hmem⟩

/-- Composition of capture-avoiding simultaneous substitutions up to `AlphaEquiv`. -/
theorem alphaEquiv_simulSubst_comp (φ : FOFormula) (σ₁ σ₂ τ : ObjSym → FOTerm)
    (h : ∀ z ∈ φ.freeObjs, (σ₁ z).simulSubst σ₂ = τ z) :
    AlphaEquiv ((φ.simulSubst σ₁).simulSubst σ₂) (φ.simulSubst τ) := by
  suffices ∀ n (ψ : FOFormula) (σ₁ σ₂ τ : ObjSym → FOTerm), ψ.complexity ≤ n →
      (∀ z ∈ ψ.freeObjs, (σ₁ z).simulSubst σ₂ = τ z) →
      AlphaEquiv ((ψ.simulSubst σ₁).simulSubst σ₂) (ψ.simulSubst τ) from
    this φ.complexity φ σ₁ σ₂ τ le_rfl h
  intro n; induction n with
  | zero =>
    intro ψ σ₁ σ₂ τ h0 hagree
    cases ψ <;> simp at h0
    · exact .top
    · exact .bot
    · rename_i u v
      have hu : (u.simulSubst σ₁).simulSubst σ₂ = u.simulSubst τ :=
        (u.simulSubst_simulSubst σ₁ σ₂).trans
          (FOTerm.simulSubst_congr_freeObjs fun z hz ↦ hagree z (Finset.mem_union_left _ hz))
      have hv : (v.simulSubst σ₁).simulSubst σ₂ = v.simulSubst τ :=
        (v.simulSubst_simulSubst σ₁ σ₂).trans
          (FOTerm.simulSubst_congr_freeObjs fun z hz ↦ hagree z (Finset.mem_union_right _ hz))
      simpa [hu, hv] using AlphaEquiv.eq (u.simulSubst τ) (v.simulSubst τ)
    · rename_i P args
      have hargs : (fun i ↦ ((args i).simulSubst σ₁).simulSubst σ₂) =
          fun i ↦ (args i).simulSubst τ := by
        funext i
        exact ((args i).simulSubst_simulSubst σ₁ σ₂).trans
          (FOTerm.simulSubst_congr_freeObjs fun z hz ↦
            hagree z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩))
      simpa [hargs] using AlphaEquiv.atom P (fun i ↦ (args i).simulSubst τ)
  | succ n ih =>
    intro ψ σ₁ σ₂ τ hle hagree
    have qbody : ∀ (x x₁ x₂ x₃ y : ObjSym) (χ : FOFormula), χ.complexity ≤ n →
        (∀ z ∈ χ.freeObjs, z ≠ x → x₁ ∉ (σ₁ z).freeObjs) →
        (∀ w ∈ (χ.simulSubst (Function.update σ₁ x (.var x₁))).freeObjs,
          w ≠ x₁ → x₂ ∉ (σ₂ w).freeObjs) →
        (∀ z ∈ χ.freeObjs, z ≠ x → x₃ ∉ (τ z).freeObjs) →
        (∀ z ∈ (FOFormula.all x χ).freeObjs, (σ₁ z).simulSubst σ₂ = τ z) →
        AlphaEquiv
          (((χ.simulSubst (Function.update σ₁ x (.var x₁))).simulSubst
            (Function.update σ₂ x₁ (.var x₂))).subst x₂ (.var y))
          ((χ.simulSubst (Function.update τ x (.var x₃))).subst x₃ (.var y)) := by
      intro x x₁ x₂ x₃ y χ hlt hx₁_fr hx₂_fr hx₃_fr hagr
      set θ₁ := χ.simulSubst (Function.update σ₁ x (.var x₁))
      have h1 : AlphaEquiv
          ((θ₁.simulSubst (Function.update σ₂ x₁ (.var x₂))).subst x₂ (.var y))
          (θ₁.simulSubst (Function.update σ₂ x₁ (.var y))) := by
        refine ih θ₁ _ _ _ (by simpa [θ₁] using hlt) fun w hw ↦ ?_
        by_cases hwx : w = x₁
        · subst hwx; simp
        · simp only [Function.update_of_ne hwx]
          exact FOTerm.subst_of_not_mem_freeObjs (hx₂_fr w hw hwx) (.var y)
      have h2 : AlphaEquiv (θ₁.simulSubst (Function.update σ₂ x₁ (.var y)))
          (χ.simulSubst (Function.update τ x (.var y))) := by
        refine ih χ _ _ _ hlt fun z hz ↦ ?_
        by_cases hzx : z = x
        · subst hzx; simp
        · simp only [Function.update_of_ne hzx]
          have hsub : (σ₁ z).simulSubst (Function.update σ₂ x₁ (.var y)) = (σ₁ z).simulSubst σ₂ :=
            FOTerm.simulSubst_congr_freeObjs fun u hu ↦
              Function.update_of_ne (fun hux : u = x₁ ↦ hx₁_fr z hz hzx (hux ▸ hu)) (.var y) σ₂
          exact hsub.trans (hagr z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
      have h3 : AlphaEquiv
          ((χ.simulSubst (Function.update τ x (.var x₃))).subst x₃ (.var y))
          (χ.simulSubst (Function.update τ x (.var y))) := by
        refine ih χ _ _ _ hlt fun z hz ↦ ?_
        by_cases hzx : z = x
        · subst hzx; simp
        · simp only [Function.update_of_ne hzx]
          exact FOTerm.subst_of_not_mem_freeObjs (hx₃_fr z hz hzx) (.var y)
      exact (h1.trans h2).trans h3.symm
    cases ψ with
    | top => exact .top
    | bot => exact .bot
    | eq _ _ | atom _ _ => exact ih _ σ₁ σ₂ τ (by simp) hagree
    | neg χ => exact .neg (ih χ σ₁ σ₂ τ (by simp at hle; omega) hagree)
    | conj χ₁ χ₂ =>
      exact .conj
        (ih χ₁ σ₁ σ₂ τ (by simp at hle; omega) fun z hz ↦ hagree z (Finset.mem_union_left _ hz))
        (ih χ₂ σ₁ σ₂ τ (by simp at hle; omega) fun z hz ↦ hagree z (Finset.mem_union_right _ hz))
    | disj χ₁ χ₂ =>
      exact .disj
        (ih χ₁ σ₁ σ₂ τ (by simp at hle; omega) fun z hz ↦ hagree z (Finset.mem_union_left _ hz))
        (ih χ₂ σ₁ σ₂ τ (by simp at hle; omega) fun z hz ↦ hagree z (Finset.mem_union_right _ hz))
    | imp χ₁ χ₂ =>
      exact .imp
        (ih χ₁ σ₁ σ₂ τ (by simp at hle; omega) fun z hz ↦ hagree z (Finset.mem_union_left _ hz))
        (ih χ₂ σ₁ σ₂ τ (by simp at hle; omega) fun z hz ↦ hagree z (Finset.mem_union_right _ hz))
    | all x χ =>
      obtain ⟨x₁, hx₁_eq, hx₁_fr⟩ := simulSubst_all_exists x χ σ₁
      obtain ⟨x₂, hx₂_eq, hx₂_fr⟩ :=
        simulSubst_all_exists x₁ (χ.simulSubst (Function.update σ₁ x (.var x₁))) σ₂
      obtain ⟨x₃, hx₃_eq, hx₃_fr⟩ := simulSubst_all_exists x χ τ
      rw [hx₁_eq, hx₂_eq, hx₃_eq]
      exact .all x₂ x₃ _ _ ∅ fun y _ ↦
        qbody x x₁ x₂ x₃ y χ (by simp at hle; omega) hx₁_fr hx₂_fr hx₃_fr hagree
    | ex x χ =>
      obtain ⟨x₁, hx₁_eq, hx₁_fr⟩ := simulSubst_ex_exists x χ σ₁
      obtain ⟨x₂, hx₂_eq, hx₂_fr⟩ :=
        simulSubst_ex_exists x₁ (χ.simulSubst (Function.update σ₁ x (.var x₁))) σ₂
      obtain ⟨x₃, hx₃_eq, hx₃_fr⟩ := simulSubst_ex_exists x χ τ
      rw [hx₁_eq, hx₂_eq, hx₃_eq]
      exact .ex x₂ x₃ _ _ ∅ fun y _ ↦
        qbody x x₁ x₂ x₃ y χ (by simp at hle; omega) hx₁_fr hx₂_fr hx₃_fr hagree

@[simp] theorem FOFormula.substIHByPolarity_top (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    FOFormula.top.substIHByPolarity PSet ihOf pol = .top := by rw [FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substIHByPolarity_bot (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    FOFormula.bot.substIHByPolarity PSet ihOf pol = .bot := by rw [FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substIHByPolarity_eq (t s : FOTerm) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    (FOFormula.eq t s).substIHByPolarity PSet ihOf pol = .eq t s := by
  rw [FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substIHByPolarity_atom (R : PredSym) (us : Fin R.arity → FOTerm)
    (PSet : Finset PredSym) (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    (FOFormula.atom R us).substIHByPolarity PSet ihOf pol =
      if pol = true ∧ R ∈ PSet then (ihOf R).applyTerms us else .atom R us := by
  rw [FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substIHByPolarity_neg (ψ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    (FOFormula.neg ψ).substIHByPolarity PSet ihOf pol =
      .neg (ψ.substIHByPolarity PSet ihOf (!pol)) := by rw [FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substIHByPolarity_conj (ψ χ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    (FOFormula.conj ψ χ).substIHByPolarity PSet ihOf pol =
      .conj (ψ.substIHByPolarity PSet ihOf pol) (χ.substIHByPolarity PSet ihOf pol) := by
  rw [FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substIHByPolarity_disj (ψ χ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    (FOFormula.disj ψ χ).substIHByPolarity PSet ihOf pol =
      .disj (ψ.substIHByPolarity PSet ihOf pol) (χ.substIHByPolarity PSet ihOf pol) := by
  rw [FOFormula.substIHByPolarity]

@[simp] theorem FOFormula.substIHByPolarity_imp (ψ χ : FOFormula) (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) :
    (FOFormula.imp ψ χ).substIHByPolarity PSet ihOf pol =
      .imp (ψ.substIHByPolarity PSet ihOf (!pol)) (χ.substIHByPolarity PSet ihOf pol) := by
  rw [FOFormula.substIHByPolarity]

/-- Unfolding witness for universal quantification under polarized induction-hypothesis
replacement. -/
theorem substIH_all_exists (PSet : Finset PredSym) (ihOf : (Q : PredSym) → IndHyp Q)
    (pol : Bool) (x : ObjSym) (ψ : FOFormula) :
    ∃ w : ObjSym,
      (FOFormula.all x ψ).substIHByPolarity PSet ihOf pol =
        .all w ((ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol) ∧
      w ∉ (PSet.biUnion fun Q ↦ (ihOf Q).freeObjs) ∧ (w = x ∨ w ∉ ψ.freeObjs) := by
  set ihFree := PSet.biUnion fun Q ↦ (ihOf Q).freeObjs
  by_cases hx : x ∉ ihFree
  · refine ⟨x, ?_, hx, Or.inl rfl⟩
    conv_lhs => rw [FOFormula.substIHByPolarity]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]; simp
  · let w := (ψ.freeObjs ∪ ihFree).sup id + 1
    have hw : w ∉ ψ.freeObjs ∪ ihFree := fun hm ↦
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hm))
    rw [Finset.mem_union, not_or] at hw
    refine ⟨w, ?_, hw.2, Or.inr hw.1⟩
    conv_lhs => rw [FOFormula.substIHByPolarity]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)

/-- Unfolding witness for existential quantification under polarized induction-hypothesis
replacement. -/
theorem substIH_ex_exists (PSet : Finset PredSym) (ihOf : (Q : PredSym) → IndHyp Q)
    (pol : Bool) (x : ObjSym) (ψ : FOFormula) :
    ∃ w : ObjSym,
      (FOFormula.ex x ψ).substIHByPolarity PSet ihOf pol =
        .ex w ((ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol) ∧
      w ∉ (PSet.biUnion fun Q ↦ (ihOf Q).freeObjs) ∧ (w = x ∨ w ∉ ψ.freeObjs) := by
  set ihFree := PSet.biUnion fun Q ↦ (ihOf Q).freeObjs
  by_cases hx : x ∉ ihFree
  · refine ⟨x, ?_, hx, Or.inl rfl⟩
    conv_lhs => rw [FOFormula.substIHByPolarity]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]; simp
  · let w := (ψ.freeObjs ∪ ihFree).sup id + 1
    have hw : w ∉ ψ.freeObjs ∪ ihFree := fun hm ↦
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hm))
    rw [Finset.mem_union, not_or] at hw
    refine ⟨w, ?_, hw.2, Or.inr hw.1⟩
    conv_lhs => rw [FOFormula.substIHByPolarity]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)

private theorem substMapOfLists_ofFn_comp {k : ℕ} (ps : Fin k → ObjSym) (us : Fin k → FOTerm)
    (σ : ObjSym → FOTerm) (z : ObjSym) (hz : z ∉ List.ofFn ps → σ z = .var z) :
    (substMapOfLists (List.ofFn ps) (List.ofFn us) z).simulSubst σ =
      substMapOfLists (List.ofFn ps) (List.ofFn fun i ↦ (us i).simulSubst σ) z := by
  suffices ∀ (xs : List ObjSym) (ts : List FOTerm), xs.length = ts.length →
      (z ∉ xs → σ z = .var z) →
      (substMapOfLists xs ts z).simulSubst σ =
        substMapOfLists xs (ts.map fun u ↦ u.simulSubst σ) z by
    have hmap : (List.ofFn us).map (fun u ↦ u.simulSubst σ) =
        List.ofFn (fun i ↦ (us i).simulSubst σ) := by ext i _; simp [List.ofFn_eq_map]
    rw [← hmap]; exact this (List.ofFn ps) (List.ofFn us) (by simp) hz
  intro xs; induction xs with
  | nil => intro ts _ hz0; simp [hz0 (by simp)]
  | cons x xs ih =>
    intro ts hlen hz0; cases ts with
    | nil => cases hlen
    | cons t ts =>
      by_cases hzx : z = x
      · simp [substMapOfLists, hzx]
      · simp only [substMapOfLists, List.map_cons, hzx, ↓reduceIte]
        exact ih ts (Nat.succ.inj hlen) fun hnot ↦
          hz0 fun hm ↦ (List.eq_or_mem_of_mem_cons hm).elim hzx hnot

private theorem alphaEquiv_substIH_and_simulSubst (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) :
    ∀ n : ℕ,
      (∀ (φ : FOFormula) (pol : Bool) (σ : ObjSym → FOTerm), φ.complexity ≤ n →
        (∀ z ∈ PSet.biUnion (fun Q ↦ (ihOf Q).freeObjs), σ z = .var z) →
        AlphaEquiv ((φ.substIHByPolarity PSet ihOf pol).simulSubst σ)
          ((φ.simulSubst σ).substIHByPolarity PSet ihOf pol)) ∧
      (∀ {φ₁ φ₂ : FOFormula} (pol : Bool), φ₁.complexity ≤ n → AlphaEquiv φ₁ φ₂ →
        AlphaEquiv (φ₁.substIHByPolarity PSet ihOf pol)
          (φ₂.substIHByPolarity PSet ihOf pol)) := by
  set ihFree := PSet.biUnion fun Q ↦ (ihOf Q).freeObjs
  intro n; induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro φ pol σ h0 hσ
      cases φ <;> simp at h0
      · simp only [FOFormula.substIHByPolarity_top, FOFormula.simulSubst_top]; exact .top
      · simp only [FOFormula.substIHByPolarity_bot, FOFormula.simulSubst_bot]; exact .bot
      · simp only [FOFormula.substIHByPolarity_eq, FOFormula.simulSubst_eq]; exact .eq _ _
      · rename_i R us
        by_cases hR : pol = true ∧ R ∈ PSet
        · simp only [FOFormula.substIHByPolarity_atom, FOFormula.simulSubst_atom, hR, and_self,
            ↓reduceIte, IndHyp.applyTerms_def]
          refine alphaEquiv_simulSubst_comp _ _ _ _ fun z hz ↦
            substMapOfLists_ofFn_comp (ihOf R).params us σ z fun hz_not ↦ hσ z ?_
          exact Finset.mem_biUnion.mpr ⟨R, hR.2, Finset.mem_filter.mpr ⟨hz, hz_not⟩⟩
        · simp only [FOFormula.substIHByPolarity_atom, FOFormula.simulSubst_atom, hR, ↓reduceIte]
          exact .atom _ _
    · intro φ₁ φ₂ pol h0 h12
      cases h12 <;> simp at h0 <;> exact AlphaEquiv.refl _
  | succ n ih =>
    obtain ⟨ih_sim, ih_congr⟩ := ih
    have qcongr : ∀ (pol : Bool) (x₁ x₂ w₁ w₂ y : ObjSym) (ψ₁ ψ₂ : FOFormula) (S : Finset ObjSym),
        ψ₁.complexity ≤ n →
        (∀ u ∉ S, AlphaEquiv (ψ₁.subst x₁ (.var u)) (ψ₂.subst x₂ (.var u))) →
        y ∉ S → w₁ ∉ ihFree → (w₁ = x₁ ∨ w₁ ∉ ψ₁.freeObjs) →
        w₂ ∉ ihFree → (w₂ = x₂ ∨ w₂ ∉ ψ₂.freeObjs) →
        AlphaEquiv (((ψ₁.subst x₁ (.var w₁)).substIHByPolarity PSet ihOf pol).subst w₁ (.var y))
          (((ψ₂.subst x₂ (.var w₂)).substIHByPolarity PSet ihOf pol).subst w₂ (.var y)) := by
      intro pol x₁ x₂ w₁ w₂ y ψ₁ ψ₂ S hlt₁ ha hy hw₁_ih hw₁_fr hw₂_ih hw₂_fr
      have hσ₁ : ∀ z ∈ ihFree, Function.update FOTerm.var w₁ (.var y) z = .var z :=
        fun z hz ↦ Function.update_of_ne (fun h : z = w₁ ↦ hw₁_ih (h ▸ hz)) _ _
      have hσ₂ : ∀ z ∈ ihFree, Function.update FOTerm.var w₂ (.var y) z = .var z :=
        fun z hz ↦ Function.update_of_ne (fun h : z = w₂ ↦ hw₂_ih (h ▸ hz)) _ _
      have hs₁ := ih_sim (ψ₁.subst x₁ (.var w₁)) pol _ (by simpa using hlt₁) hσ₁
      have hc₁ : AlphaEquiv ((ψ₁.subst x₁ (.var w₁)).subst w₁ (.var y)) (ψ₁.subst x₁ (.var y)) :=
        alphaEquiv_simulSubst_comp ψ₁ _ _ _ fun z hz ↦ by
          by_cases hzx : z = x₁
          · subst hzx; simp
          · have hzw : z ≠ w₁ := hw₁_fr.elim (fun h ↦ h ▸ hzx) (fun h ↦ fun heq ↦ h (heq ▸ hz))
            simp [hzx, hzw]
      have hc₂ : AlphaEquiv ((ψ₂.subst x₂ (.var w₂)).subst w₂ (.var y)) (ψ₂.subst x₂ (.var y)) :=
        alphaEquiv_simulSubst_comp ψ₂ _ _ _ fun z hz ↦ by
          by_cases hzx : z = x₂
          · subst hzx; simp
          · have hzw : z ≠ w₂ := hw₂_fr.elim (fun h ↦ h ▸ hzx) (fun h ↦ fun heq ↦ h (heq ▸ hz))
            simp [hzx, hzw]
      have hmid := ih_congr pol (by simpa using hlt₁) ((hc₁.trans (ha y hy)).trans hc₂.symm)
      have hc_eq : ψ₁.complexity = ψ₂.complexity := by
        have hfresh := ha (S.sup id + 1) fun hm ↦ Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hm))
        simpa using hfresh.complexity_eq
      have hs₂ := ih_sim (ψ₂.subst x₂ (.var w₂)) pol _ (by simpa [← hc_eq] using hlt₁) hσ₂
      exact (hs₁.trans hmid).trans hs₂.symm
    have hcongr_step : ∀ {φ₁ φ₂ : FOFormula} (pol : Bool), φ₁.complexity ≤ n + 1 →
        AlphaEquiv φ₁ φ₂ →
        AlphaEquiv (φ₁.substIHByPolarity PSet ihOf pol)
          (φ₂.substIHByPolarity PSet ihOf pol) := by
      intro φ₁ φ₂ pol hle h12
      cases h12 with
      | top | bot | eq _ _ | atom _ _ => exact AlphaEquiv.refl _
      | neg ha =>
        simp only [FOFormula.substIHByPolarity_neg]
        exact .neg (ih_congr (!pol) (by simp at hle; omega) ha)
      | conj ha₁ ha₂ =>
        simp only [FOFormula.substIHByPolarity_conj]
        exact .conj (ih_congr pol (by simp at hle; omega) ha₁)
          (ih_congr pol (by simp at hle; omega) ha₂)
      | disj ha₁ ha₂ =>
        simp only [FOFormula.substIHByPolarity_disj]
        exact .disj (ih_congr pol (by simp at hle; omega) ha₁)
          (ih_congr pol (by simp at hle; omega) ha₂)
      | imp ha₁ ha₂ =>
        simp only [FOFormula.substIHByPolarity_imp]
        exact .imp (ih_congr (!pol) (by simp at hle; omega) ha₁)
          (ih_congr pol (by simp at hle; omega) ha₂)
      | all x₁ x₂ ψ₁ ψ₂ S ha =>
        obtain ⟨w₁, hw₁_eq, hw₁_ih, hw₁_fr⟩ := substIH_all_exists PSet ihOf pol x₁ ψ₁
        obtain ⟨w₂, hw₂_eq, hw₂_ih, hw₂_fr⟩ := substIH_all_exists PSet ihOf pol x₂ ψ₂
        rw [hw₁_eq, hw₂_eq]
        exact .all w₁ w₂ _ _ S fun y hy ↦
          qcongr pol x₁ x₂ w₁ w₂ y ψ₁ ψ₂ S (by simp at hle; omega) ha hy hw₁_ih hw₁_fr hw₂_ih hw₂_fr
      | ex x₁ x₂ ψ₁ ψ₂ S ha =>
        obtain ⟨w₁, hw₁_eq, hw₁_ih, hw₁_fr⟩ := substIH_ex_exists PSet ihOf pol x₁ ψ₁
        obtain ⟨w₂, hw₂_eq, hw₂_ih, hw₂_fr⟩ := substIH_ex_exists PSet ihOf pol x₂ ψ₂
        rw [hw₁_eq, hw₂_eq]
        exact .ex w₁ w₂ _ _ S fun y hy ↦
          qcongr pol x₁ x₂ w₁ w₂ y ψ₁ ψ₂ S (by simp at hle; omega) ha hy hw₁_ih hw₁_fr hw₂_ih hw₂_fr
    refine ⟨?_, hcongr_step⟩
    intro φ pol σ hle hσ
    have qsim : ∀ (x w w' x₁ x₂ y : ObjSym) (ψ : FOFormula), ψ.complexity ≤ n →
        w ∉ ihFree → (w = x ∨ w ∉ ψ.freeObjs) →
        (∀ z ∈ ((ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol).freeObjs,
          z ≠ w → w' ∉ (σ z).freeObjs) →
        (∀ z ∈ ψ.freeObjs, z ≠ x → x₁ ∉ (σ z).freeObjs) →
        x₂ ∉ ihFree →
        (x₂ = x₁ ∨ x₂ ∉ (ψ.simulSubst (Function.update σ x (.var x₁))).freeObjs) →
        AlphaEquiv
          ((((ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol).simulSubst
            (Function.update σ w (.var w'))).subst w' (.var y))
          ((((ψ.simulSubst (Function.update σ x (.var x₁))).subst x₁ (.var x₂)).substIHByPolarity
            PSet ihOf pol).subst x₂ (.var y)) := by
      intro x w w' x₁ x₂ y ψ hlt hw_ih hw_fr hw'_fr hx₁_fr hx₂_ih hx₂_fr
      set θ := (ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol
      set ψ₁ := ψ.simulSubst (Function.update σ x (.var x₁))
      have hL1 : AlphaEquiv
          ((θ.simulSubst (Function.update σ w (.var w'))).subst w' (.var y))
          (θ.simulSubst (Function.update σ w (.var y))) :=
        alphaEquiv_simulSubst_comp θ _ _ _ fun z hz ↦ by
          by_cases hzw : z = w
          · subst hzw; simp
          · simp only [Function.update_of_ne hzw]
            exact FOTerm.subst_of_not_mem_freeObjs (hw'_fr z hz hzw) (.var y)
      have hσw : ∀ z ∈ ihFree, Function.update σ w (.var y) z = .var z :=
        fun z hz ↦ (Function.update_of_ne (fun h : z = w ↦ hw_ih (h ▸ hz)) _ _).trans (hσ z hz)
      have hL2 := ih_sim (ψ.subst x (.var w)) pol _ (by simpa using hlt) hσw
      have hL3 : AlphaEquiv ((ψ.subst x (.var w)).simulSubst (Function.update σ w (.var y)))
          (ψ.simulSubst (Function.update σ x (.var y))) :=
        alphaEquiv_simulSubst_comp ψ _ _ _ fun z hz ↦ by
          by_cases hzx : z = x
          · subst hzx; simp
          · have hzw : z ≠ w := hw_fr.elim (fun h ↦ h ▸ hzx) (fun h ↦ fun heq ↦ h (heq ▸ hz))
            simp [hzx, hzw]
      have hR1 : AlphaEquiv
          (((ψ₁.subst x₁ (.var x₂)).substIHByPolarity PSet ihOf pol).subst x₂ (.var y))
          (((ψ₁.subst x₁ (.var x₂)).subst x₂ (.var y)).substIHByPolarity PSet ihOf pol) :=
        ih_sim (ψ₁.subst x₁ (.var x₂)) pol _ (by simpa [ψ₁] using hlt)
          fun z hz ↦ Function.update_of_ne (fun h : z = x₂ ↦ hx₂_ih (h ▸ hz)) _ _
      have hR2 : AlphaEquiv ((ψ₁.subst x₁ (.var x₂)).subst x₂ (.var y))
          (ψ.simulSubst (Function.update σ x (.var y))) := by
        have ha : AlphaEquiv ((ψ₁.subst x₁ (.var x₂)).subst x₂ (.var y))
            (ψ₁.subst x₁ (.var y)) :=
          alphaEquiv_simulSubst_comp ψ₁ _ _ _ fun z hz ↦ by
            by_cases hzx : z = x₁
            · subst hzx; simp
            · have hzx₂ : z ≠ x₂ := hx₂_fr.elim (fun h ↦ h ▸ hzx) (fun h ↦ fun heq ↦ h (heq ▸ hz))
              simp [hzx, hzx₂]
        have hb : AlphaEquiv (ψ₁.subst x₁ (.var y))
            (ψ.simulSubst (Function.update σ x (.var y))) :=
          alphaEquiv_simulSubst_comp ψ _ _ _ fun z hz ↦ by
            by_cases hzx : z = x
            · subst hzx; simp
            · simp only [Function.update_of_ne hzx]
              exact FOTerm.subst_of_not_mem_freeObjs (hx₁_fr z hz hzx) (.var y)
        exact ha.trans hb
      exact ((hL1.trans hL2).trans (ih_congr pol (by simpa using hlt) hL3)).trans
        (hR1.trans (ih_congr pol (by simpa [ψ₁] using hlt) hR2)).symm
    cases φ with
    | top => simp only [FOFormula.substIHByPolarity_top, FOFormula.simulSubst_top]; exact .top
    | bot => simp only [FOFormula.substIHByPolarity_bot, FOFormula.simulSubst_bot]; exact .bot
    | eq _ _ | atom _ _ => exact ih_sim _ pol σ (by simp) hσ
    | neg ψ =>
      simp only [FOFormula.substIHByPolarity_neg, FOFormula.simulSubst_neg]
      exact .neg (ih_sim ψ (!pol) σ (by simp at hle; omega) hσ)
    | conj ψ χ =>
      simp only [FOFormula.substIHByPolarity_conj, FOFormula.simulSubst_conj]
      exact .conj (ih_sim ψ pol σ (by simp at hle; omega) hσ)
        (ih_sim χ pol σ (by simp at hle; omega) hσ)
    | disj ψ χ =>
      simp only [FOFormula.substIHByPolarity_disj, FOFormula.simulSubst_disj]
      exact .disj (ih_sim ψ pol σ (by simp at hle; omega) hσ)
        (ih_sim χ pol σ (by simp at hle; omega) hσ)
    | imp ψ χ =>
      simp only [FOFormula.substIHByPolarity_imp, FOFormula.simulSubst_imp]
      exact .imp (ih_sim ψ (!pol) σ (by simp at hle; omega) hσ)
        (ih_sim χ pol σ (by simp at hle; omega) hσ)
    | all x ψ =>
      obtain ⟨w, hw_eq, hw_ih, hw_fr⟩ := substIH_all_exists PSet ihOf pol x ψ
      obtain ⟨w', hw'_eq, hw'_fr⟩ :=
        simulSubst_all_exists w ((ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol) σ
      obtain ⟨x₁, hx₁_eq, hx₁_fr⟩ := simulSubst_all_exists x ψ σ
      obtain ⟨x₂, hx₂_eq, hx₂_ih, hx₂_fr⟩ :=
        substIH_all_exists PSet ihOf pol x₁ (ψ.simulSubst (Function.update σ x (.var x₁)))
      rw [hw_eq, hw'_eq, hx₁_eq, hx₂_eq]
      exact .all w' x₂ _ _ ∅ fun y _ ↦
        qsim x w w' x₁ x₂ y ψ (by simp at hle; omega) hw_ih hw_fr hw'_fr hx₁_fr hx₂_ih hx₂_fr
    | ex x ψ =>
      obtain ⟨w, hw_eq, hw_ih, hw_fr⟩ := substIH_ex_exists PSet ihOf pol x ψ
      obtain ⟨w', hw'_eq, hw'_fr⟩ :=
        simulSubst_ex_exists w ((ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol) σ
      obtain ⟨x₁, hx₁_eq, hx₁_fr⟩ := simulSubst_ex_exists x ψ σ
      obtain ⟨x₂, hx₂_eq, hx₂_ih, hx₂_fr⟩ :=
        substIH_ex_exists PSet ihOf pol x₁ (ψ.simulSubst (Function.update σ x (.var x₁)))
      rw [hw_eq, hw'_eq, hx₁_eq, hx₂_eq]
      exact .ex w' x₂ _ _ ∅ fun y _ ↦
        qsim x w w' x₁ x₂ y ψ (by simp at hle; omega) hw_ih hw_fr hw'_fr hx₁_fr hx₂_ih hx₂_fr

/-- Commutation up to `AlphaEquiv` between polarized induction-hypothesis replacement and any
simultaneous substitution fixing the free object symbols of the induction hypotheses. -/
theorem alphaEquiv_substIH_simulSubst (PSet : Finset PredSym)
    (ihOf : ∀ Q : PredSym, IndHyp Q) (pol : Bool) (φ : FOFormula) (σ : ObjSym → FOTerm)
    (hσ : ∀ z ∈ PSet.biUnion (fun Q ↦ (ihOf Q).freeObjs), σ z = .var z) :
    AlphaEquiv ((φ.substIHByPolarity PSet ihOf pol).simulSubst σ)
      ((φ.simulSubst σ).substIHByPolarity PSet ihOf pol) :=
  (alphaEquiv_substIH_and_simulSubst PSet ihOf φ.complexity).1 φ pol σ le_rfl hσ

/-- Polarized induction-hypothesis replacement preserves syntactic $\alpha$-equivalence. -/
theorem AlphaEquiv.substIH (PSet : Finset PredSym) (ihOf : ∀ Q : PredSym, IndHyp Q)
    (pol : Bool) {φ₁ φ₂ : FOFormula} (h : AlphaEquiv φ₁ φ₂) :
    AlphaEquiv (φ₁.substIHByPolarity PSet ihOf pol) (φ₂.substIHByPolarity PSet ihOf pol) :=
  (alphaEquiv_substIH_and_simulSubst PSet ihOf φ₁.complexity).2 pol le_rfl h

/-- Any two $\alpha$-equivalent formulas are mutually derivable by finite bud-free
$\mathrm{SC}_{\mathrm{FO}}$-derivations without `(case)` or `(cut)`. -/
theorem AlphaEquiv.pureFOProves {φ₁ φ₂ : FOFormula} (h : AlphaEquiv φ₁ φ₂) :
    ∀ (Φ : FOIDDef) (Γ Δ : Finset FOFormula),
      PureFOProves ⟨Φ, insert φ₁ Γ, insert φ₂ Δ⟩ ∧
      PureFOProves ⟨Φ, insert φ₂ Γ, insert φ₁ Δ⟩ := by
  induction h with
  | top | bot | eq _ _ | atom _ _ =>
    intro Φ Γ Δ
    exact ⟨PureFOProves.ax_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _),
      PureFOProves.ax_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)⟩
  | neg _ ih =>
    intro Φ Γ Δ
    have neg_dir : ∀ (a b : FOFormula), PureFOProves ⟨Φ, insert b Γ, insert a Δ⟩ →
        PureFOProves ⟨Φ, insert a.neg Γ, insert b.neg Δ⟩ := fun a b hab ↦
      PureFOProves.step_one (.negL Φ Γ (insert b.neg Δ) a) (by nofun)
        (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
        (PureFOProves.wk Finset.Subset.rfl (by intro x hx; simp at hx ⊢; tauto)
          (PureFOProves.step_one (.negR Φ Γ (insert a Δ) b) (by nofun)
            (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
            hab))
    exact ⟨neg_dir _ _ (ih Φ Γ Δ).2, neg_dir _ _ (ih Φ Γ Δ).1⟩
  | conj _ _ ih₁ ih₂ =>
    intro Φ Γ Δ
    have conj_dir : ∀ (a₁ a₂ b₁ b₂ : FOFormula),
        PureFOProves ⟨Φ, insert a₁ Γ, insert a₂ Δ⟩ →
        PureFOProves ⟨Φ, insert b₁ Γ, insert b₂ Δ⟩ →
        PureFOProves ⟨Φ, insert (a₁.conj b₁) Γ, insert (a₂.conj b₂) Δ⟩ := fun a₁ a₂ b₁ b₂ d₁ d₂ ↦
      PureFOProves.step_one (.conjL Φ Γ (insert (a₂.conj b₂) Δ) a₁ b₁) (by nofun)
        (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
        (PureFOProves.step_two (.conjR Φ (insert a₁ (insert b₁ Γ)) Δ a₂ b₂) (by nofun)
          (by intro S' ht; simp [RuleApp.premSequent] at ht; exact ht.symm)
          (by intro S' ht; simp [RuleApp.premSequent] at ht; exact ht.symm)
          (by intro tag _ hL hR; cases tag <;> simp_all [RuleApp.premSequent])
          (PureFOProves.wk (by intro x hx; simp at hx ⊢; tauto) Finset.Subset.rfl d₁)
          (PureFOProves.wk (by intro x hx; simp at hx ⊢; tauto) Finset.Subset.rfl d₂))
    exact ⟨conj_dir _ _ _ _ (ih₁ Φ Γ Δ).1 (ih₂ Φ Γ Δ).1,
      conj_dir _ _ _ _ (ih₁ Φ Γ Δ).2 (ih₂ Φ Γ Δ).2⟩
  | disj _ _ ih₁ ih₂ =>
    intro Φ Γ Δ
    have disj_dir : ∀ (a₁ a₂ b₁ b₂ : FOFormula),
        PureFOProves ⟨Φ, insert a₁ Γ, insert a₂ Δ⟩ →
        PureFOProves ⟨Φ, insert b₁ Γ, insert b₂ Δ⟩ →
        PureFOProves ⟨Φ, insert (a₁.disj b₁) Γ, insert (a₂.disj b₂) Δ⟩ := fun a₁ a₂ b₁ b₂ d₁ d₂ ↦
      PureFOProves.step_one (.disjR Φ (insert (a₁.disj b₁) Γ) Δ a₂ b₂) (by nofun)
        (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
        (PureFOProves.step_two (.disjL Φ Γ (insert a₂ (insert b₂ Δ)) a₁ b₁) (by nofun)
          (by intro S' ht; simp [RuleApp.premSequent] at ht; exact ht.symm)
          (by intro S' ht; simp [RuleApp.premSequent] at ht; exact ht.symm)
          (by intro tag _ hL hR; cases tag <;> simp_all [RuleApp.premSequent])
          (PureFOProves.wk Finset.Subset.rfl (by intro x hx; simp at hx ⊢; tauto) d₁)
          (PureFOProves.wk Finset.Subset.rfl (by intro x hx; simp at hx ⊢; tauto) d₂))
    exact ⟨disj_dir _ _ _ _ (ih₁ Φ Γ Δ).1 (ih₂ Φ Γ Δ).1,
      disj_dir _ _ _ _ (ih₁ Φ Γ Δ).2 (ih₂ Φ Γ Δ).2⟩
  | imp _ _ ih₁ ih₂ =>
    intro Φ Γ Δ
    have imp_dir : ∀ (a₁ a₂ b₁ b₂ : FOFormula),
        PureFOProves ⟨Φ, insert a₂ Γ, insert a₁ Δ⟩ →
        PureFOProves ⟨Φ, insert b₁ Γ, insert b₂ Δ⟩ →
        PureFOProves ⟨Φ, insert (a₁.imp b₁) Γ, insert (a₂.imp b₂) Δ⟩ := fun a₁ a₂ b₁ b₂ d₁ d₂ ↦
      PureFOProves.step_one (.impR Φ (insert (a₁.imp b₁) Γ) Δ a₂ b₂) (by nofun)
        (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
        (PureFOProves.wk (by intro x hx; simp at hx ⊢; tauto) Finset.Subset.rfl
          (PureFOProves.step_two (.impL Φ (insert a₂ Γ) (insert b₂ Δ) a₁ b₁) (by nofun)
            (by intro S' ht; simp [RuleApp.premSequent] at ht; exact ht.symm)
            (by intro S' ht; simp [RuleApp.premSequent] at ht; exact ht.symm)
            (by intro tag _ hL hR; cases tag <;> simp_all [RuleApp.premSequent])
            (PureFOProves.wk Finset.Subset.rfl (by intro x hx; simp at hx ⊢; tauto) d₁)
            (PureFOProves.wk (by intro x hx; simp at hx ⊢; tauto) Finset.Subset.rfl d₂)))
    exact ⟨imp_dir _ _ _ _ (ih₁ Φ Γ Δ).2 (ih₂ Φ Γ Δ).1,
      imp_dir _ _ _ _ (ih₁ Φ Γ Δ).1 (ih₂ Φ Γ Δ).2⟩
  | all x₁ x₂ ψ₁ ψ₂ S _ ih =>
    intro Φ Γ Δ
    have all_dir : ∀ (u₁ u₂ : ObjSym) (θ₁ θ₂ : FOFormula),
        (∀ y ∉ S, PureFOProves ⟨Φ, insert (θ₁.subst u₁ (.var y)) Γ,
          insert (θ₂.subst u₂ (.var y)) Δ⟩) →
        PureFOProves ⟨Φ, insert (FOFormula.all u₁ θ₁) Γ, insert (FOFormula.all u₂ θ₂) Δ⟩ := by
      intro u₁ u₂ θ₁ θ₂ hd
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
        (S ∪ (Φ.freeObjs ∪ freeObjsFinset (insert (FOFormula.all u₁ θ₁) Γ) ∪
          freeObjsFinset Δ ∪ (FOFormula.all u₂ θ₂).freeObjs))
      rw [Finset.mem_union, not_or] at hy
      exact PureFOProves.step_one (.allR Φ (insert (FOFormula.all u₁ θ₁) Γ) Δ u₂ y θ₂ hy.2)
        (by nofun)
        (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
        (PureFOProves.step_one (.allL Φ Γ (insert (θ₂.subst u₂ (.var y)) Δ) u₁ θ₁ (.var y))
          (by nofun)
          (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
          (hd y hy.1))
    exact ⟨all_dir x₁ x₂ ψ₁ ψ₂ fun y hy ↦ (ih y hy Φ Γ Δ).1,
      all_dir x₂ x₁ ψ₂ ψ₁ fun y hy ↦ (ih y hy Φ Γ Δ).2⟩
  | ex x₁ x₂ ψ₁ ψ₂ S _ ih =>
    intro Φ Γ Δ
    have ex_dir : ∀ (u₁ u₂ : ObjSym) (θ₁ θ₂ : FOFormula),
        (∀ y ∉ S, PureFOProves ⟨Φ, insert (θ₁.subst u₁ (.var y)) Γ,
          insert (θ₂.subst u₂ (.var y)) Δ⟩) →
        PureFOProves ⟨Φ, insert (FOFormula.ex u₁ θ₁) Γ, insert (FOFormula.ex u₂ θ₂) Δ⟩ := by
      intro u₁ u₂ θ₁ θ₂ hd
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
        (S ∪ (Φ.freeObjs ∪ freeObjsFinset Γ ∪
          freeObjsFinset (insert (FOFormula.ex u₂ θ₂) Δ) ∪ (FOFormula.ex u₁ θ₁).freeObjs))
      rw [Finset.mem_union, not_or] at hy
      exact PureFOProves.step_one (.exL Φ Γ (insert (FOFormula.ex u₂ θ₂) Δ) u₁ y θ₁ hy.2)
        (by nofun)
        (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
        (PureFOProves.step_one (.exR Φ (insert (θ₁.subst u₁ (.var y)) Γ) Δ u₂ θ₂ (.var y))
          (by nofun)
          (by intro tag S' ht; cases tag <;> simp [RuleApp.premSequent] at ht; exact ht.symm)
          (hd y hy.1))
    exact ⟨ex_dir x₁ x₂ ψ₁ ψ₂ fun y hy ↦ (ih y hy Φ Γ Δ).1,
      ex_dir x₂ x₁ ψ₂ ψ₁ fun y hy ↦ (ih y hy Φ Γ Δ).2⟩

end Papers.arxiv_2609_26337
