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

public import «Papers».arxiv_2609_26337.OpenCyclicDerivations
import «Papers».arxiv_2609_26337.Soundness
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma

/-!
# Relation Between Finitary and Cyclic Sequent Calculi for $\mathrm{FO(ID)}$

This module proves that every theorem of the finitary sequent calculus
$\mathrm{SC}_{\mathrm{FO(ID)}}$ is a theorem of the cyclic sequent calculus
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$ (and hence valid under the well-founded
semantics). Following Section 8 and Appendix E of the paper, the core construction builds cyclic
proofs for polarized induction-hypothesis replacements $\varphi[\mathrm{IH}_\Pi /^+ \Pi]$ and
$\varphi[\mathrm{IH}_\Pi /^- \Pi]$, derives every instance of the finitary induction rule `(ind)`
as an open cyclic derivation satisfying the global trace condition, and lifts finite
$\mathrm{SC}_{\mathrm{FO(ID)}}$-derivations to cyclic proofs.

## Main declarations

- `Papers.arxiv_2609_26337.IndRuleInstance.ruleImp`,
  `Papers.arxiv_2609_26337.IndRuleInstance.ruleImps`,
  `Papers.arxiv_2609_26337.IndRuleInstance.polarSequent`: Universally closed rule-implication
  formulas $\mathcal{M}$ and polarized replacement sequents associated with an `(ind)` instance.
- `Papers.arxiv_2609_26337.finitary_polar_replacement_derivable`,
  `Papers.arxiv_2609_26337.IndRuleInstance.canonAtom_isCycProvable`: Cyclic provability of
  $\Phi, \mathcal{M}, \varphi \vdash \varphi[\mathrm{IH}_\Pi /^+ \Pi]$ and
  $\Phi, \mathcal{M}, \varphi[\mathrm{IH}_\Pi /^- \Pi] \vdash \varphi$.
- `Papers.arxiv_2609_26337.lem_ind_derivable_in_cyc`: Every instance of `(ind)` is derivable in
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$ from its minor and major premises.
- `Papers.arxiv_2609_26337.thm_ind_thm_is_cyc_thm`,
  `Papers.arxiv_2609_26337.thm_soundness_finitary`: Every
  $\mathrm{SC}_{\mathrm{FO(ID)}}$-theorem is an
  $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-theorem and valid under the well-founded
  semantics.

## Source correspondence

- `relation-finitary-cyclic.tex`: Section 8, Lemma 8.1, Theorem 8.2.
- `app-relation.tex`: Appendix E (lines 1–185).

## Formalization notes

In `arXiv:2609.26337v1` (`app-relation.tex` line 21), the freshness condition on `(ind)` requires
only that rule variables $\bar{y}$ of rules defining $Q \in \Pi$ do not occur freely in $\Phi$,
$\Delta$, or $\Gamma$, omitting free occurrences in the chosen induction hypotheses
$\mathrm{IH}_R$ ($R \in \Pi$). `IndRuleInstance` in `ProofTheory/Defs.lean` includes
`indPreds.biUnion fun Q ↦ (ihOf Q).freeObjs` in `fresh_rule_vars`, restoring both cyclic
derivability (`lem_ind_derivable_in_cyc`) and soundness (`thm_ind_thm_is_cyc_thm`). See
`FinitaryErratum.lean` for the formalized counterexample omitting this guard.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Tracked Open Cyclic Derivations for Polarized Replacement -/

private def TrackedDeriv (B : Set (FOIDSequent × FOFormula)) (liveRoot : Bool)
    (S : FOIDSequent) (τ₀ : FOFormula) : Prop :=
  ∃ (Node : Type) (_ : Fintype Node) (_ : DecidableEq Node) (D : InfDerivation Node)
    (depth : Node → ℕ) (rep : Node → Option Node) (active : Node → Bool) (val : Node → FOFormula),
    D.label D.root = S ∧ val D.root = τ₀ ∧ (liveRoot = false → active D.root = false) ∧
    depth D.root = 0 ∧ (∀ {n m : Node}, D.edge n m → depth m = depth n + 1) ∧
    (∀ n : Node, n ≠ D.root → ∃! p : Node, D.edge p n) ∧
    (∀ b : Node, D.IsBud b → active b = true) ∧
    (∀ b c : Node, rep b = some c →
      D.IsBud b ∧ ¬ D.IsBud c ∧ active c = true ∧ D.label c = D.label b ∧ val c = val b) ∧
    (∀ b : Node, D.IsBud b → rep b = none → (D.label b, val b) ∈ B) ∧
    (∀ n m : Node, D.edge n m → active m = true →
      active n = true ∧ D.IsEdgeTrace n m (val n) (val m)) ∧
    (∀ b c : Node, rep b = some c → ∀ m : Node, D.edge c m → D.IsEdgeProgress c m (val c) (val m))

private theorem TrackedDeriv.toLive {B : Set (FOIDSequent × FOFormula)} {S : FOIDSequent}
    {τ₀ : FOFormula} (h : TrackedDeriv B false S τ₀) : TrackedDeriv B true S τ₀ := by
  obtain ⟨N, hF, hD, D, dep, r, a, v, hr, hv, _, hd, he, hu, hb, hrep, hB, ht, hp⟩ := h
  exact ⟨N, hF, hD, D, dep, r, a, v, hr, hv, by nofun, hd, he, hu, hb, hrep, hB, ht, hp⟩

private theorem TrackedDeriv.mono {B₁ B₂ : Set (FOIDSequent × FOFormula)} {lr : Bool}
    {S : FOIDSequent} {τ₀ : FOFormula} (hsub : B₁ ⊆ B₂) (h : TrackedDeriv B₁ lr S τ₀) :
    TrackedDeriv B₂ lr S τ₀ := by
  obtain ⟨N, hF, hD, D, dep, r, a, v, hr, hv, hl, hd, he, hu, hb, hrep, hB, ht, hp⟩ := h
  exact ⟨N, hF, hD, D, dep, r, a, v, hr, hv, hl, hd, he, hu, hb, hrep,
    fun b hbud hnone ↦ hsub (hB b hbud hnone), ht, hp⟩

private theorem TrackedDeriv.bud {B : Set (FOIDSequent × FOFormula)} {S : FOIDSequent}
    {τ₀ : FOFormula} (hmem : (S, τ₀) ∈ B) : TrackedDeriv B true S τ₀ := by
  let D : InfDerivation Unit :=
    ⟨fun _ _ ↦ none, (), fun _ ↦ S, fun _ ↦ none, (fun _ _ h ↦ by cases h), fun _ _ _ ↦ rfl⟩
  have hne : ∀ {n m : Unit}, ¬ D.edge n m := fun h ↦ by simp [InfDerivation.edge, D] at h
  refine ⟨Unit, inferInstance, inferInstance, D, fun _ ↦ 0, fun _ ↦ none, fun _ ↦ true,
    fun _ ↦ τ₀, rfl, rfl, (by nofun), rfl, fun h ↦ False.elim (hne h),
    fun n hn ↦ False.elim (hn (Subsingleton.elim n ())), fun _ _ ↦ rfl,
    (by nofun), fun _ _ _ ↦ hmem, fun _ _ h ↦ False.elim (hne h), (by nofun)⟩

private theorem TrackedDeriv.step_gen {B : Set (FOIDSequent × FOFormula)} (closeRoot : Bool)
    (app : RuleApp) (lr : Bool) (τ₀ : FOFormula)
    (lrC : { tag : PremTag // tag ∈ app.premTags } → Bool)
    (τC : { tag : PremTag // tag ∈ app.premTags } → FOFormula)
    (hcr : closeRoot = true → lr = true)
    (hchild : ∀ c : { tag : PremTag // tag ∈ app.premTags },
      TrackedDeriv (if closeRoot = true then insert (app.conclusion, τ₀) B else B) (lrC c)
        ((app.premSequent c.1).get (app.premSequent_isSome_iff c.1 |>.mpr c.2)) (τC c))
    (htrace : ∀ c : { tag : PremTag // tag ∈ app.premTags },
      lrC c = true → lr = true ∧ app.stepTrace c.1 τ₀ (τC c))
    (hprog : closeRoot = true → ∀ c : { tag : PremTag // tag ∈ app.premTags },
      app.stepProgress c.1 τ₀ (τC c)) : TrackedDeriv B lr app.conclusion τ₀ := by
  classical
  let Child := { tag : PremTag // tag ∈ app.premTags }
  choose Nu hFinu hDecu Du depu repu actu valu hru hvu hlru hd0u hdeu huu hbau hrepu hBu htu
    hpu using hchild
  let Node := Option (Sigma Nu)
  have hFinN : Fintype Node := by let _ := hFinu; let _ := hDecu; infer_instance
  have hrni : ∀ (c : Child) (p : Nu c), (Du c).edgeTag p (Du c).root = none := fun c p ↦ by
    by_contra hne; have hd := hdeu c (Option.isSome_iff_ne_none.mpr hne); rw [hd0u c] at hd; omega
  let eTag : Node → Node → Option PremTag := fun n m ↦ match n, m with
    | none, some ⟨c, x⟩ => if x = (Du c).root then some c.1 else none
    | some ⟨c, x⟩, some ⟨c', y⟩ => if h : c' = c then (Du c).edgeTag x (h ▸ y) else none
    | _, none => none
  let DN : InfDerivation Node :=
    { edgeTag := eTag, root := none
      label := fun n ↦ match n with | none => app.conclusion | some ⟨c, x⟩ => (Du c).label x
      ruleApp := fun n ↦ match n with | none => some app | some ⟨c, x⟩ => (Du c).ruleApp x
      valid_step := fun n app' happ' ↦ by
        rcases n with _ | ⟨c, x⟩
        · injection happ' with h'; subst h'; refine ⟨rfl, fun m tag ht ↦ ?_, fun tag S' hS' ↦ ?_⟩
          · rcases m with _ | ⟨c, x⟩; · cases ht
            simp only [eTag] at ht; split_ifs at ht with hx; subst hx; cases ht; dsimp only
            rw [hru c]; exact (Option.some_get (app.premSequent_isSome_iff c.1 |>.mpr c.2)).symm
          · exact ⟨some ⟨⟨tag, app.premSequent_isSome_iff tag |>.mp (hS' ▸ Option.isSome_some)⟩,
              (Du _).root⟩, by simp [eTag]⟩
        · obtain ⟨hc, hp, hex⟩ := (Du c).valid_step x app' happ'
          refine ⟨hc, fun m tag ht ↦ ?_, fun tag S' hS' ↦ ?_⟩
          · rcases m with _ | ⟨c', y⟩; · cases ht
            simp only [eTag] at ht; split_ifs at ht with hcc; subst c'; exact hp y tag ht
          · obtain ⟨y, hy⟩ := hex tag S' hS'; exact ⟨some ⟨c, y⟩, by simp [eTag, hy]⟩
      bud_no_child := fun n hn m ↦ by
        rcases n with _ | ⟨c, x⟩; · cases hn
        rcases m with _ | ⟨c', y⟩; · rfl
        simp only [eTag]; split_ifs with hcc; · subst c'; exact (Du c).bud_no_child x hn y
        · rfl }
  let valN : Node → FOFormula := fun n ↦ match n with | none => τ₀ | some ⟨c, x⟩ => valu c x
  let repN : Node → Option Node := fun n ↦ match n with
    | none => none
    | some ⟨c, x⟩ => match repu c x with
      | some y => some (some ⟨c, y⟩)
      | none => if closeRoot = true ∧ DN.IsBud (some ⟨c, x⟩) ∧
          DN.label (some ⟨c, x⟩) = app.conclusion ∧ valN (some ⟨c, x⟩) = τ₀ then
            some none else none
  have hen : ∀ {m : Node}, DN.edge none m → ∃ c : Child, m = some ⟨c, (Du c).root⟩ := by
    rintro (_ | ⟨c, x⟩) h; · cases h
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp h; dsimp only [DN, eTag] at h
    split_ifs at h with hx; exact ⟨c, hx ▸ rfl⟩
  have hes : ∀ {c : Child} {x : Nu c} {m : Node}, DN.edge (some ⟨c, x⟩) m →
      ∃ y : Nu c, m = some ⟨c, y⟩ ∧ (Du c).edge x y := by
    rintro c x (_ | ⟨c', y⟩) h; · cases h
    obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h; dsimp only [DN, eTag] at h
    split_ifs at h with hcc; subst c'; exact ⟨y, rfl, Option.isSome_iff_exists.mpr ⟨t, h⟩⟩
  refine ⟨Node, hFinN, inferInstance, DN,
    fun n ↦ match n with | none => 0 | some ⟨c, x⟩ => depu c x + 1,
    repN, fun n ↦ match n with | none => lr | some ⟨c, x⟩ => actu c x, valN,
    rfl, rfl, id, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨c, x⟩) m hnm
    · obtain ⟨c, rfl⟩ := hen hnm; simp [hd0u c]
    · obtain ⟨y, rfl, hxy⟩ := hes hnm; simp [hdeu c hxy]
  · rintro (_ | ⟨c, x⟩) hn; · exact absurd rfl hn
    by_cases hx : x = (Du c).root
    · subst hx; refine ⟨none, by simp [InfDerivation.edge, DN, eTag], fun q hq ↦ ?_⟩
      rcases q with _ | ⟨c', p⟩; · rfl
      obtain ⟨y, heq, hpy⟩ := hes hq; cases heq
      exact False.elim (Option.isSome_iff_ne_none.mp hpy (hrni c p))
    · obtain ⟨p, hp, hup⟩ := huu c x hx
      refine ⟨some ⟨c, p⟩, by simpa [InfDerivation.edge, DN, eTag] using hp, fun q hq ↦ ?_⟩
      rcases q with _ | ⟨c', q'⟩
      · obtain ⟨_, heq⟩ := hen hq; cases heq; exact absurd rfl hx
      · obtain ⟨y, heq, hqy⟩ := hes hq; cases heq
        exact congrArg (fun z ↦ some (Sigma.mk c z)) (hup q' hqy)
  · rintro (_ | ⟨c, x⟩) hb; · simp [InfDerivation.IsBud, InfDerivation.rule, DN] at hb
    exact hbau c x hb
  · rintro (_ | ⟨c, x⟩) d hbd; · cases hbd
    dsimp only [repN] at hbd; cases hrx : repu c x with
    | some y => rw [hrx] at hbd; injection hbd with hbd; subst hbd; exact hrepu c x y hrx
    | none =>
      rw [hrx] at hbd; split_ifs at hbd with hc; injection hbd with hbd; subst hbd
      exact ⟨hc.2.1, by simp [InfDerivation.IsBud, InfDerivation.rule, DN],
        hcr hc.1, hc.2.2.1.symm, hc.2.2.2.symm⟩
  · rintro (_ | ⟨c, x⟩) hb hrb; · simp [InfDerivation.IsBud, InfDerivation.rule, DN] at hb
    dsimp only [repN] at hrb; cases hrx : repu c x with
    | some y => rw [hrx] at hrb; cases hrb
    | none =>
      rw [hrx] at hrb; have hm := hBu c x hb hrx; cases hcb : closeRoot with
      | false => simpa [hcb] using hm
      | true =>
        simp only [hcb] at hm; rcases hm with heq | hB
        · injection heq with hl hv; split_ifs at hrb with hc; exact absurd ⟨hcb, hb, hl, hv⟩ hc
        · exact hB
  · rintro (_ | ⟨c, x⟩) m hnm hactm
    · obtain ⟨c', rfl⟩ := hen hnm
      have hlrc : lrC c' = true := by
        cases hlc : lrC c' with
        | true => rfl | false => have hf := hlru c' hlc; simp [hf] at hactm
      obtain ⟨hlrt, hst⟩ := htrace c' hlrc
      exact ⟨hlrt, app, c'.1, rfl, by simp [DN, eTag], by simpa [valN, hvu c'] using hst⟩
    · obtain ⟨y, rfl, hxy⟩ := hes hnm
      obtain ⟨hx, app', t, happ', ht, hst⟩ := htu c x y hxy hactm
      exact ⟨hx, app', t, happ', by simpa [DN, eTag] using ht, hst⟩
  · rintro (_ | ⟨c, x⟩) d hbd m hdm; · cases hbd
    dsimp only [repN] at hbd; cases hrx : repu c x with
    | some y =>
      rw [hrx] at hbd; injection hbd with hbd; subst hbd; obtain ⟨z, rfl, hxz⟩ := hes hdm
      obtain ⟨app', t, happ', ht, hpr⟩ := hpu c x y hrx z hxz
      exact ⟨app', t, happ', by simpa [DN, eTag] using ht, hpr⟩
    | none =>
      rw [hrx] at hbd; split_ifs at hbd with hc; injection hbd with hbd; subst hbd
      obtain ⟨c', rfl⟩ := hen hdm
      exact ⟨app, c'.1, rfl, by simp [DN, eTag], by simpa [valN, hvu c'] using hprog hc.1 c'⟩

private theorem TrackedDeriv.step_raw {B : Set (FOIDSequent × FOFormula)} (app : RuleApp)
    (lr : Bool) (τ₀ : FOFormula) (lrC : { tag : PremTag // tag ∈ app.premTags } → Bool)
    (τC : { tag : PremTag // tag ∈ app.premTags } → FOFormula)
    (hc : ∀ c : { tag : PremTag // tag ∈ app.premTags }, TrackedDeriv B (lrC c)
      ((app.premSequent c.1).get (app.premSequent_isSome_iff c.1 |>.mpr c.2)) (τC c))
    (ht : ∀ c : { tag : PremTag // tag ∈ app.premTags },
      lrC c = true → lr = true ∧ app.stepTrace c.1 τ₀ (τC c)) :
    TrackedDeriv B lr app.conclusion τ₀ :=
  TrackedDeriv.step_gen false app lr τ₀ lrC τC (by nofun) hc ht (by nofun)

private theorem TrackedDeriv.step_progress_cycle {B : Set (FOIDSequent × FOFormula)}
    (app : RuleApp) (τ₀ : FOFormula) (τC : { tag : PremTag // tag ∈ app.premTags } → FOFormula)
    (hc : ∀ c : { tag : PremTag // tag ∈ app.premTags },
      TrackedDeriv (insert (app.conclusion, τ₀) B) true
        ((app.premSequent c.1).get (app.premSequent_isSome_iff c.1 |>.mpr c.2)) (τC c))
    (hp : ∀ c : { tag : PremTag // tag ∈ app.premTags }, app.stepProgress c.1 τ₀ (τC c)) :
    TrackedDeriv B true app.conclusion τ₀ :=
  TrackedDeriv.step_gen true app true τ₀ (fun _ ↦ true) τC (fun _ ↦ rfl) hc
    (fun c _ ↦ ⟨rfl, RuleApp.stepProgress_imp_stepTrace (hp c)⟩) (fun _ ↦ hp)

private theorem TrackedDeriv.of_pureFOProves {B : Set (FOIDSequent × FOFormula)} {S : FOIDSequent}
    (τ₀ : FOFormula) (h : PureFOProves S) : TrackedDeriv B false S τ₀ := by
  rw [pureFOProves_iff] at h; obtain ⟨d⟩ := h
  induction d with
  | step app _ _ ih =>
    exact TrackedDeriv.step_raw app false τ₀ (fun _ ↦ false) (fun _ ↦ τ₀)
      (fun c ↦ ih c.1 _ (Option.some_get (app.premSequent_isSome_iff c.1 |>.mpr c.2)).symm)
      (by simp)

private theorem TrackedDeriv.isCycProvable {S : FOIDSequent} {τ₀ : FOFormula}
    (h : TrackedDeriv ∅ true S τ₀) : S.IsCycProvable := by
  obtain ⟨Node, hFin, hDec, D, depth, rep, active, val, hroot, _, _, hd0, hdedge, huniq,
    hbud_act, hrep, hbudB, htrace, hprog⟩ := h
  let rFun : Node → Node := fun n ↦ (rep n).getD n
  have hrep_some : ∀ b, D.IsBud b → ∃ c, rep b = some c := fun b hb ↦
    Option.ne_none_iff_exists'.mp fun hn ↦ hbudB b hb hn
  let P : CycPreProof Node := ⟨D, depth, hd0, hdedge, huniq, rFun,
    fun b hb ↦ by obtain ⟨c, hc⟩ := hrep_some b hb; simpa [rFun, hc] using (hrep b c hc).2.1,
    fun b hb ↦ by obtain ⟨c, hc⟩ := hrep_some b hb; simpa [rFun, hc] using (hrep b c hc).2.2.2.1⟩
  have hsrc : ∀ n : Node, (if D.ruleApp n = none then rFun n else n) = (rep n).getD n := fun n ↦ by
    by_cases hn : D.ruleApp n = none; · simp [hn, rFun]
    cases hrn : rep n with
    | none => simp [hn] | some c => exact absurd (D.rule_eq_none_iff n |>.mp (hrep n c hrn).1) hn
  have hruleApp_eq : ∀ n : Node, P.toGraph.ruleApp n = D.ruleApp ((rep n).getD n) := fun n ↦ by
    change (if D.ruleApp n = none then D.ruleApp (rFun n) else D.ruleApp n) = _
    rw [← apply_ite D.ruleApp, hsrc n]
  refine ⟨Node, hFin, hDec, P, hroot, fun π ⟨_, hπedge⟩ ↦ ?_⟩
  have hπedge' : ∀ i : ℕ, D.edge ((rep (π i)).getD (π i)) (π (i + 1)) := fun i ↦ by
    have hi : (D.edgeTag (if D.ruleApp (π i) = none then rFun (π i) else π i)
        (π (i + 1))).isSome := hπedge i
    rwa [hsrc (π i)] at hi
  let maxD : ℕ := Finset.univ.sup depth
  have h_no_inf_none : ∀ k₀ : ℕ, ¬ (∀ j : ℕ, rep (π (k₀ + j)) = none) := fun k₀ hnone ↦ by
    have hgrow : ∀ j : ℕ, depth (π (k₀ + j)) = depth (π k₀) + j := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hed := hπedge' (k₀ + j); simp only [hnone j, Option.getD_none] at hed
        rw [← Nat.add_assoc, hdedge hed, ih]; omega
    have h2 := Finset.le_sup (f := depth) (Finset.mem_univ (π (k₀ + (maxD + 1))))
    have h1 := hgrow (maxD + 1); omega
  have hact_all : ∀ k : ℕ, active (π k) = true := fun k ↦ by
    cases hk : active (π k) with
    | true => rfl
    | false =>
      exfalso; refine h_no_inf_none k fun j ↦ ?_
      have hstay : ∀ m : ℕ, active (π (k + m)) = false := fun m ↦ by
        induction m with
        | zero => simpa using hk
        | succ m ih =>
          have hnb : ¬ D.IsBud (π (k + m)) := fun hb ↦ by rw [hbud_act _ hb] at ih; cases ih
          have hrn : rep (π (k + m)) = none := by
            cases hr : rep (π (k + m)) with
            | none => rfl | some c => exact absurd (hrep _ c hr).1 hnb
          have hed := hπedge' (k + m); simp only [hrn, Option.getD_none] at hed
          cases hnext : active (π (k + (m + 1))) with
          | false => rfl
          | true => rw [← Nat.add_assoc] at hnext; have hp := (htrace _ _ hed hnext).1; simp_all
      cases hr : rep (π (k + j)) with
      | none => rfl
      | some c => have hb := hbud_act _ (hrep _ c hr).1; rw [hstay j] at hb; cases hb
  have hval_src : ∀ i : ℕ, val ((rep (π i)).getD (π i)) = val (π i) := fun i ↦ by
    cases hr : rep (π i) with | none => rfl | some c => exact (hrep _ c hr).2.2.2.2
  have hshift : (fun i : ℕ ↦ π (0 + i)) = π := funext fun i ↦ by rw [Nat.zero_add]
  refine ⟨0, fun i ↦ val (π i), ?_⟩
  rw [hshift]
  refine ⟨fun i ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨_, app, tag, happ, htag, hs⟩ := htrace _ _ (hπedge' i) (hact_all (i + 1))
    rw [hval_src i] at hs; refine ⟨app, tag, (hruleApp_eq (π i)).trans happ, ?_, hs⟩
    change D.edgeTag (if D.ruleApp _ = none then _ else _) _ = some tag; rwa [hsrc]
  · have hex : ∃ j : ℕ, rep (π (m + j)) ≠ none := by
      by_contra hall; push Not at hall; exact h_no_inf_none m hall
    obtain ⟨j, hj⟩ := hex; obtain ⟨c, hrc⟩ := Option.ne_none_iff_exists'.mp hj
    have hed := hπedge' (m + j); rw [hrc] at hed
    obtain ⟨app, tag, happ, htag, hs⟩ := hprog _ c hrc _ hed; rw [(hrep _ c hrc).2.2.2.2] at hs
    refine ⟨m + j, Nat.le_add_right m j, app, tag,
      (hruleApp_eq (π (m + j))).trans (by simpa [hrc] using happ), ?_, hs⟩
    change D.edgeTag (if D.ruleApp _ = none then _ else _) _ = some tag; rw [hsrc, hrc]; exact htag

private theorem TrackedDeriv.step_one_live {B : Set (FOIDSequent × FOFormula)} (app : RuleApp)
    {S₁ : FOIDSequent} (τ₀ τ₁ : FOFormula) (d₁ : TrackedDeriv B true S₁ τ₁)
    (htags : app.premTags = {.unary}) (hprem : app.premSequent .unary = some S₁)
    (htr : app.stepTrace .unary τ₀ τ₁) : TrackedDeriv B true app.conclusion τ₀ :=
  TrackedDeriv.step_raw app true τ₀ (fun _ ↦ true) (fun _ ↦ τ₁)
    (fun ⟨_, hm⟩ ↦ by
      rw [htags] at hm; obtain rfl := Finset.mem_singleton.mp hm
      rwa [Option.some.inj ((Option.some_get _).trans hprem)])
    (fun ⟨_, hm⟩ _ ↦ by
      rw [htags] at hm; obtain rfl := Finset.mem_singleton.mp hm; exact ⟨rfl, htr⟩)

private theorem TrackedDeriv.step_two_live {B : Set (FOIDSequent × FOFormula)} (app : RuleApp)
    {S₁ S₂ : FOIDSequent} (τ₀ τ₁ τ₂ : FOFormula)
    (d₁ : TrackedDeriv B true S₁ τ₁) (d₂ : TrackedDeriv B true S₂ τ₂)
    (htags : app.premTags = {.left, .right})
    (hL : app.premSequent .left = some S₁) (hR : app.premSequent .right = some S₂)
    (htrL : app.stepTrace .left τ₀ τ₁) (htrR : app.stepTrace .right τ₀ τ₂) :
    TrackedDeriv B true app.conclusion τ₀ := by
  refine TrackedDeriv.step_raw app true τ₀ (fun _ ↦ true)
    (fun c ↦ if c.1 = .left then τ₁ else τ₂) (fun ⟨_, hm⟩ ↦ ?_) (fun ⟨_, hm⟩ _ ↦ ?_) <;>
    (rw [htags] at hm; rcases Finset.mem_insert.mp hm with rfl | hcR)
  · dsimp only; rw [Option.some.inj ((Option.some_get _).trans hL),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact d₁
  · obtain rfl := Finset.mem_singleton.mp hcR; dsimp only
    rwa [Option.some.inj ((Option.some_get _).trans hR), ite_eq_right_iff.mpr (by nofun)]
  · exact ⟨rfl, by simpa using htrL⟩
  · obtain rfl := Finset.mem_singleton.mp hcR; exact ⟨rfl, by simpa using htrR⟩

private theorem TrackedDeriv.wk {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {Γ Δ Γ' Δ' : Finset FOFormula} {τ₀ : FOFormula}
    (d : TrackedDeriv B true ⟨Φ, Γ', Δ'⟩ τ₀) (hΓ : Γ' ⊆ Γ) (hΔ : Δ' ⊆ Δ) (hτ : τ₀ ∈ Γ' ∪ Δ') :
    TrackedDeriv B true ⟨Φ, Γ, Δ⟩ τ₀ :=
  TrackedDeriv.step_one_live (.wk Φ Γ Δ Γ' Δ' hΓ hΔ) τ₀ τ₀ d rfl rfl
    ⟨(Finset.mem_union.mp hτ).elim (fun h ↦ Finset.mem_union_left _ (hΓ h))
      (fun h ↦ Finset.mem_union_right _ (hΔ h)), hτ, rfl⟩

private theorem TrackedDeriv.cut_rhs_alpha {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} {φ₁ φ₂ τ₀ : FOFormula} (hτ : τ₀ ∈ Γ ∪ Δ)
    (hα : AlphaEquiv φ₁ φ₂) (d : TrackedDeriv B true ⟨Φ, Γ, insert φ₁ Δ⟩ τ₀) :
    TrackedDeriv B true ⟨Φ, Γ, insert φ₂ Δ⟩ τ₀ := by
  have hτ2 : τ₀ ∈ Γ ∪ insert φ₂ Δ := by
    simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto
  refine TrackedDeriv.step_raw (.cut Φ Γ (insert φ₂ Δ) φ₁) true τ₀
    (fun c ↦ decide (c.1 = .left)) (fun _ ↦ τ₀) (fun ⟨tag, hm⟩ ↦ ?_)
    (fun _ hc ↦ by rw [of_decide_eq_true hc]; exact ⟨rfl, hτ2, rfl⟩)
  cases tag with
  | left =>
    exact d.wk Finset.Subset.rfl (Finset.insert_subset_insert φ₁ (Finset.subset_insert _ _))
      (by simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto)
  | right => exact TrackedDeriv.of_pureFOProves (B := B) τ₀ (hα.pureFOProves Φ Γ Δ).1
  | unary | caseRule _ => simp [RuleApp.premTags] at hm

private theorem TrackedDeriv.cut_rhs_alpha_singleton {B : Set (FOIDSequent × FOFormula)}
    {Φ : FOIDDef} {Γ : Finset FOFormula} {φ₁ φ₂ τ₀ : FOFormula} (hτ : τ₀ ∈ Γ)
    (hα : AlphaEquiv φ₁ φ₂) (d : TrackedDeriv B true ⟨Φ, Γ, {φ₁}⟩ τ₀) :
    TrackedDeriv B true ⟨Φ, Γ, {φ₂}⟩ τ₀ := by
  rw [← insert_empty_eq] at d ⊢
  exact TrackedDeriv.cut_rhs_alpha (Finset.mem_union_left _ hτ) hα d

private theorem TrackedDeriv.cut_lhs_alpha {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} {φ₁ φ₂ τ₀ : FOFormula} (hτ : τ₀ ∈ Γ ∪ Δ)
    (hα : AlphaEquiv φ₂ φ₁) (d : TrackedDeriv B true ⟨Φ, insert φ₁ Γ, Δ⟩ τ₀) :
    TrackedDeriv B true ⟨Φ, insert φ₂ Γ, Δ⟩ τ₀ := by
  have hτ2 : τ₀ ∈ insert φ₂ Γ ∪ Δ := by
    simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto
  refine TrackedDeriv.step_raw (.cut Φ (insert φ₂ Γ) Δ φ₁) true τ₀
    (fun c ↦ decide (c.1 = .right)) (fun _ ↦ τ₀) (fun ⟨tag, hm⟩ ↦ ?_)
    (fun _ hc ↦ by rw [of_decide_eq_true hc]; exact ⟨rfl, hτ2, rfl⟩)
  cases tag with
  | left => exact TrackedDeriv.of_pureFOProves (B := B) τ₀ (hα.pureFOProves Φ Γ Δ).1
  | right =>
    exact d.wk (Finset.insert_subset_insert φ₁ (Finset.subset_insert _ _)) Finset.Subset.rfl
      (by simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto)
  | unary | caseRule _ => simp [RuleApp.premTags] at hm

private theorem TrackedDeriv.step_impL_left {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} {φ ψ τ₀ : FOFormula} (hτ : τ₀ ∈ Γ ∪ Δ)
    (dL : TrackedDeriv B true ⟨Φ, Γ, insert φ Δ⟩ τ₀) (dR : PureFOProves ⟨Φ, insert ψ Γ, Δ⟩) :
    TrackedDeriv B true ⟨Φ, insert (φ.imp ψ) Γ, Δ⟩ τ₀ := by
  refine TrackedDeriv.step_raw (.impL Φ Γ Δ φ ψ) true τ₀
    (fun c ↦ decide (c.1 = .left)) (fun _ ↦ τ₀) (fun ⟨tag, hm⟩ ↦ ?_) (fun _ hc ↦ ?_)
  · cases tag with
    | left => exact dL | right => exact TrackedDeriv.of_pureFOProves τ₀ dR
    | unary | caseRule _ => simp [RuleApp.premTags] at hm
  · rw [of_decide_eq_true hc]
    exact ⟨rfl, by simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto,
      by simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto, Or.inr ⟨hτ, rfl⟩⟩

/-! ### Polarized Induction-Hypothesis Replacement Construction -/

/-- Universally closed rule-implication formula
$\forall \bar{y} : \psi[\mathrm{IH}_\Pi /^+ \Pi] \Rightarrow \mathrm{IH}_Q(\bar{s})$ associated
with a definitional rule $r = (\forall \bar{y} : Q(\bar{s}) \leftarrow \psi)$ (`app-relation.tex`
line 45). -/
def IndRuleInstance.ruleImp (inst : IndRuleInstance) (r : DefRule) : FOFormula :=
  FOFormula.allList r.vars
    (.imp (r.body.substPosIH inst.indPreds inst.ihOf)
      ((inst.ihOf r.headPred).applyTerms r.headArgs))

/-- Finite set $\mathcal{M}$ of universally closed rule implications for rules in $\Phi$ defining
predicates in $\Pi$ (`app-relation.tex` line 45). -/
def IndRuleInstance.ruleImps (inst : IndRuleInstance) : Finset FOFormula :=
  (inst.defn.filter fun r ↦ r.headPred ∈ inst.indPreds).image inst.ruleImp

/-- Polarized replacement sequent
$\Phi, \mathcal{M}, \varphi \vdash \varphi[\mathrm{IH}_\Pi /^+ \Pi]$ (`pol = true`) or
$\Phi, \mathcal{M}, \varphi[\mathrm{IH}_\Pi /^- \Pi] \vdash \varphi$ (`pol = false`)
(`app-relation.tex` line 80). -/
def IndRuleInstance.polarSequent (inst : IndRuleInstance) (pol : Bool) (φ : FOFormula) :
    FOIDSequent :=
  if pol = true then
    ⟨inst.defn, insert φ inst.ruleImps, {φ.substPosIH inst.indPreds inst.ihOf}⟩
  else
    ⟨inst.defn, insert (φ.substNegIH inst.indPreds inst.ihOf) inst.ruleImps, {φ}⟩

private def instBaseAvoid (inst : IndRuleInstance) : Finset ObjSym :=
  inst.defn.freeObjs ∪ freeObjsFinset inst.ruleImps ∪
    (inst.indPreds.biUnion fun R ↦ (inst.ihOf R).freeObjs ∪ (inst.ihOf R).form.freeObjs ∪
      (List.ofFn (inst.ihOf R).params).toFinset)

/-- Canonical fresh object-symbol tuple $\bar{z}_Q$ of length $\mathsf{ar}(Q)$ associated with
each predicate $Q$ (`app-relation.tex` line 46). -/
def IndRuleInstance.canonVars (inst : IndRuleInstance) (Q : PredSym) : Fin Q.arity → ObjSym :=
  fun i ↦ (instBaseAvoid inst).sup id + 1 + i.1

private theorem canonVars_injective (inst : IndRuleInstance) (Q : PredSym) :
    Function.Injective (inst.canonVars Q) := fun _ _ hij ↦ Fin.ext (Nat.add_left_cancel hij)

private theorem canonVars_not_mem_baseAvoid (inst : IndRuleInstance) (Q : PredSym)
    (i : Fin Q.arity) : inst.canonVars Q i ∉ instBaseAvoid inst := fun hm ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (Finset.le_sup (f := id) hm))

private def seenCompanions (inst : IndRuleInstance) (seen : Finset PredSym) :
    Set (FOIDSequent × FOFormula) :=
  { p | ∃ Q ∈ seen,
    let zTerms := fun i ↦ FOTerm.var (inst.canonVars Q i)
    p = (inst.polarSequent true (.atom Q zTerms), .atom Q zTerms) }

private theorem substMapOfLists_of_not_mem {xs : List ObjSym} {ts : List FOTerm} {z : ObjSym}
    (hz : z ∉ xs) : substMapOfLists xs ts z = .var z := by
  induction xs generalizing ts with
  | nil => rfl
  | cons x xs ih =>
    cases ts with
    | nil => rfl
    | cons _ _ => simp [substMapOfLists, show z ≠ x from fun h ↦ hz (h ▸ List.mem_cons_self),
        ih fun hm ↦ hz (List.mem_cons_of_mem x hm)]

private theorem substMapOfLists_ofFn_comp {k : ℕ} (ps : Fin k → ObjSym) (us : Fin k → FOTerm)
    (σ : ObjSym → FOTerm) (z : ObjSym) (hz : z ∉ List.ofFn ps → σ z = .var z) :
    (substMapOfLists (List.ofFn ps) (List.ofFn us) z).simulSubst σ =
      substMapOfLists (List.ofFn ps) (List.ofFn fun i ↦ (us i).simulSubst σ) z := by
  suffices ∀ (xs : List ObjSym) (ts : List FOTerm), xs.length = ts.length →
      (z ∉ xs → σ z = .var z) → (substMapOfLists xs ts z).simulSubst σ =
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
      by_cases hzx : z = x; · simp [substMapOfLists, hzx]
      simp only [substMapOfLists, List.map_cons, hzx, ↓reduceIte]
      exact ih ts (Nat.succ.inj hlen) fun hn ↦
        hz0 fun hm ↦ (List.eq_or_mem_of_mem_cons hm).elim hzx hn

private theorem trackedDeriv_subst_fresh_vars (inst : IndRuleInstance)
    {B : Set (FOIDSequent × FOFormula)} {R : PredSym} (hR : R ∈ inst.indPreds)
    (xs : Fin R.arity → ObjSym) (hxs_inj : Function.Injective xs)
    (hxs_Φ : ∀ i, xs i ∉ inst.defn.freeObjs) (hxs_M : ∀ i, xs i ∉ freeObjsFinset inst.ruleImps)
    (hxs_ih : ∀ i, xs i ∉ (inst.ihOf R).form.freeObjs)
    (ts : Fin R.arity → FOTerm) (hxs_ts : ∀ i j, xs i ∉ (ts j).freeObjs)
    (d₀ : TrackedDeriv B true (inst.polarSequent true (.atom R fun i ↦ .var (xs i)))
      (.atom R fun i ↦ .var (xs i))) :
    TrackedDeriv B true (inst.polarSequent true (.atom R ts)) (.atom R ts) := by
  let ih := inst.ihOf R
  let tup (m : ℕ) (j : Fin R.arity) : FOTerm := if j.1 < m then ts j else .var (xs j)
  suffices ∀ m ≤ R.arity, TrackedDeriv B true
      ⟨inst.defn, insert (.atom R (tup m)) inst.ruleImps, {ih.applyTerms (tup m)}⟩
      (.atom R (tup m)) by
    have hfull : tup R.arity = ts := funext fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.2 h
    simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH, hR, ih, hfull]
      using this R.arity le_rfl
  intro m hm; induction m with
  | zero =>
    have h0 : tup 0 = fun i ↦ .var (xs i) := funext fun j ↦ by simp [tup]
    simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH, hR, ih, h0] using d₀
  | succ m ihm =>
    have hm_lt : m < R.arity := Nat.lt_of_succ_le hm
    let idx : Fin R.arity := ⟨m, hm_lt⟩; have d_prev := ihm (Nat.le_of_lt hm_lt)
    have htup : (fun j ↦ (tup m j).subst (xs idx) (ts idx)) = tup (m + 1) := funext fun j ↦ by
      by_cases hj1 : j.1 < m
      · simp only [tup, hj1, show j.1 < m + 1 by omega, ↓reduceIte]
        exact FOTerm.subst_of_not_mem_freeObjs (hxs_ts idx j) (ts idx)
      · by_cases hje : j.1 = m
        · subst hje; dsimp [idx, tup]; simp
        · simp [tup, hj1, show ¬ j.1 < m + 1 by omega,
            show xs j ≠ xs idx from fun h ↦ hje (congrArg Fin.val (hxs_inj h))]
    have hatom : (FOFormula.atom R (tup m)).subst (xs idx) (ts idx) = .atom R (tup (m + 1)) := by
      simp [FOFormula.subst_atom, htup]
    have hΓ : substFinset (insert (.atom R (tup m)) inst.ruleImps) (xs idx) (ts idx) =
        insert (.atom R (tup (m + 1))) inst.ruleImps := by
      rw [substFinset, Finset.image_insert, ← substFinset,
        substFinset_of_not_mem_freeObjs (hxs_M idx), hatom]
    have d_sub : TrackedDeriv B true ⟨inst.defn, insert (.atom R (tup (m + 1))) inst.ruleImps,
        {(ih.applyTerms (tup m)).subst (xs idx) (ts idx)}⟩ (.atom R (tup (m + 1))) := by
      have d := TrackedDeriv.step_one_live
        (.subst inst.defn (insert (.atom R (tup m)) inst.ruleImps)
          {ih.applyTerms (tup m)} (xs idx) (ts idx) (hxs_Φ idx))
        (.atom R (tup (m + 1))) (.atom R (tup m)) d_prev rfl rfl
        ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), hatom.symm⟩
      dsimp only [RuleApp.conclusion] at d; rwa [hΓ, substFinset, Finset.image_singleton] at d
    refine TrackedDeriv.cut_rhs_alpha_singleton (Finset.mem_insert_self _ _) ?_ d_sub
    rw [IndHyp.applyTerms_def, IndHyp.applyTerms_def, FOFormula.subst]
    refine alphaEquiv_simulSubst_comp ih.form _ _ _ fun z hz ↦ ?_
    have hzx : z ≠ xs idx := fun h ↦ hxs_ih idx (h ▸ hz)
    exact (substMapOfLists_ofFn_comp ih.params (tup m)
      (Function.update FOTerm.var (xs idx) (ts idx)) z
      fun _ ↦ Function.update_of_ne hzx _ _).trans (by
        rw [show (fun i ↦ (tup m i).simulSubst (Function.update FOTerm.var (xs idx) (ts idx))) =
          tup (m + 1) from htup])

private theorem trackedDeriv_atom_of_canon (inst : IndRuleInstance)
    {B : Set (FOIDSequent × FOFormula)} {R : PredSym} (hR : R ∈ inst.indPreds)
    (ss : Fin R.arity → FOTerm)
    (d₀ : TrackedDeriv B true (inst.polarSequent true (.atom R fun i ↦ .var (inst.canonVars R i)))
      (.atom R fun i ↦ .var (inst.canonVars R i))) :
    TrackedDeriv B true (inst.polarSequent true (.atom R ss)) (.atom R ss) := by
  let avoidWs : Finset ObjSym := instBaseAvoid inst ∪
    (Finset.univ.biUnion fun j ↦ (ss j).freeObjs) ∪ Finset.univ.image (inst.canonVars R)
  let ws : Fin R.arity → ObjSym := fun i ↦ avoidWs.sup id + 1 + i.1
  have hws : ∀ i, ws i ∉ avoidWs := fun i hm ↦ Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)) (Finset.le_sup (f := id) hm))
  have hc := canonVars_not_mem_baseAvoid inst R
  have hih : (inst.ihOf R).form.freeObjs ⊆ instBaseAvoid inst := fun z hz ↦ Finset.mem_union_right
    _ (Finset.mem_biUnion.mpr ⟨R, hR, Finset.mem_union_left _ (Finset.mem_union_right _ hz)⟩)
  have d₁ := trackedDeriv_subst_fresh_vars inst hR (inst.canonVars R) (canonVars_injective inst R)
    (fun i hm ↦ hc i (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    (fun i hm ↦ hc i (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
    (fun i hm ↦ hc i (hih hm)) (fun j ↦ .var (ws j)) (fun i j hm ↦ by
      simp only [FOTerm.freeObjs_var, Finset.mem_singleton] at hm
      exact hws j (hm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    d₀
  exact trackedDeriv_subst_fresh_vars inst hR ws (fun _ _ hij ↦ Fin.ext (Nat.add_left_cancel hij))
    (fun i hm ↦ hws i (by simp [avoidWs, instBaseAvoid, hm]))
    (fun i hm ↦ hws i (by simp [avoidWs, instBaseAvoid, hm]))
    (fun i hm ↦ hws i (Finset.mem_union_left _ (Finset.mem_union_left _ (hih hm)))) ss
    (fun i j hm ↦ hws i (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hm⟩)))) d₁

private theorem substPair_of_not_mem_freeObjs {χ : FOFormula} {u v : ObjSym}
    (hu : u ∉ χ.freeObjs) (hv : v ∉ χ.freeObjs) (a b : FOTerm) : χ.substPair u a v b = χ := by
  rw [FOFormula.substPair_def]
  refine (FOFormula.simulSubst_congr_freeObjs fun z hz ↦ ?_).trans χ.simulSubst_var
  simp [substPairMap, show z ≠ u from fun h ↦ hu (h ▸ hz), show z ≠ v from fun h ↦ hv (h ▸ hz)]

private theorem substPairFinset_of_not_mem_freeObjs {Γ : Finset FOFormula} {u v : ObjSym}
    (hu : u ∉ freeObjsFinset Γ) (hv : v ∉ freeObjsFinset Γ) (a b : FOTerm) :
    substPairFinset Γ u a v b = Γ := by
  ext φ; simp only [mem_substPairFinset]
  refine ⟨fun ⟨ψ, hψ, h⟩ ↦ ?_, fun hφ ↦ ⟨φ, hφ, substPair_of_not_mem_freeObjs
    (fun hm ↦ hu (mem_freeObjsFinset.mpr ⟨φ, hφ, hm⟩))
    (fun hm ↦ hv (mem_freeObjsFinset.mpr ⟨φ, hφ, hm⟩)) a b⟩⟩
  rwa [← h, substPair_of_not_mem_freeObjs (fun hm ↦ hu (mem_freeObjsFinset.mpr ⟨ψ, hψ, hm⟩))
    (fun hm ↦ hv (mem_freeObjsFinset.mpr ⟨ψ, hψ, hm⟩)) a b]

private theorem trackedDeriv_caseAuxEqs (inst : IndRuleInstance)
    {B : Set (FOIDSequent × FOFormula)} {Q : PredSym} (r : DefRule) (hrQ : r.headPred = Q)
    (ys : List ObjSym) :
    let zTerms : Fin Q.arity → FOTerm := fun i ↦ .var (inst.canonVars Q i)
    let σ := substMapOfLists r.vars (ys.map FOTerm.var)
    let sTerms : Fin Q.arity → FOTerm := fun i ↦
      (r.headArgs (i.cast (congrArg PredSym.arity hrQ).symm)).simulSubst σ
    let ψ_y := r.instBody (ys.map FOTerm.var)
    TrackedDeriv B true ⟨inst.defn, insert ψ_y inst.ruleImps, {(inst.ihOf Q).applyTerms sTerms}⟩
      ψ_y →
    TrackedDeriv B true
      (casePremise inst.defn inst.ruleImps {(inst.ihOf Q).applyTerms zTerms} zTerms r hrQ ys)
      ψ_y := by
  intro zTerms σ sTerms ψ_y d_end
  let ih := inst.ihOf Q; let Γfull := insert ψ_y (inst.ruleImps ∪ caseAuxEqs zTerms r hrQ ys)
  let eqT (m : ℕ) (j : Fin Q.arity) : FOTerm := if j.1 < m then sTerms j else zTerms j
  suffices ∀ k : ℕ,
      TrackedDeriv B true ⟨inst.defn, Γfull, {ih.applyTerms (eqT (Q.arity - k))}⟩ ψ_y by
    have h0 : eqT (Q.arity - Q.arity) = zTerms := funext fun j ↦ by simp [eqT]
    have h1 := this Q.arity; rw [h0] at h1; exact h1
  intro k; induction k with
  | zero =>
    rw [show eqT (Q.arity - 0) = sTerms from funext fun j ↦
      ite_eq_left_iff.mpr fun h ↦ absurd j.2 h]
    exact d_end.wk (Finset.insert_subset_insert _ Finset.subset_union_left) Finset.Subset.rfl
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  | succ k ihk =>
    by_cases hk_le : k + 1 ≤ Q.arity
    · set m := Q.arity - (k + 1); have hm_lt : m < Q.arity := by omega
      have d_next : TrackedDeriv B true ⟨inst.defn, Γfull, {ih.applyTerms (eqT (m + 1))}⟩ ψ_y := by
        rwa [← show Q.arity - k = m + 1 by omega]
      let idx : Fin Q.arity := ⟨m, hm_lt⟩; let t := zTerms idx; let s := sTerms idx
      let avoidUV : Finset ObjSym := inst.defn.freeObjs ∪ freeObjsFinset Γfull ∪ ih.form.freeObjs ∪
        (Finset.univ.biUnion fun j : Fin Q.arity ↦ (zTerms j).freeObjs ∪ (sTerms j).freeObjs)
      let u : ObjSym := avoidUV.sup id + 1; let v : ObjSym := avoidUV.sup id + 2
      have hu_not : u ∉ avoidUV := fun hm ↦
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hm))
      have hv_not : v ∉ avoidUV := fun hm ↦ Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) (Finset.le_sup (f := id) hm))
      let midT : Fin Q.arity → FOTerm := Function.update (eqT m) idx (.var u)
      have hmid_pair : ∀ (a b : FOTerm), (fun j ↦ (midT j).simulSubst (substPairMap u a v b)) =
          Function.update (eqT m) idx a := fun a b ↦ funext fun j ↦ by
        by_cases hj : j = idx; · subst hj; simp [midT]
        have hsub : (eqT m j).freeObjs ⊆ avoidUV := fun z hz ↦ Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by
            by_cases hjm : j.1 < m <;> simp only [eqT, hjm, ↓reduceIte] at hz
            exacts [Finset.mem_union_right _ hz, Finset.mem_union_left _ hz]⟩)
        simp only [midT, Function.update_of_ne hj]
        refine (FOTerm.simulSubst_congr_freeObjs fun z hz ↦ ?_).trans (eqT m j).simulSubst_var
        simp [substPairMap, show z ≠ u from fun h ↦ hu_not (hsub (h ▸ hz)),
          show z ≠ v from fun h ↦ hv_not (hsub (h ▸ hz))]
      have hα_pair : ∀ (a b : FOTerm), AlphaEquiv ((ih.applyTerms midT).substPair u a v b)
          (ih.applyTerms (Function.update (eqT m) idx a)) := fun a b ↦ by
        rw [IndHyp.applyTerms_def, IndHyp.applyTerms_def, FOFormula.substPair_def]
        refine alphaEquiv_simulSubst_comp ih.form _ _ _ fun z hz ↦ ?_
        have hzu : z ≠ u :=
          fun h ↦ hu_not (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hz)))
        have hzv : z ≠ v :=
          fun h ↦ hv_not (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hz)))
        exact (substMapOfLists_ofFn_comp ih.params midT (substPairMap u a v b) z
          fun _ ↦ by simp [substPairMap, hzu, hzv]).trans (by rw [hmid_pair a b])
      have hupd_t : Function.update (eqT m) idx t = eqT m := funext fun j ↦ by
        by_cases hj : j = idx; · subst hj; simp [idx, eqT, t]
        · exact Function.update_of_ne hj _ _
      have hupd_s : Function.update (eqT m) idx s = eqT (m + 1) := funext fun j ↦ by
        by_cases hj : j = idx; · subst hj; simp [idx, eqT, s]
        · simp [Function.update_of_ne hj, eqT,
            show (j.1 < m) ↔ (j.1 < m + 1) by have : j.1 ≠ m := fun h ↦ hj (Fin.ext h); omega]
      have hΓ_u : u ∉ freeObjsFinset Γfull := fun hm ↦
        hu_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
      have hΓ_v : v ∉ freeObjsFinset Γfull := fun hm ↦
        hv_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
      have hψ_u : u ∉ ψ_y.freeObjs :=
        fun hm ↦ hΓ_u (mem_freeObjsFinset.mpr ⟨ψ_y, Finset.mem_insert_self _ _, hm⟩)
      have hψ_v : v ∉ ψ_y.freeObjs :=
        fun hm ↦ hΓ_v (mem_freeObjsFinset.mpr ⟨ψ_y, Finset.mem_insert_self _ _, hm⟩)
      let Δmid : Finset FOFormula := {ih.applyTerms midT}
      have hΓ_st := substPairFinset_of_not_mem_freeObjs hΓ_u hΓ_v s t
      have hΓ_ts := substPairFinset_of_not_mem_freeObjs hΓ_u hΓ_v t s
      have heq_mem : FOFormula.eq t s ∈ Γfull :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_caseAuxEqs.mpr ⟨idx, rfl⟩))
      have d_prem : TrackedDeriv B true
          ⟨inst.defn, substPairFinset Γfull u s v t, substPairFinset Δmid u s v t⟩ ψ_y := by
        rw [hΓ_st, show substPairFinset Δmid u s v t = {(ih.applyTerms midT).substPair u s v t}
          from by simp [Δmid, substPairFinset]]
        exact TrackedDeriv.cut_rhs_alpha_singleton (Finset.mem_insert_self _ _)
          (hupd_s ▸ (hα_pair s t).symm) d_next
      have d_eq := TrackedDeriv.step_one_live
        (.eqL inst.defn Γfull Δmid u v t s
          (fun hm ↦ hu_not (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hm))))
          (fun hm ↦ hv_not (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))))
        ψ_y ψ_y d_prem rfl rfl
        ⟨by rw [hΓ_ts, Finset.insert_eq_of_mem heq_mem]
            exact Finset.mem_union_left _ (Finset.mem_insert_self _ _),
         by rw [hΓ_st]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _),
         ψ_y, u, v, (substPair_of_not_mem_freeObjs hψ_u hψ_v t s).symm,
         (substPair_of_not_mem_freeObjs hψ_u hψ_v s t).symm⟩
      dsimp only [RuleApp.conclusion] at d_eq
      rw [hΓ_ts, Finset.insert_eq_of_mem heq_mem, show substPairFinset Δmid u t v s =
        {(ih.applyTerms midT).substPair u t v s} from by simp [Δmid, substPairFinset]] at d_eq
      exact TrackedDeriv.cut_rhs_alpha_singleton (Finset.mem_insert_self _ _)
        (hupd_t ▸ hα_pair t s) d_eq
    · rwa [show Q.arity - (k + 1) = Q.arity - k by omega]

private theorem substMapOfLists_vars_freeObjs {xs ys : List ObjSym} (hlen : ys.length = xs.length)
    (z : ObjSym) : (∃ y ∈ ys, substMapOfLists xs (ys.map FOTerm.var) z = .var y) ∨
      (z ∉ xs ∧ substMapOfLists xs (ys.map FOTerm.var) z = .var z) := by
  induction xs generalizing ys with
  | nil => exact Or.inr ⟨by simp, rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      by_cases hzx : z = x; · exact Or.inl ⟨y, List.mem_cons_self, by simp [substMapOfLists, hzx]⟩
      simp only [List.map_cons, substMapOfLists, hzx, ↓reduceIte]
      rcases ih (Nat.succ.inj hlen) with ⟨y', hy', heq⟩ | ⟨hnot, heq⟩
      · exact Or.inl ⟨y', List.mem_cons_of_mem y hy', heq⟩
      · exact Or.inr ⟨fun hm ↦ (List.eq_or_mem_of_mem_cons hm).elim hzx hnot, heq⟩

private theorem not_mem_freeObjs_allList_of_mem {xs : List ObjSym} {θ : FOFormula} {x : ObjSym}
    (hx : x ∈ xs) : x ∉ (FOFormula.allList xs θ).freeObjs := by
  induction xs with
  | nil => cases hx
  | cons u xs ih =>
    rcases List.eq_or_mem_of_mem_cons hx with rfl | hmem; · exact Finset.notMem_erase x _
    simp only [FOFormula.allList_cons, FOFormula.freeObjs_all]
    exact fun hm ↦ ih hmem (Finset.mem_of_mem_erase hm)

private theorem subst_allList_of_disjoint {xs : List ObjSym} {θ : FOFormula} {x : ObjSym}
    {t : FOTerm} (hx : x ∉ xs) (ht : ∀ u ∈ xs, u ∉ t.freeObjs) :
    (FOFormula.allList xs θ).subst x t = FOFormula.allList xs (θ.subst x t) := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    simp only [FOFormula.allList_cons]
    rw [FOFormula.subst_all_of_not_mem (fun h : u = x ↦ hx (h ▸ List.mem_cons_self))
        (Or.inl (ht u List.mem_cons_self)),
      ih (fun hm ↦ hx (List.mem_cons_of_mem u hm)) (fun v hv ↦ ht v (List.mem_cons_of_mem u hv))]

private theorem trackedDeriv_allList_inst {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} {τ₀ : FOFormula} (hτ : τ₀ ∈ Γ ∪ Δ)
    (xs : List ObjSym) (θ : FOFormula) (σ : ObjSym → FOTerm)
    (hf : ∀ x ∈ xs, ∀ z ∈ xs, x ∉ (σ z).freeObjs)
    (d : TrackedDeriv B true
      ⟨Φ, insert (θ.simulSubst fun z ↦ if z ∈ xs then σ z else .var z) Γ, Δ⟩ τ₀) :
    TrackedDeriv B true ⟨Φ, insert (FOFormula.allList xs θ) Γ, Δ⟩ τ₀ := by
  induction xs generalizing θ with
  | nil =>
    simpa [show (fun z ↦ if z ∈ ([] : List ObjSym) then σ z else .var z) = FOTerm.var from
      funext fun _ ↦ rfl] using d
  | cons x xs ih =>
    have hf_sub : ∀ u ∈ xs, ∀ z ∈ xs, u ∉ (σ z).freeObjs := fun u hu z hz ↦
      hf u (List.mem_cons_of_mem x hu) z (List.mem_cons_of_mem x hz)
    have hstep : ∀ d_prem : TrackedDeriv B true
        ⟨Φ, insert ((FOFormula.allList xs θ).subst x (σ x)) Γ, Δ⟩ τ₀,
        TrackedDeriv B true ⟨Φ, insert (FOFormula.allList (x :: xs) θ) Γ, Δ⟩ τ₀ := fun d_prem ↦
      TrackedDeriv.step_one_live (.allL Φ Γ Δ x (FOFormula.allList xs θ) (σ x)) τ₀ τ₀ d_prem rfl
        rfl ⟨by simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto,
         by simp only [Finset.mem_union, Finset.mem_insert] at hτ ⊢; tauto, Or.inr ⟨hτ, rfl⟩⟩
    by_cases hx : x ∈ xs
    · refine hstep ?_; rw [FOFormula.subst_of_not_mem_freeObjs
        (not_mem_freeObjs_allList_of_mem hx) (σ x)]
      have hfn : (fun z ↦ if z ∈ x :: xs then σ z else .var z) =
          (fun z ↦ if z ∈ xs then σ z else .var z) :=
        funext fun z ↦ by by_cases hzx : z = x <;> simp [hzx, hx]
      rw [hfn] at d; exact ih θ hf_sub d
    · refine hstep ?_
      rw [subst_allList_of_disjoint hx
        fun u hu ↦ hf u (List.mem_cons_of_mem x hu) x List.mem_cons_self]
      have hα : AlphaEquiv
          ((θ.subst x (σ x)).simulSubst fun z ↦ if z ∈ xs then σ z else .var z)
          (θ.simulSubst fun z ↦ if z ∈ x :: xs then σ z else .var z) := by
        rw [FOFormula.subst]; refine alphaEquiv_simulSubst_comp θ _ _ _ fun z _ ↦ ?_
        by_cases hzx : z = x
        · subst hzx; simp only [Function.update_self, List.mem_cons, true_or, ↓reduceIte]
          refine (FOTerm.simulSubst_congr_freeObjs fun w hw ↦ ?_).trans (σ z).simulSubst_var
          simp [show w ∉ xs from fun hwm ↦
            hf w (List.mem_cons_of_mem z hwm) z List.mem_cons_self hw]
        · simp [hzx]
      exact ih (θ.subst x (σ x)) hf_sub (TrackedDeriv.cut_lhs_alpha hτ hα d)

private theorem trackedDeriv_inst_ruleImp (inst : IndRuleInstance)
    {B : Set (FOIDSequent × FOFormula)} {Q : PredSym} (hQ : Q ∈ inst.indPreds)
    (r : DefRule) (hr : r ∈ inst.defn) (hrQ : r.headPred = Q)
    (ys : List ObjSym) (hlen : ys.length = r.vars.length)
    (hys_disj : ∀ x ∈ r.vars, ∀ y ∈ ys, x ≠ y) :
    let σ := substMapOfLists r.vars (ys.map FOTerm.var)
    let sTerms : Fin Q.arity → FOTerm := fun i ↦
      (r.headArgs (i.cast (congrArg PredSym.arity hrQ).symm)).simulSubst σ
    let ψ_y := r.instBody (ys.map FOTerm.var)
    TrackedDeriv B true (inst.polarSequent true ψ_y) ψ_y →
    TrackedDeriv B true
      ⟨inst.defn, insert ψ_y inst.ruleImps, {(inst.ihOf Q).applyTerms sTerms}⟩ ψ_y := by
  subst hrQ; intro σ sTerms ψ_y d_body
  have hmem_M : inst.ruleImp r ∈ inst.ruleImps :=
    Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hQ⟩, rfl⟩
  rw [← show insert (inst.ruleImp r) (insert ψ_y inst.ruleImps) = insert ψ_y inst.ruleImps by
    rw [Finset.insert_comm, Finset.insert_eq_of_mem hmem_M]]
  have hψ_mem : ψ_y ∈ insert ψ_y inst.ruleImps ∪ {(inst.ihOf r.headPred).applyTerms sTerms} :=
    Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hf_σ : ∀ x ∈ r.vars, ∀ z ∈ r.vars, x ∉ (σ z).freeObjs := fun x hx z hz ↦ by
    rcases substMapOfLists_vars_freeObjs hlen z with ⟨y, hy, heq⟩ | ⟨hnot, _⟩
    · dsimp only [σ]; rw [heq]; simp [hys_disj x hx y hy]
    · exact False.elim (hnot hz)
  have hσ_restrict : (fun z ↦ if z ∈ r.vars then σ z else .var z) = σ := by
    funext z; by_cases hz : z ∈ r.vars <;> simp [hz, σ, substMapOfLists_of_not_mem]
  let θ := FOFormula.imp (r.body.substPosIH inst.indPreds inst.ihOf)
    ((inst.ihOf r.headPred).applyTerms r.headArgs)
  refine trackedDeriv_allList_inst hψ_mem r.vars θ σ hf_σ ?_; rw [hσ_restrict]
  have hσ_ihFree : ∀ z ∈ inst.indPreds.biUnion (fun R ↦ (inst.ihOf R).freeObjs), σ z = .var z :=
    fun z hz ↦ substMapOfLists_of_not_mem fun hzv ↦
      inst.fresh_rule_vars r hr hQ z hzv (Finset.mem_union_right _ hz)
  have hαL : AlphaEquiv ((r.body.substPosIH inst.indPreds inst.ihOf).simulSubst σ)
      (ψ_y.substPosIH inst.indPreds inst.ihOf) :=
    alphaEquiv_substIH_simulSubst inst.indPreds inst.ihOf true r.body σ hσ_ihFree
  have hαR : AlphaEquiv (((inst.ihOf r.headPred).applyTerms r.headArgs).simulSubst σ)
      ((inst.ihOf r.headPred).applyTerms sTerms) := by
    rw [IndHyp.applyTerms_def, IndHyp.applyTerms_def]
    exact alphaEquiv_simulSubst_comp (inst.ihOf r.headPred).form _ _ _ fun z hz ↦
      substMapOfLists_ofFn_comp (inst.ihOf r.headPred).params r.headArgs σ z fun hz_not ↦
        hσ_ihFree z (Finset.mem_biUnion.mpr ⟨r.headPred, hQ, Finset.mem_filter.mpr ⟨hz, hz_not⟩⟩)
  refine TrackedDeriv.cut_lhs_alpha hψ_mem (by
    simp only [θ, FOFormula.simulSubst_imp]; exact AlphaEquiv.imp hαL hαR) ?_
  refine TrackedDeriv.step_impL_left hψ_mem ?_
    (PureFOProves.ax_mem (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _))
  exact (show TrackedDeriv B true ⟨inst.defn, insert ψ_y inst.ruleImps,
      {ψ_y.substPosIH inst.indPreds inst.ihOf}⟩ ψ_y by
      simpa [IndRuleInstance.polarSequent] using d_body).wk Finset.Subset.rfl
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))

private theorem alphaEquiv_subst_polar_var (PSet : Finset PredSym)
    (ihOf : (Q : PredSym) → IndHyp Q) (pol : Bool) (x w y : ObjSym) (ψ : FOFormula)
    (hw_ih : w ∉ PSet.biUnion fun Q ↦ (ihOf Q).freeObjs) (hw_fr : w = x ∨ w ∉ ψ.freeObjs) :
    AlphaEquiv (((ψ.subst x (.var w)).substIHByPolarity PSet ihOf pol).subst w (.var y))
      ((ψ.subst x (.var y)).substIHByPolarity PSet ihOf pol) :=
  (alphaEquiv_substIH_simulSubst PSet ihOf pol (ψ.subst x (.var w)) _
    fun z hz ↦ Function.update_of_ne (fun h : z = w ↦ hw_ih (h ▸ hz)) _ _).trans
    ((alphaEquiv_simulSubst_comp ψ _ _ _ fun z hz ↦ by
      by_cases hzx : z = x; · subst hzx; simp
      · simp [hzx, show z ≠ w from hw_fr.elim (fun h ↦ h ▸ hzx) (fun h heq ↦ h (heq ▸ hz))])
      |>.substIH PSet ihOf pol)

private theorem td_step1 {B : Set (FOIDSequent × FOFormula)} (app : RuleApp)
    {S₁ : FOIDSequent} {τ₀ τ₁ : FOFormula} (d : TrackedDeriv B true S₁ τ₁)
    (hp : app.premSequent .unary = some S₁) (ht : app.stepTrace .unary τ₀ τ₁)
    (htags : app.premTags = {.unary} := by rfl) : TrackedDeriv B true app.conclusion τ₀ :=
  TrackedDeriv.step_one_live app τ₀ τ₁ d htags hp ht

private theorem td_step2 {B : Set (FOIDSequent × FOFormula)} (app : RuleApp)
    {S₁ S₂ : FOIDSequent} {τ₀ τ₁ τ₂ : FOFormula}
    (d₁ : TrackedDeriv B true S₁ τ₁) (d₂ : TrackedDeriv B true S₂ τ₂)
    (hL : app.premSequent .left = some S₁) (hR : app.premSequent .right = some S₂)
    (htL : app.stepTrace .left τ₀ τ₁) (htR : app.stepTrace .right τ₀ τ₂)
    (htags : app.premTags = {.left, .right} := by rfl) :
    TrackedDeriv B true app.conclusion τ₀ :=
  TrackedDeriv.step_two_live app τ₀ τ₁ τ₂ d₁ d₂ htags hL hR htL htR

private theorem trackedDeriv_polar_neg {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {M : Finset FOFormula} {pol : Bool} {ψ θ : FOFormula}
    (dψ : TrackedDeriv B true
      ⟨Φ, insert (if !pol then ψ else θ) M, insert (if !pol then θ else ψ) ∅⟩ ψ) :
    TrackedDeriv B true ⟨Φ, insert (if pol then ψ.neg else θ.neg) M,
      {if pol then θ.neg else ψ.neg}⟩ ψ.neg := by
  cases pol <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at dψ ⊢
  · have d1 := (td_step1 (.negL Φ (insert ψ M) ∅ θ) dψ rfl
      ⟨Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Or.inr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), rfl⟩⟩).wk
      (Γ := insert ψ (insert θ.neg M)) (Δ := ∅)
      (fun x hx ↦ by simp only [Finset.mem_insert] at hx ⊢; tauto) Finset.Subset.rfl
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    simpa [RuleApp.conclusion] using td_step1 (.negR Φ (insert θ.neg M) ∅ ψ) d1 rfl
      ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_left _ (Finset.mem_insert_self _ _), Or.inl ⟨rfl, rfl⟩⟩
  · have d1 := (td_step1 (.negR Φ M {ψ} θ) (by simpa [insert_empty_eq] using dψ) rfl
      ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ψ)),
        Finset.mem_union_right _ (Finset.mem_singleton_self ψ),
        Or.inr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self ψ), rfl⟩⟩).wk
      Finset.Subset.rfl (Δ := insert ψ {θ.neg})
      (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ψ)))
    simpa [RuleApp.conclusion] using td_step1 (.negL Φ M {θ.neg} ψ) d1 rfl
      ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_self _ _), Or.inl ⟨rfl, rfl⟩⟩

private theorem trackedDeriv_polar_conj {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {M : Finset FOFormula} {a₁ a₂ b₁ b₂ a' b' : FOFormula}
    (da : TrackedDeriv B true ⟨Φ, insert a₁ M, insert a₂ ∅⟩ a')
    (db : TrackedDeriv B true ⟨Φ, insert b₁ M, insert b₂ ∅⟩ b')
    (htr : a₁ = a' ∧ b₁ = b' ∨ a₂ = a' ∧ b₂ = b') :
    TrackedDeriv B true ⟨Φ, insert (a₁.conj b₁) M, {a₂.conj b₂}⟩ (a'.conj b') := by
  have subA : insert a₁ M ⊆ insert a₁ (insert b₁ M) :=
    Finset.insert_subset_insert a₁ (Finset.subset_insert b₁ M)
  have subB : insert b₁ M ⊆ insert a₁ (insert b₁ M) :=
    fun x hx ↦ by simp only [Finset.mem_insert] at hx ⊢; tauto
  have hwkA : ∀ τ ∈ insert a₁ M ∪ insert a₂ ∅, τ ∈ insert a₁ (insert b₁ M) ∪ {a₂} := fun τ h ↦
    (Finset.mem_union.mp h).elim (fun h1 ↦ Finset.mem_union_left _ (subA h1))
      (fun h2 ↦ Finset.mem_union_right _ (by simpa using h2))
  have hwkB : ∀ τ ∈ insert b₁ M ∪ insert b₂ ∅, τ ∈ insert a₁ (insert b₁ M) ∪ {b₂} := fun τ h ↦
    (Finset.mem_union.mp h).elim (fun h1 ↦ Finset.mem_union_left _ (subB h1))
      (fun h2 ↦ Finset.mem_union_right _ (by simpa using h2))
  rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hm : a₁.conj b₁ ∈ insert (a₁.conj b₁) M ∪ ∅ :=
      Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have dL := td_step1 (.conjL Φ M {a₂} a₁ b₁)
      (da.wk subA Finset.Subset.rfl (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) rfl
      ⟨by simp, hwkA _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
        Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have dR := td_step1 (.conjL Φ M {b₂} a₁ b₁)
      (db.wk subB Finset.Subset.rfl (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) rfl
      ⟨by simp, hwkB _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
        Or.inl ⟨rfl, Or.inr rfl⟩⟩
    simpa [RuleApp.conclusion] using td_step2 (.conjR Φ (insert (a₁.conj b₁) M) ∅ a₂ b₂) dL dR
      rfl rfl ⟨by simp, by simp, Or.inr ⟨hm, rfl⟩⟩ ⟨by simp, by simp, Or.inr ⟨hm, rfl⟩⟩
  · have dL := td_step1 (.conjL Φ M {a₂} a₁ b₁)
      (da.wk subA Finset.Subset.rfl (Finset.mem_union_right _ (Finset.mem_insert_self _ _))) rfl
      ⟨by simp, hwkA _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
        Or.inr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩⟩
    have dR := td_step1 (.conjL Φ M {b₂} a₁ b₁)
      (db.wk subB Finset.Subset.rfl (Finset.mem_union_right _ (Finset.mem_insert_self _ _))) rfl
      ⟨by simp, hwkB _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
        Or.inr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩⟩
    simpa [RuleApp.conclusion] using td_step2 (.conjR Φ (insert (a₁.conj b₁) M) ∅ a₂ b₂)
      dL dR rfl rfl ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩ ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩

private theorem trackedDeriv_polar_disj {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {M : Finset FOFormula} {a₁ a₂ b₁ b₂ a' b' : FOFormula}
    (da : TrackedDeriv B true ⟨Φ, insert a₁ M, insert a₂ ∅⟩ a')
    (db : TrackedDeriv B true ⟨Φ, insert b₁ M, insert b₂ ∅⟩ b')
    (htr : a₁ = a' ∧ b₁ = b' ∨ a₂ = a' ∧ b₂ = b') :
    TrackedDeriv B true ⟨Φ, insert (a₁.disj b₁) M, {a₂.disj b₂}⟩ (a'.disj b') := by
  have subA : insert a₂ (∅ : Finset FOFormula) ⊆ insert a₂ (insert b₂ ∅) :=
    Finset.insert_subset_insert a₂ (Finset.subset_insert b₂ ∅)
  have subB : insert b₂ (∅ : Finset FOFormula) ⊆ insert a₂ (insert b₂ ∅) :=
    fun x hx ↦ by simp only [Finset.mem_insert] at hx ⊢; tauto
  rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have dL := td_step1 (.disjR Φ (insert a₁ M) ∅ a₂ b₂)
      (da.wk Finset.Subset.rfl subA (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      rfl ⟨by simp, by simp, Or.inr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), rfl⟩⟩
    have dR := td_step1 (.disjR Φ (insert b₁ M) ∅ a₂ b₂)
      (db.wk Finset.Subset.rfl subB (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
      rfl ⟨by simp, by simp, Or.inr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), rfl⟩⟩
    simpa [RuleApp.conclusion] using td_step2 (.disjL Φ M {a₂.disj b₂} a₁ b₁)
      dL dR rfl rfl ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩ ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩
  · have hm : a₂.disj b₂ ∈ M ∪ {a₂.disj b₂} :=
      Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have dL := td_step1 (.disjR Φ (insert a₁ M) ∅ a₂ b₂)
      (da.wk Finset.Subset.rfl subA (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
      rfl ⟨by simp, by simp, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have dR := td_step1 (.disjR Φ (insert b₁ M) ∅ a₂ b₂)
      (db.wk Finset.Subset.rfl subB (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
      rfl ⟨by simp, by simp, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    simpa [RuleApp.conclusion] using td_step2 (.disjL Φ M {a₂.disj b₂} a₁ b₁) dL dR
      rfl rfl ⟨by simp, by simp, Or.inr ⟨hm, rfl⟩⟩ ⟨by simp, by simp, Or.inr ⟨hm, rfl⟩⟩

private theorem trackedDeriv_polar_imp {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {M : Finset FOFormula} {pol : Bool} {ψ χ ψ' χ' : FOFormula}
    (dψ : TrackedDeriv B true
      ⟨Φ, insert (if !pol then ψ else ψ') M, insert (if !pol then ψ' else ψ) ∅⟩ ψ)
    (dχ : TrackedDeriv B true
      ⟨Φ, insert (if pol then χ else χ') M, insert (if pol then χ' else χ) ∅⟩ χ) :
    TrackedDeriv B true ⟨Φ, insert (if pol then ψ.imp χ else ψ'.imp χ') M,
      {if pol then ψ'.imp χ' else ψ.imp χ}⟩ (ψ.imp χ) := by
  cases pol <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at dψ dχ ⊢
  · have dL := (td_step1 (.impR Φ M {ψ'} ψ χ) (dψ.wk Finset.Subset.rfl (Δ := insert χ {ψ'})
        (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
        (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) rfl
        ⟨by simp, by simp, Or.inl ⟨rfl, Or.inl rfl⟩⟩).wk Finset.Subset.rfl
      (Δ := insert ψ' {ψ.imp χ})
      (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have dR := td_step1 (.impR Φ (insert χ' M) ∅ ψ χ)
      (dχ.wk (fun x hx ↦ by simp only [Finset.mem_insert] at hx ⊢; tauto)
        (Finset.insert_subset_insert χ Finset.Subset.rfl)
        (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
      rfl ⟨by simp, by simp, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    have hm : ψ.imp χ ∈ M ∪ {ψ.imp χ} := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    simpa [RuleApp.conclusion] using td_step2 (.impL Φ M {ψ.imp χ} ψ' χ') dL
      (by simpa [RuleApp.conclusion] using dR) rfl rfl
      ⟨by simp, Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        Or.inr ⟨hm, rfl⟩⟩ ⟨by simp, by simp, Or.inr ⟨hm, rfl⟩⟩
  · have dL := dψ.wk Finset.Subset.rfl (Δ := insert ψ {χ'})
      (Finset.insert_subset_insert ψ (Finset.subset_insert χ' ∅))
      (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have dR := dχ.wk (Γ := insert χ (insert ψ' M))
      (Finset.insert_subset_insert χ (Finset.subset_insert ψ' M)) Finset.Subset.rfl
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have d_impL := (td_step2 (.impL Φ (insert ψ' M) {χ'} ψ χ) dL dR rfl rfl
      ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩ ⟨by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩).wk
      (Γ := insert ψ' (insert (ψ.imp χ) M)) (Δ := insert χ' ∅)
      (fun x hx ↦ by simp only [Finset.mem_insert] at hx ⊢; tauto) Finset.Subset.rfl
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    simpa [RuleApp.conclusion] using td_step1 (.impR Φ (insert (ψ.imp χ) M) ∅ ψ' χ') d_impL rfl
      ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
        Or.inr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), rfl⟩⟩

private theorem mem_freeObjs_insert_quad {Φ : FOIDDef} {M : Finset FOFormula} {y : ObjSym}
    (P₁ P₂ : FOFormula) (hy : y ∉ Φ.freeObjs ∪ freeObjsFinset M ∪ P₁.freeObjs ∪ P₂.freeObjs) :
    (y ∉ Φ.freeObjs ∪ freeObjsFinset (insert P₁ M) ∪ freeObjsFinset ∅ ∪ P₂.freeObjs ∧
      y ∉ Φ.freeObjs ∪ freeObjsFinset (insert P₂ M) ∪ freeObjsFinset ∅ ∪ P₁.freeObjs) ∧
    (y ∉ Φ.freeObjs ∪ freeObjsFinset M ∪ freeObjsFinset (insert P₂ ∅) ∪ P₁.freeObjs ∧
      y ∉ Φ.freeObjs ∪ freeObjsFinset M ∪ freeObjsFinset (insert P₁ ∅) ∪ P₂.freeObjs) := by
  have hyΦ : y ∉ Φ.freeObjs := fun h ↦ hy (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hyM : y ∉ freeObjsFinset M := fun h ↦ hy (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hy1 : y ∉ P₁.freeObjs := fun h ↦ hy (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hy2 : y ∉ P₂.freeObjs := fun h ↦ hy (Finset.mem_union_right _ h)
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    simp only [freeObjsFinset, Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty,
      Finset.mem_union] at h
  · exact h.elim (fun h ↦ h.elim hyΦ (fun h ↦ h.elim hy1 hyM)) hy2
  · exact h.elim (fun h ↦ h.elim hyΦ (fun h ↦ h.elim hy2 hyM)) hy1
  · exact h.elim (fun h ↦ h.elim (fun h ↦ h.elim hyΦ hyM) hy2) hy1
  · exact h.elim (fun h ↦ h.elim (fun h ↦ h.elim hyΦ hyM) hy1) hy2

private theorem td_allR {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} {x y : ObjSym} {φ τ₀ τ₁ : FOFormula}
    (hy : y ∉ Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.all x φ).freeObjs)
    (d : TrackedDeriv B true ⟨Φ, Γ, insert (φ.subst x (.var y)) Δ⟩ τ₁)
    (htr : τ₀ ∈ Γ ∪ insert (.all x φ) Δ ∧ τ₁ ∈ Γ ∪ insert (φ.subst x (.var y)) Δ ∧
      ((τ₀ = .all x φ ∧ τ₁ = φ.subst x (.var y)) ∨ (τ₀ ∈ Γ ∪ Δ ∧ τ₁ = τ₀))) :
    TrackedDeriv B true ⟨Φ, Γ, insert (.all x φ) Δ⟩ τ₀ :=
  TrackedDeriv.step_one_live (.allR Φ Γ Δ x y φ hy) τ₀ τ₁ d rfl rfl htr

private theorem td_exL {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} {x y : ObjSym} {φ τ₀ τ₁ : FOFormula}
    (hy : y ∉ Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.ex x φ).freeObjs)
    (d : TrackedDeriv B true ⟨Φ, insert (φ.subst x (.var y)) Γ, Δ⟩ τ₁)
    (htr : τ₀ ∈ insert (.ex x φ) Γ ∪ Δ ∧ τ₁ ∈ insert (φ.subst x (.var y)) Γ ∪ Δ ∧
      ((τ₀ = .ex x φ ∧ τ₁ = φ.subst x (.var y)) ∨ (τ₀ ∈ Γ ∪ Δ ∧ τ₁ = τ₀))) :
    TrackedDeriv B true ⟨Φ, insert (.ex x φ) Γ, Δ⟩ τ₀ :=
  TrackedDeriv.step_one_live (.exL Φ Γ Δ x y φ hy) τ₀ τ₁ d rfl rfl htr

private theorem trackedDeriv_polar_all_aux {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {M : Finset FOFormula} {pol : Bool} {x w y : ObjSym} {ψ θ θy : FOFormula}
    (hy : y ∉ Φ.freeObjs ∪ freeObjsFinset M ∪ (FOFormula.all x ψ).freeObjs ∪
      (FOFormula.all w θ).freeObjs) (hα : AlphaEquiv (θ.subst w (.var y)) θy)
    (d_y : TrackedDeriv B true (if pol = true then ⟨Φ, insert (ψ.subst x (.var y)) M, {θy}⟩
       else ⟨Φ, insert θy M, {ψ.subst x (.var y)}⟩) (ψ.subst x (.var y))) :
    TrackedDeriv B true (if pol = true then ⟨Φ, insert (FOFormula.all x ψ) M, {FOFormula.all w θ}⟩
       else ⟨Φ, insert (FOFormula.all w θ) M, {FOFormula.all x ψ}⟩) (FOFormula.all x ψ) := by
  obtain ⟨⟨hy1, hy2⟩, _⟩ := mem_freeObjs_insert_quad (.all x ψ) (.all w θ) hy
  cases pol with
  | true =>
    simp only [↓reduceIte] at d_y ⊢
    have d0' : TrackedDeriv B true
        ⟨Φ, insert (ψ.subst x (.var y)) M, insert (θ.subst w (.var y)) ∅⟩
        (ψ.subst x (.var y)) := by
      rw [insert_empty_eq]
      exact TrackedDeriv.cut_rhs_alpha_singleton (Finset.mem_insert_self _ _) hα.symm d_y
    have dL := td_step1 (.allL Φ M (insert (θ.subst w (.var y)) ∅) x ψ (.var y)) d0' rfl
      ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Finset.mem_union_left _ (Finset.mem_insert_self _ _), Or.inl ⟨rfl, rfl⟩⟩
    rw [← insert_empty_eq]
    exact td_allR hy1 dL ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
      Finset.mem_union_left _ (Finset.mem_insert_self _ _),
      Or.inr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at d_y ⊢
    have d0' : TrackedDeriv B true
        ⟨Φ, insert (θ.subst w (.var y)) M, insert (ψ.subst x (.var y)) ∅⟩
        (ψ.subst x (.var y)) := by
      rw [insert_empty_eq]
      exact TrackedDeriv.cut_lhs_alpha (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        hα d_y
    have dL := td_step1 (.allL Φ M (insert (ψ.subst x (.var y)) ∅) w θ (.var y)) d0' rfl
      ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Or.inr ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), rfl⟩⟩
    rw [← insert_empty_eq]
    exact td_allR hy2 dL ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
      Finset.mem_union_right _ (Finset.mem_insert_self _ _), Or.inl ⟨rfl, rfl⟩⟩

private theorem trackedDeriv_polar_ex_aux {B : Set (FOIDSequent × FOFormula)} {Φ : FOIDDef}
    {M : Finset FOFormula} {pol : Bool} {x w y : ObjSym} {ψ θ θy : FOFormula}
    (hy : y ∉ Φ.freeObjs ∪ freeObjsFinset M ∪ (FOFormula.ex x ψ).freeObjs ∪
      (FOFormula.ex w θ).freeObjs) (hα : AlphaEquiv (θ.subst w (.var y)) θy)
    (d_y : TrackedDeriv B true (if pol = true then ⟨Φ, insert (ψ.subst x (.var y)) M, {θy}⟩
       else ⟨Φ, insert θy M, {ψ.subst x (.var y)}⟩) (ψ.subst x (.var y))) :
    TrackedDeriv B true (if pol = true then ⟨Φ, insert (FOFormula.ex x ψ) M, {FOFormula.ex w θ}⟩
       else ⟨Φ, insert (FOFormula.ex w θ) M, {FOFormula.ex x ψ}⟩) (FOFormula.ex x ψ) := by
  obtain ⟨_, hy1, hy2⟩ := mem_freeObjs_insert_quad (.ex x ψ) (.ex w θ) hy
  cases pol with
  | true =>
    simp only [↓reduceIte] at d_y ⊢
    have d0' : TrackedDeriv B true
        ⟨Φ, insert (ψ.subst x (.var y)) M, insert (θ.subst w (.var y)) ∅⟩
        (ψ.subst x (.var y)) := by
      rw [insert_empty_eq]
      exact TrackedDeriv.cut_rhs_alpha_singleton (Finset.mem_insert_self _ _) hα.symm d_y
    have dR := td_step1 (.exR Φ (insert (ψ.subst x (.var y)) M) ∅ w θ (.var y)) d0' rfl
      ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        Or.inr ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _), rfl⟩⟩
    rw [← insert_empty_eq]
    exact td_exL hy1 dR ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
      Finset.mem_union_left _ (Finset.mem_insert_self _ _), Or.inl ⟨rfl, rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at d_y ⊢
    have d0' : TrackedDeriv B true
        ⟨Φ, insert (θ.subst w (.var y)) M, insert (ψ.subst x (.var y)) ∅⟩
        (ψ.subst x (.var y)) := by
      rw [insert_empty_eq]
      exact TrackedDeriv.cut_lhs_alpha (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        hα d_y
    have dR := td_step1 (.exR Φ (insert (θ.subst w (.var y)) M) ∅ x ψ (.var y)) d0' rfl
      ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_self _ _), Or.inl ⟨rfl, rfl⟩⟩
    rw [← insert_empty_eq]
    exact td_exL hy2 dR ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
      Finset.mem_union_right _ (Finset.mem_insert_self _ _),
      Or.inr ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), rfl⟩⟩

private theorem trackedDeriv_polar_compound (inst : IndRuleInstance)
    {B : Set (FOIDSequent × FOFormula)}
    (hatom : ∀ Q ∈ inst.indPreds, TrackedDeriv B true
      (inst.polarSequent true (.atom Q fun i ↦ .var (inst.canonVars Q i)))
      (.atom Q fun i ↦ .var (inst.canonVars Q i))) :
    ∀ (comp : ℕ) (pol : Bool) (φ : FOFormula),
      φ.complexity ≤ comp → TrackedDeriv B true (inst.polarSequent pol φ) φ := by
  let Φ := inst.defn; let M := inst.ruleImps
  have hax_id : ∀ (θ : FOFormula), TrackedDeriv B true ⟨Φ, insert θ M, {θ}⟩ θ := fun θ ↦
    (TrackedDeriv.of_pureFOProves θ
      (PureFOProves.ax_mem (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _))).toLive
  intro comp; induction comp with
  | zero =>
    intro pol φ hcomp; cases φ <;> simp at hcomp
    · cases pol <;> simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH,
        FOFormula.substNegIH] using hax_id .top
    · cases pol <;> simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH,
        FOFormula.substNegIH] using hax_id .bot
    · rename_i t s; cases pol <;> simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH,
        FOFormula.substNegIH] using hax_id (.eq t s)
    · rename_i Q us; cases pol with
      | false => simpa [IndRuleInstance.polarSequent] using hax_id (.atom Q us)
      | true =>
        by_cases hQ : Q ∈ inst.indPreds
        · exact trackedDeriv_atom_of_canon inst hQ us (hatom Q hQ)
        · simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH, hQ] using hax_id (.atom Q us)
  | succ comp ih =>
    intro pol φ hcomp; cases φ with
    | top | bot | eq _ _ | atom _ _ => exact ih pol _ (by simp)
    | neg ψ =>
      have dψ := ih (!pol) ψ (by simp at hcomp; omega)
      cases pol <;> simp only [IndRuleInstance.polarSequent, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, FOFormula.substPosIH, FOFormula.substNegIH,
        FOFormula.substIHByPolarity_neg] at dψ ⊢ <;> rw [← insert_empty_eq] at dψ
      · exact trackedDeriv_polar_neg (pol := false) dψ
      · exact trackedDeriv_polar_neg (pol := true) dψ
    | conj ψ χ =>
      have dψ := ih pol ψ (by simp at hcomp; omega); have dχ := ih pol χ (by simp at hcomp; omega)
      cases pol <;> simp only [IndRuleInstance.polarSequent, Bool.false_eq_true, ↓reduceIte,
        FOFormula.substPosIH, FOFormula.substNegIH,
        FOFormula.substIHByPolarity_conj] at dψ dχ ⊢ <;> rw [← insert_empty_eq] at dψ dχ
      · exact trackedDeriv_polar_conj dψ dχ (Or.inr ⟨rfl, rfl⟩)
      · exact trackedDeriv_polar_conj dψ dχ (Or.inl ⟨rfl, rfl⟩)
    | disj ψ χ =>
      have dψ := ih pol ψ (by simp at hcomp; omega); have dχ := ih pol χ (by simp at hcomp; omega)
      cases pol <;> simp only [IndRuleInstance.polarSequent, Bool.false_eq_true, ↓reduceIte,
        FOFormula.substPosIH, FOFormula.substNegIH,
        FOFormula.substIHByPolarity_disj] at dψ dχ ⊢ <;> rw [← insert_empty_eq] at dψ dχ
      · exact trackedDeriv_polar_disj dψ dχ (Or.inr ⟨rfl, rfl⟩)
      · exact trackedDeriv_polar_disj dψ dχ (Or.inl ⟨rfl, rfl⟩)
    | imp ψ χ =>
      have dψ := ih (!pol) ψ (by simp at hcomp; omega)
      have dχ := ih pol χ (by simp at hcomp; omega)
      cases pol <;> simp only [IndRuleInstance.polarSequent, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, FOFormula.substPosIH, FOFormula.substNegIH,
        FOFormula.substIHByPolarity_imp] at dψ dχ ⊢ <;> rw [← insert_empty_eq] at dψ dχ
      · exact trackedDeriv_polar_imp (pol := false) dψ dχ
      · exact trackedDeriv_polar_imp (pol := true) dψ dχ
    | all x ψ =>
      obtain ⟨w, hw_eq, hw_ih, hw_fr⟩ := substIH_all_exists inst.indPreds inst.ihOf pol x ψ
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (Φ.freeObjs ∪ freeObjsFinset M ∪
        (FOFormula.all x ψ).freeObjs ∪ (FOFormula.all w ((ψ.subst x (.var w)).substIHByPolarity
          inst.indPreds inst.ihOf pol)).freeObjs)
      have hα := alphaEquiv_subst_polar_var inst.indPreds inst.ihOf pol x w y ψ hw_ih hw_fr
      have dy := ih pol (ψ.subst x (.var y)) (by simp at hcomp ⊢; omega)
      cases pol <;> simp only [IndRuleInstance.polarSequent, Bool.false_eq_true, ↓reduceIte,
        FOFormula.substPosIH, FOFormula.substNegIH] at hw_eq dy ⊢
      · exact hw_eq ▸ trackedDeriv_polar_all_aux (pol := false) hy hα dy
      · exact hw_eq ▸ trackedDeriv_polar_all_aux (pol := true) hy hα dy
    | ex x ψ =>
      obtain ⟨w, hw_eq, hw_ih, hw_fr⟩ := substIH_ex_exists inst.indPreds inst.ihOf pol x ψ
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (Φ.freeObjs ∪ freeObjsFinset M ∪
        (FOFormula.ex x ψ).freeObjs ∪ (FOFormula.ex w ((ψ.subst x (.var w)).substIHByPolarity
          inst.indPreds inst.ihOf pol)).freeObjs)
      have hα := alphaEquiv_subst_polar_var inst.indPreds inst.ihOf pol x w y ψ hw_ih hw_fr
      have dy := ih pol (ψ.subst x (.var y)) (by simp at hcomp ⊢; omega)
      cases pol <;> simp only [IndRuleInstance.polarSequent, Bool.false_eq_true, ↓reduceIte,
        FOFormula.substPosIH, FOFormula.substNegIH] at hw_eq dy ⊢
      · exact hw_eq ▸ trackedDeriv_polar_ex_aux (pol := false) hy hα dy
      · exact hw_eq ▸ trackedDeriv_polar_ex_aux (pol := true) hy hα dy

private theorem trackedDeriv_canonAtom (inst : IndRuleInstance) :
    ∀ (rem : ℕ) (seen : Finset PredSym), seen ⊆ inst.indPreds →
      (inst.indPreds \ seen).card ≤ rem → ∀ Q ∈ inst.indPreds,
        TrackedDeriv (seenCompanions inst seen) true
          (inst.polarSequent true (.atom Q fun i ↦ .var (inst.canonVars Q i)))
          (.atom Q fun i ↦ .var (inst.canonVars Q i)) := by
  intro rem; induction rem with
  | zero =>
    intro seen _ _ Q hQ; have hQ_seen : Q ∈ seen := by
      by_contra hns; have := Finset.card_pos.mpr ⟨Q, Finset.mem_sdiff.mpr ⟨hQ, hns⟩⟩; omega
    exact TrackedDeriv.bud ⟨Q, hQ_seen, rfl⟩
  | succ rem ih_rem =>
    intro seen hseen hcard Q hQ
    by_cases hQ_seen : Q ∈ seen; · exact TrackedDeriv.bud ⟨Q, hQ_seen, rfl⟩
    let zTerms : Fin Q.arity → FOTerm := fun i ↦ .var (inst.canonVars Q i)
    let seen' := insert Q seen
    have hseen' : seen' ⊆ inst.indPreds := Finset.insert_subset_iff.mpr ⟨hQ, hseen⟩
    have hcard' : (inst.indPreds \ seen').card ≤ rem := by
      rw [show inst.indPreds \ seen' = (inst.indPreds \ seen).erase Q by
        ext R; simp only [seen', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto]
      have hlt := Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hQ, hQ_seen⟩); omega
    have hcomp' := trackedDeriv_polar_compound inst (ih_rem seen' hseen' hcard')
    let caseAvoid (r : DefRule) : Finset ObjSym :=
      inst.defn.freeObjs ∪ freeObjsFinset inst.ruleImps ∪
        freeObjsFinset {(inst.ihOf Q).applyTerms zTerms} ∪ (FOFormula.atom Q zTerms).freeObjs ∪
        r.vars.toFinset
    let ysOf (r : DefRule) : List ObjSym :=
      (List.range r.vars.length).map fun k ↦ (caseAvoid r).sup id + 1 + k
    have hys_not : ∀ (r : DefRule), ∀ y ∈ ysOf r, y ∉ caseAvoid r := fun r y hy hm ↦ by
      rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_add_right _ _)) (Finset.le_sup (f := id) hm))
    let app := RuleApp.caseL inst.defn inst.ruleImps {(inst.ihOf Q).applyTerms zTerms} Q
      (inst.indPreds_sub hQ) zTerms ysOf (fun _ _ _ ↦ by simp [ysOf])
      (fun _ _ _ ↦ (List.nodup_map_iff_inj_on List.nodup_range).mpr
        fun _ _ _ _ hab ↦ Nat.add_left_cancel hab)
      (fun r _ _ y hy hm ↦ hys_not r y hy (Finset.mem_union_left _ hm))
    have hconc_eq : app.conclusion = inst.polarSequent true (.atom Q zTerms) := by
      simp [app, RuleApp.conclusion, IndRuleInstance.polarSequent, FOFormula.substPosIH, hQ]
    have hB_eq : insert (app.conclusion, FOFormula.atom Q zTerms) (seenCompanions inst seen) =
        seenCompanions inst seen' := by
      ext p; simp only [Set.mem_insert_iff, seenCompanions, Set.mem_ofPred, seen',
        Finset.mem_insert, hconc_eq]
      exact ⟨fun h ↦ h.elim (fun hp ↦ ⟨Q, Or.inl rfl, hp⟩) (fun ⟨R, hR, hp⟩ ↦ ⟨R, Or.inr hR, hp⟩),
        fun ⟨R, hR, hp⟩ ↦ by rcases hR with rfl | hRs; exacts [Or.inl hp, Or.inr ⟨R, hRs, hp⟩]⟩
    let τChild : { tag : PremTag // tag ∈ app.premTags } → FOFormula := fun c ↦
      match c.1 with | .caseRule r => r.instBody ((ysOf r).map FOTerm.var) | _ => .bot
    rw [← hconc_eq]
    refine TrackedDeriv.step_progress_cycle app (.atom Q zTerms) τChild
      (fun ⟨tag, hm⟩ ↦ ?_) (fun ⟨tag, hm⟩ ↦ ?_)
    · simp only [app, RuleApp.premTags, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨r, ⟨hr, hrQ⟩, rfl⟩; rw [hB_eq]
      have hget :
          (app.premSequent (.caseRule r)).get
            (app.premSequent_isSome_iff (.caseRule r) |>.mpr
              (by simp [app, RuleApp.premTags, hr, hrQ])) =
          casePremise inst.defn inst.ruleImps {(inst.ihOf Q).applyTerms zTerms}
            zTerms r hrQ (ysOf r) := Option.some.inj
        ((Option.some_get _).trans (by simp [app, RuleApp.premSequent, hr, hrQ]))
      rw [hget]
      exact trackedDeriv_caseAuxEqs inst r hrQ (ysOf r)
        (trackedDeriv_inst_ruleImp inst hQ r hr hrQ (ysOf r) (by simp [ysOf])
          (fun x hx y hy hxy ↦ hys_not r y hy
            (Finset.mem_union_right _ (List.mem_toFinset.mpr (hxy ▸ hx))))
          (hcomp' _ true (r.instBody ((ysOf r).map FOTerm.var)) le_rfl))
    · simp only [app, RuleApp.premTags, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨r, ⟨hr, hrQ⟩, rfl⟩; exact ⟨⟨hr, hrQ⟩, rfl, Or.inl rfl⟩

/-- Every polarized induction-hypothesis replacement sequent
$\Phi, \mathcal{M}, \varphi \vdash \varphi[\mathrm{IH}_\Pi /^+ \Pi]$ (`pol = true`) and
$\Phi, \mathcal{M}, \varphi[\mathrm{IH}_\Pi /^- \Pi] \vdash \varphi$ (`pol = false`) is
provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$ (`app-relation.tex` lines 78–173). -/
theorem finitary_polar_replacement_derivable (inst : IndRuleInstance) (pol : Bool)
    (φ : FOFormula) : (inst.polarSequent pol φ).IsCycProvable := by
  have hB0 : seenCompanions inst ∅ = ∅ := by ext p; simp [seenCompanions]
  have hatom := fun Q hQ ↦
    hB0 ▸ trackedDeriv_canonAtom inst inst.indPreds.card ∅ (Finset.empty_subset _) (by simp) Q hQ
  exact (trackedDeriv_polar_compound inst hatom φ.complexity pol φ le_rfl).isCycProvable

/-- For every $Q \in \Pi$, the canonical defined-atom replacement sequent
$\Phi, \mathcal{M}, Q(\bar{z}_Q) \vdash \mathrm{IH}_Q(\bar{z}_Q)$ is provable in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$ (`app-relation.tex` line 77). -/
theorem IndRuleInstance.canonAtom_isCycProvable (inst : IndRuleInstance) {Q : PredSym}
    (hQ : Q ∈ inst.indPreds) :
    FOIDSequent.IsCycProvable
      ⟨inst.defn, insert (.atom Q fun i ↦ .var (inst.canonVars Q i)) inst.ruleImps,
        {(inst.ihOf Q).applyTerms fun i ↦ .var (inst.canonVars Q i)}⟩ := by
  simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH, hQ] using
    finitary_polar_replacement_derivable inst true (.atom Q fun i ↦ .var (inst.canonVars Q i))

/-! ### Derivability of `(ind)` and Embedding of $\mathrm{SC}_{\mathrm{FO(ID)}}$ -/

private def conjList : List FOFormula → FOFormula
  | [] => .top
  | φ :: φs => .conj φ (conjList φs)

private theorem cdf_step1 {B : Set FOIDSequent} (app : RuleApp) {S₁ : FOIDSequent}
    (hp : ∀ tag S', app.premSequent tag = some S' → S' = S₁) (d : CycDerivableFrom B S₁) :
    CycDerivableFrom B app.conclusion :=
  CycDerivableFrom.step app fun tag S' h ↦ (hp tag S' h) ▸ d

private theorem cycDerivableFrom_conjList_lhs {B : Set FOIDSequent} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} (L : List FOFormula)
    (d : CycDerivableFrom B ⟨Φ, L.toFinset ∪ Γ, Δ⟩) :
    CycDerivableFrom B ⟨Φ, insert (conjList L) Γ, Δ⟩ := by
  induction L generalizing Γ with
  | nil =>
    exact cdf_step1 (.wk Φ (insert .top Γ) Δ Γ Δ (Finset.subset_insert _ _) Finset.Subset.rfl)
      (fun tag S' h ↦ by cases tag <;> cases h; rfl) (by simpa using d)
  | cons φ L ih =>
    refine cdf_step1 (.conjL Φ Γ Δ φ (conjList L)) (fun tag S' h ↦ by cases tag <;> cases h; rfl)
      ?_
    rw [Finset.insert_comm]; refine ih (Γ := insert φ Γ) ?_
    rwa [show L.toFinset ∪ insert φ Γ = (φ :: L).toFinset ∪ Γ by
      ext χ; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto]

private theorem cycDerivableFrom_conjList_rhs {B : Set FOIDSequent} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} (L : List FOFormula)
    (hd : ∀ μ ∈ L, CycDerivableFrom B ⟨Φ, Γ, insert μ Δ⟩) :
    CycDerivableFrom B ⟨Φ, Γ, insert (conjList L) Δ⟩ := by
  induction L with
  | nil =>
    exact CycDerivableFrom.step (.ax Φ Γ (insert .top Δ)
      (Or.inr (Or.inr (Finset.mem_insert_self _ _)))) fun tag S' h ↦ by cases tag <;> cases h
  | cons μ L ih =>
    refine CycDerivableFrom.step (.conjR Φ Γ Δ μ (conjList L)) fun tag S' h ↦ ?_
    cases tag <;> cases h
    exacts [hd μ List.mem_cons_self, ih fun ν hν ↦ hd ν (List.mem_cons_of_mem μ hν)]

private theorem cycDerivableFrom_allList_rhs {B : Set FOIDSequent} {Φ : FOIDDef}
    {Γ Δ : Finset FOFormula} (ys : List ObjSym) (θ : FOFormula)
    (hys : ∀ y ∈ ys, y ∉ Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ)
    (d : CycDerivableFrom B ⟨Φ, Γ, insert θ Δ⟩) :
    CycDerivableFrom B ⟨Φ, Γ, insert (FOFormula.allList ys θ) Δ⟩ := by
  induction ys with
  | nil => exact d
  | cons y ys ih =>
    have hy_fresh : y ∉ Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
        (FOFormula.all y (FOFormula.allList ys θ)).freeObjs :=
      Finset.mem_union.not.mpr (not_or.mpr ⟨hys y List.mem_cons_self, Finset.notMem_erase y _⟩)
    refine cdf_step1 (.allR Φ Γ Δ y y (FOFormula.allList ys θ) hy_fresh)
      (fun tag S' h ↦ by cases tag <;> cases h; rfl) ?_
    rw [FOFormula.subst_self]; exact ih fun z hz ↦ hys z (List.mem_cons_of_mem y hz)

/-- **Lemma 8.1**: Every instance of the finitary induction rule `(ind)` in
$\mathrm{SC}_{\mathrm{FO(ID)}}$ is derivable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$
from its premises (`lem:ind-derivable-in-cyc`, `relation-finitary-cyclic.tex` line 18,
`app-relation.tex` lines 31–173). -/
theorem lem_ind_derivable_in_cyc (inst : IndRuleInstance) :
    CycDerivableFrom (inst.premises : Set FOIDSequent) inst.conclusion := by
  let Φ := inst.defn; let Γ := inst.lhs; let Δ := inst.rhs; let P := inst.activePred
  let vs := inst.activeArgs; let M := inst.ruleImps; let ihP := (inst.ihOf P).applyTerms vs
  let conjM := conjList M.toList
  have hP_cyc : CycDerivableFrom ∅ ⟨Φ, insert (.atom P vs) M, {ihP}⟩ := by
    rw [cycDerivableFrom_empty_iff]
    simpa [IndRuleInstance.polarSequent, FOFormula.substPosIH, inst.active_mem, Φ, M, P, vs, ihP]
      using finitary_polar_replacement_derivable inst true (.atom P vs)
  have hL_conj : CycDerivableFrom ∅ ⟨Φ, insert conjM {.atom P vs}, {ihP}⟩ := by
    refine cycDerivableFrom_conjList_lhs M.toList ?_
    rwa [show M.toList.toFinset ∪ {.atom P vs} = insert (.atom P vs) M by
      ext χ; simp only [Finset.toList_toFinset, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_insert]; tauto]
  have hL_impR : CycDerivableFrom ∅ ⟨Φ, {.atom P vs}, {conjM.imp ihP}⟩ :=
    cdf_step1 (.impR Φ {.atom P vs} ∅ conjM ihP)
      (fun tag S' h ↦ by cases tag <;> cases h; rfl) (by simpa using hL_conj)
  have hL_cut : CycDerivableFrom (inst.premises : Set FOIDSequent)
      ⟨Φ, insert (.atom P vs) Γ, insert (conjM.imp ihP) Δ⟩ :=
    CycDerivableFrom.mono (Set.empty_subset _) <| CycDerivableFrom.step
      (.wk Φ (insert (.atom P vs) Γ) (insert (conjM.imp ihP) Δ) {.atom P vs} {conjM.imp ihP}
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
      fun tag S' h ↦ by cases tag <;> cases h; exact hL_impR
  have hM_each : ∀ μ ∈ M.toList,
      CycDerivableFrom (inst.premises : Set FOIDSequent) ⟨Φ, Γ, insert μ Δ⟩ := by
    intro μ hμ; have hμM : μ ∈ M := Finset.mem_toList.mp hμ
    simp only [M, IndRuleInstance.ruleImps, Finset.mem_image, Finset.mem_filter] at hμM
    rcases hμM with ⟨r, ⟨hr, hrQ⟩, rfl⟩
    have hminor_mem : inst.minorPremise r ∈ (inst.premises : Set FOIDSequent) :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrQ⟩, rfl⟩)
    exact cycDerivableFrom_allList_rhs r.vars _
      (fun y hy hm ↦ inst.fresh_rule_vars r hr hrQ y hy (Finset.mem_union_left _ hm))
      (cdf_step1 (.impR Φ Γ Δ (r.body.substPosIH inst.indPreds inst.ihOf)
        ((inst.ihOf r.headPred).applyTerms r.headArgs))
        (fun tag S' h ↦ by cases tag <;> cases h; rfl) (CycDerivableFrom.self hminor_mem))
  have hR_impL : CycDerivableFrom (inst.premises : Set FOIDSequent)
      ⟨Φ, insert (conjM.imp ihP) Γ, Δ⟩ :=
    CycDerivableFrom.step (.impL Φ Γ Δ conjM ihP) fun tag S' h ↦ by
      cases tag <;> cases h
      exacts [cycDerivableFrom_conjList_rhs M.toList hM_each,
        CycDerivableFrom.self inst.majorPremise_mem_premises]
  have hR_cut : CycDerivableFrom (inst.premises : Set FOIDSequent)
      ⟨Φ, insert (conjM.imp ihP) (insert (.atom P vs) Γ), Δ⟩ :=
    CycDerivableFrom.step
      (.wk Φ (insert (conjM.imp ihP) (insert (.atom P vs) Γ)) Δ (insert (conjM.imp ihP) Γ) Δ
        (by intro x hx; simp only [Finset.mem_insert] at hx ⊢; tauto) Finset.Subset.rfl)
      fun tag S' h ↦ by cases tag <;> cases h; exact hR_impL
  refine CycDerivableFrom.step (.cut Φ (insert (.atom P vs) Γ) Δ (conjM.imp ihP))
    fun tag S' h ↦ ?_; cases tag <;> cases h; exacts [hL_cut, hR_cut]

/-- **Theorem 8.2**: Every $\mathrm{SC}_{\mathrm{FO(ID)}}$-theorem is an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-theorem (`thm:ind-thm-is-cyc-thm`,
`relation-finitary-cyclic.tex` line 23, `app-relation.tex` lines 175–184). -/
theorem thm_ind_thm_is_cyc_thm (S : FOIDSequent) (h : S.IsFinitaryProvable) :
    S.IsCycProvable := by
  rw [FOIDSequent.isFinitaryProvable_iff] at h
  induction h with
  | step app _ _ ih => exact RuleApp.isCycProvable_of_premises app ih
  | ind inst _ ih =>
    rw [← cycDerivableFrom_empty_iff]
    exact (lem_ind_derivable_in_cyc inst).trans fun S' hS' ↦
      (cycDerivableFrom_empty_iff S').mpr (ih S' hS')

/-- Soundness of the finitary sequent calculus $\mathrm{SC}_{\mathrm{FO(ID)}}$ with respect to the
well-founded semantics (`relation-finitary-cyclic.tex` lines 25–28). -/
theorem thm_soundness_finitary (S : FOIDSequent) (h : S.IsFinitaryProvable) : S.IsWfValid :=
  thm_soundness_cyc (thm_ind_thm_is_cyc_thm S h)

end Papers.arxiv_2609_26337
