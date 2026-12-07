module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawyer Jack Robertson, "Mixing Times of
   Switch Chains via High-Dimensional Expansion", arXiv:2610.09506,
   https://arxiv.org/abs/2610.09506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09506.SwitchComplex

/-!
# Valid Stub Pairings, Projection and Lift Calculus, and Marginal Bounds

This module formalizes the restricted configuration-model law $\pi_{\mathcal{Q}}$ on valid stub
pairings, the projection map $\Phi : \mathcal{Q} \to \mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$, the
lift operator $\mathbf{T} : \ell^2(\mathcal{R}_{\mathbf{d}}^{(\sigma)}(1), \pi_1^\sigma) \to
\mathbb{R}^{\mathcal{P}}$, the three-pair exchange surgery, and the single-pair and two-pair valid
marginal bounds from `v4.tex` (`arXiv:2610.09506`):

1. **Valid pairings $\mathcal{Q}$, projection $\Phi$, exact fiber count, and lift $\mathbf{T}$**:
   `projPairing`, `IsValidPairing`, `ValidPairing`, `card_validPairing_fiber`, `validPairingProb`,
   `stubPairExtend`, `liftOp`, `validMarginal`, and `uniform_projection_lift`.
## Main declarations

- `Papers.arxiv_2610_09506.projPairing`, `Papers.arxiv_2610_09506.IsValidPairing`,
  `Papers.arxiv_2610_09506.ValidPairing`, `Papers.arxiv_2610_09506.validPairingProb`.
- `Papers.arxiv_2610_09506.stubPairExtend`, `Papers.arxiv_2610_09506.liftOp`,
  `Papers.arxiv_2610_09506.validMarginal`, `Papers.arxiv_2610_09506.uniform_projection_lift`.

## Source correspondence

- `v4.tex` (`arXiv:2610.09506`):
  - `\label{lem:uniform-projection-lift}`, `\label{eq:expectation-sum-f}`:
    `card_validPairing_fiber`, `uniform_projection_lift`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_09506

/-! ### 1. Valid Pairings $\mathcal{Q}$, Projection $\Phi$, Lift $\mathbf{T}$, and Fiber Calculus -/

section ValidPairingPred
variable {V : Type*} [DecidableEq V]

/-- Validity of a stub pairing $X \in \mathcal{P}$: no self-loops ($u \ne v$), no edge already in
$\sigma$, and no parallel edges between distinct stub pairs. -/
def IsValidPairing (d : V → ℕ) (σ : Finset (Sym2 V)) (X : Pairing (Stub d σ)) : Prop :=
  (∀ p : Stub d σ, p.1 ≠ (X.partner p).1) ∧
  (∀ p : Stub d σ, s(p.1, (X.partner p).1) ∉ σ) ∧
  (∀ p q : Stub d σ, s(p.1, (X.partner p).1) = s(q.1, (X.partner q).1) →
    q = p ∨ q = X.partner p)

lemma isValidPairing_def (d : V → ℕ) (σ : Finset (Sym2 V)) (X : Pairing (Stub d σ)) :
    IsValidPairing d σ X =
      ((∀ p : Stub d σ, p.1 ≠ (X.partner p).1) ∧
       (∀ p : Stub d σ, s(p.1, (X.partner p).1) ∉ σ) ∧
       (∀ p q : Stub d σ, s(p.1, (X.partner p).1) = s(q.1, (X.partner q).1) →
         q = p ∨ q = X.partner p)) := by
  unfold IsValidPairing; rfl

/-- Subtype $\mathcal{Q} = \{X \in \mathcal{P} : X \text{ is valid}\}$ of valid stub pairings. -/
abbrev ValidPairing (d : V → ℕ) (σ : Finset (Sym2 V)) : Type _ :=
  {X : Pairing (Stub d σ) // IsValidPairing d σ X}

end ValidPairingPred

section ValidPairingsDefs
variable {V : Type*} [Fintype V] [DecidableEq V]

instance instDecidablePredIsValidPairing (d : V → ℕ) (σ : Finset (Sym2 V)) :
    DecidablePred (IsValidPairing d σ) :=
  fun X ↦ by rw [isValidPairing_def]; infer_instance

/-- Projection map $\Phi(X) = \{\{u, v\} : \{\vec{u}, \vec{v}\} \in X\}$ sending a stub pairing to
its underlying vertex-pair `Finset`. -/
def projPairing {d : V → ℕ} {σ : Finset (Sym2 V)} (X : Pairing (Stub d σ)) :
    Finset (Sym2 V) :=
  X.pairs.image (Sym2.map Sigma.fst)

lemma mem_projPairing_of_mem_pairs {d : V → ℕ} {σ : Finset (Sym2 V)}
    {X : Pairing (Stub d σ)} {α : Sym2 (Stub d σ)} (hα : α ∈ X.pairs) :
    Sym2.map Sigma.fst α ∈ projPairing X := by
  unfold projPairing
  exact mem_image_of_mem _ hα

lemma mem_projPairing_iff {d : V → ℕ} {σ : Finset (Sym2 V)}
    (X : Pairing (Stub d σ)) (e : Sym2 V) :
    e ∈ projPairing X ↔ ∃ p : Stub d σ, s(p.1, (X.partner p).1) = e := by
  unfold projPairing
  simp only [mem_image]
  refine ⟨fun ⟨α, hα, he⟩ ↦ ?_, fun ⟨p, hp⟩ ↦
    ⟨s(p, X.partner p), (X.mem_pairs_iff _ _).mpr rfl, hp⟩⟩
  induction α using Sym2.ind with
  | _ p q =>
    have hpq : X.partner p = q := (X.mem_pairs_iff p q).mp hα
    subst hpq
    exact ⟨p, he⟩

/-- Under `IsValidPairing`, `Sym2.map Sigma.fst` is injective on `X.pairs`. -/
theorem injOn_projPairing {d : V → ℕ} {σ : Finset (Sym2 V)}
    {X : Pairing (Stub d σ)} (hX : IsValidPairing d σ X) :
    Set.InjOn (Sym2.map Sigma.fst) (X.pairs : Set (Sym2 (Stub d σ))) := by
  rw [isValidPairing_def] at hX
  intro α hα β hβ heq
  induction α using Sym2.ind with
  | _ p p' =>
    induction β using Sym2.ind with
    | _ q q' =>
      have hp : X.partner p = p' := (X.mem_pairs_iff p p').mp hα
      have hq : X.partner q = q' := (X.mem_pairs_iff q q').mp hβ
      subst hp hq
      change s(p.1, (X.partner p).1) = s(q.1, (X.partner q).1) at heq
      rcases hX.2.2 p q heq with rfl | rfl
      · rfl
      · rw [X.partner_partner, Sym2.eq_swap]

/-- Every valid pairing projects to a facet of the link $\mathcal{R}_{\mathbf{d}}^{(\sigma)}$. -/
theorem projPairing_mem_link_level {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    {X : Pairing (Stub d σ)} (hX : IsValidPairing d σ X) :
    projPairing X ∈ ((switchComplex d).link σ).level k := by
  rw [mem_switchComplex_link_level_top_iff hd hk hσ]
  have hX' := isValidPairing_def d σ X ▸ hX
  refine ⟨?_, ?_⟩
  · rw [disjoint_right]
    intro e he
    obtain ⟨p, rfl⟩ := (mem_projPairing_iff X e).mp he
    exact hX'.2.1 p
  · rw [isRealizationEdgeSet_def, isLooplessEdgeSet_def]
    refine ⟨fun e he ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := (mem_projPairing_iff X e).mp he
      exact Sym2.mk_isDiag_iff.not.mpr (hX'.1 p)
    · rw [edgeSetDeg_def]
      refine (card_bij (fun (a : Fin (resDeg d σ v)) _ ↦ s(v, (X.partner ⟨v, a⟩).1))
        ?_ ?_ ?_).symm.trans (card_fin _)
      · intro a _
        exact mem_filter.mpr ⟨(mem_projPairing_iff X _).mpr ⟨⟨v, a⟩, rfl⟩,
          Sym2.mem_mk_left _ _⟩
      · intro a₁ _ a₂ _ heq
        rcases hX'.2.2 ⟨v, a₁⟩ ⟨v, a₂⟩ heq with h1 | h2
        · exact ((Sigma.mk.inj_iff.mp h1).2.eq).symm
        · exact absurd (congrArg Sigma.fst h2) (hX'.1 ⟨v, a₁⟩)
      · intro e he
        obtain ⟨hep, hve⟩ := mem_filter.mp he
        obtain ⟨p, rfl⟩ := (mem_projPairing_iff X e).mp hep
        rcases Sym2.mem_iff.mp hve with rfl | hv2
        · exact ⟨p.2, mem_univ _, rfl⟩
        · rcases hqp : X.partner p with ⟨w, b⟩
          rw [hqp] at hv2
          change v = w at hv2
          subst hv2
          refine ⟨b, mem_univ _, ?_⟩
          have hqp' : X.partner ⟨v, b⟩ = p := by rw [← hqp, X.partner_partner]
          rw [hqp', Sym2.eq_swap]

/-- Exact fiber-count theorem: for every completion
$\eta' \in \mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$, the number of valid pairings projecting to
$\eta'$ is $\prod_{v \in V} \mathrm{res}_\sigma(v)!$. -/
theorem card_validPairing_fiber {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (η' : ((switchComplex d).link σ).Level k) :
    (univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η'.1)).card =
      ∏ v : V, Nat.factorial (resDeg d σ v) := by
  obtain ⟨hdisj_σ, hreal_η⟩ :=
    (mem_switchComplex_link_level_top_iff hd hk hσ η'.1).mp η'.2
  obtain ⟨hloop_η, hdeg_η⟩ := isRealizationEdgeSet_def (resDeg d σ) η'.1 ▸ hreal_η
  let Inc (v : V) : Type _ := {e : Sym2 V // e ∈ η'.1.filter (fun e ↦ v ∈ e)}
  have hInc_card : ∀ v : V, Fintype.card (Inc v) = resDeg d σ v := fun v ↦ by
    rw [Fintype.card_coe, ← edgeSetDeg_def, hdeg_η v]
  have hother : ∀ {v : V} {e : Sym2 V}, e ∈ η'.1 → v ∈ e →
      ∃! w : V, w ≠ v ∧ e = s(v, w) := by
    intro v e he hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hvw : v ≠ w :=
      Sym2.mk_isDiag_iff.not.mp ((isLooplessEdgeSet_def η'.1 ▸ hloop_η) s(v, w) he)
    refine ⟨w, ⟨hvw.symm, rfl⟩, fun w' ⟨_, heq⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl hvw
  let Labelings : Type _ := ∀ v : V, Fin (resDeg d σ v) ≃ Inc v
  have hLab_card : Fintype.card Labelings = ∏ v : V, Nat.factorial (resDeg d σ v) := by
    classical
    rw [Fintype.card_pi]
    refine prod_congr rfl fun v _ ↦ ?_
    have heqv : Nonempty (Fin (resDeg d σ v) ≃ Inc v) :=
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hInc_card v])⟩
    rcases heqv with ⟨e₀⟩
    have hbij_perm : Fintype.card (Fin (resDeg d σ v) ≃ Inc v) =
        Fintype.card (Equiv.Perm (Fin (resDeg d σ v))) :=
      Fintype.card_congr
        { toFun := fun φ ↦ φ.trans e₀.symm
          invFun := fun π ↦ π.trans e₀
          left_inv := fun φ ↦ by ext x; simp
          right_inv := fun π ↦ by ext x; simp }
    rw [hbij_perm, Fintype.card_perm, Fintype.card_fin]
  let toLab : {X : ValidPairing d σ // projPairing X.1 = η'.1} → Labelings :=
    fun ⟨X, hproj⟩ v ↦
      have hX' := isValidPairing_def d σ X.1 ▸ X.2
      let f : Fin (resDeg d σ v) → Inc v := fun a ↦
        ⟨s(v, (X.1.partner ⟨v, a⟩).1), mem_filter.mpr
          ⟨hproj ▸ (mem_projPairing_iff X.1 _).mpr ⟨⟨v, a⟩, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
      have hinj : Function.Injective f := fun a₁ a₂ h ↦ by
        have heq := Subtype.ext_iff.mp h
        rcases hX'.2.2 ⟨v, a₁⟩ ⟨v, a₂⟩ heq with h1 | h2
        · exact ((Sigma.mk.inj_iff.mp h1).2.eq).symm
        · exact absurd (congrArg Sigma.fst h2) (hX'.1 ⟨v, a₁⟩)
      Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by rw [Fintype.card_fin, hInc_card v]⟩)
  classical
  let fromLab : Labelings → {X : ValidPairing d σ // projPairing X.1 = η'.1} :=
    fun β ↦
      let part : Stub d σ → Stub d σ := fun ⟨v, a⟩ ↦
        let e := (β v a).1
        let he_mem : e ∈ η'.1 := (mem_filter.mp (β v a).2).1
        let hv_in : v ∈ e := (mem_filter.mp (β v a).2).2
        let w := (hother he_mem hv_in).choose
        have hw_spec := (hother he_mem hv_in).choose_spec.1
        have hw_in : w ∈ e := hw_spec.2 ▸ Sym2.mem_mk_right v w
        ⟨w, (β w).symm ⟨e, mem_filter.mpr ⟨he_mem, hw_in⟩⟩⟩
      have hedge_eq : ∀ p : Stub d σ, (β p.1 p.2).1 = s(p.1, (part p).1) := fun ⟨v, a⟩ ↦ by
        dsimp only [part]
        exact (hother (mem_filter.mp (β v a).2).1 (mem_filter.mp (β v a).2).2).choose_spec.1.2
      have hne_fst : ∀ p : Stub d σ, (part p).1 ≠ p.1 := fun ⟨v, a⟩ ↦ by
        dsimp only [part]
        exact (hother (mem_filter.mp (β v a).2).1 (mem_filter.mp (β v a).2).2).choose_spec.1.1
      have hβ_part : ∀ p : Stub d σ, (β (part p).1 (part p).2).1 = (β p.1 p.2).1 :=
        fun ⟨v, a⟩ ↦ by
          dsimp only [part]
          exact congrArg Subtype.val ((β _).apply_symm_apply _)
      have hinv : Function.Involutive part := fun ⟨v, a⟩ ↦ by
        set q := part ⟨v, a⟩
        have hq_edge : (β q.1 q.2).1 = s(q.1, v) := by
          rw [hβ_part ⟨v, a⟩, hedge_eq ⟨v, a⟩, Sym2.eq_swap]
        rcases hr : part q with ⟨rv, ra⟩
        have hr_edge : s(q.1, rv) = s(q.1, v) := by
          have h1 := hedge_eq q
          rw [hr] at h1
          exact h1.symm.trans hq_edge
        have hrv : rv = v := by
          rcases Sym2.eq_iff.mp hr_edge with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact absurd h1 (hne_fst ⟨v, a⟩)
        subst hrv
        have hra : ra = a := by
          have hval_eq : (β rv ra).1 = (β rv a).1 := by
            have h1 := hβ_part q
            rw [hr] at h1
            exact h1.trans (hβ_part ⟨rv, a⟩)
          exact (β rv).injective (Subtype.ext hval_eq)
        subst hra; rfl
      let X₀ : Pairing (Stub d σ) :=
        { partner := part
          involutive := hinv
          loopless := fun p hp ↦ hne_fst p (congrArg Sigma.fst hp) }
      have hvalid : IsValidPairing d σ X₀ := by
        rw [isValidPairing_def]
        refine ⟨fun p ↦ (hne_fst p).symm, fun p ↦ ?_, fun p q heq ↦ ?_⟩
        · have he_η : s(p.1, (X₀.partner p).1) ∈ η'.1 :=
            hedge_eq p ▸ (mem_filter.mp (β p.1 p.2).2).1
          exact disjoint_right.mp hdisj_σ he_η
        · have he_eq : (β p.1 p.2).1 = (β q.1 q.2).1 := by
            rw [hedge_eq p, hedge_eq q]; exact heq
          rcases Sym2.eq_iff.mp heq with ⟨hv1, _⟩ | ⟨_, hv2⟩
          · cases p with | mk vp ap =>
            cases q with | mk vq aq =>
            subst hv1
            left; congr 1
            exact (β vp).injective (Subtype.ext he_eq.symm)
          · right
            have hr_β : (β (X₀.partner p).1 (X₀.partner p).2).1 = (β p.1 p.2).1 := hβ_part p
            rcases q with ⟨vq, aq⟩
            rcases hrp : X₀.partner p with ⟨vr, ar⟩
            rw [hrp] at hv2 hr_β
            change vr = vq at hv2
            subst hv2
            congr 1
            exact (β vr).injective (Subtype.ext (he_eq.symm.trans hr_β.symm))
      have hproj : projPairing X₀ = η'.1 := by
        ext e
        rw [mem_projPairing_iff]
        refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ hedge_eq p ▸ (mem_filter.mp (β p.1 p.2).2).1, fun he ↦ ?_⟩
        induction e using Sym2.ind with
        | _ v w =>
          let a := (β v).symm ⟨s(v, w), mem_filter.mpr ⟨he, Sym2.mem_mk_left v w⟩⟩
          refine ⟨⟨v, a⟩, ?_⟩
          rw [← hedge_eq ⟨v, a⟩]
          exact congrArg Subtype.val ((β v).apply_symm_apply _)
      ⟨⟨X₀, hvalid⟩, hproj⟩
  have hleft : Function.LeftInverse fromLab toLab := by
    rintro ⟨X, hproj⟩
    apply Subtype.ext; apply Subtype.ext; apply Pairing.ext
    funext ⟨v, a⟩
    set q := X.1.partner ⟨v, a⟩
    have hX' := isValidPairing_def d σ X.1 ▸ X.2
    have hto : ((toLab ⟨X, hproj⟩ v) a).1 = s(v, q.1) := rfl
    let Y := (fromLab (toLab ⟨X, hproj⟩)).1.1
    have hY_edge : s(v, (Y.partner ⟨v, a⟩).1) = s(v, q.1) := by
      dsimp only [Y, fromLab]
      exact (hother (mem_filter.mp ((toLab ⟨X, hproj⟩ v) a).2).1
        (mem_filter.mp ((toLab ⟨X, hproj⟩ v) a).2).2).choose_spec.1.2.symm.trans hto
    have hfst_eq : (Y.partner ⟨v, a⟩).1 = q.1 := by
      rcases Sym2.eq_iff.mp hY_edge with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (hX'.1 ⟨v, a⟩)
    have hto_q : ((toLab ⟨X, hproj⟩ q.1) q.2).1 = s(v, q.1) := by
      change s(q.1, (X.1.partner q).1) = s(v, q.1)
      rw [X.1.partner_partner, Sym2.eq_swap]
    rcases hq_eq : q with ⟨w, b⟩
    rcases hr_def : Y.partner ⟨v, a⟩ with ⟨wr, br⟩
    rw [hq_eq, hr_def] at hfst_eq
    change wr = w at hfst_eq
    subst hfst_eq
    rw [hq_eq] at hto hto_q
    congr 1
    have hbr_val : ((toLab ⟨X, hproj⟩ wr) br).1 = s(v, wr) := by
      have hpart_to : ((toLab ⟨X, hproj⟩ (Y.partner ⟨v, a⟩).1) (Y.partner ⟨v, a⟩).2).1 =
          ((toLab ⟨X, hproj⟩ v) a).1 := by
        dsimp only [Y, fromLab]
        exact congrArg Subtype.val ((toLab ⟨X, hproj⟩ _).apply_symm_apply _)
      rw [hr_def] at hpart_to
      exact hpart_to.trans hto
    exact ((toLab ⟨X, hproj⟩ wr).injective (Subtype.ext (hbr_val.trans hto_q.symm)))
  have hright : Function.RightInverse fromLab toLab := by
    intro β
    funext v; apply Equiv.ext; intro a
    apply Subtype.ext
    change s(v, ((fromLab β).1.1.partner ⟨v, a⟩).1) = (β v a).1
    dsimp only [fromLab]
    exact (hother (mem_filter.mp (β v a).2).1 (mem_filter.mp (β v a).2).2).choose_spec.1.2.symm
  have hcard_sub : Fintype.card {X : ValidPairing d σ // projPairing X.1 = η'.1} =
      Fintype.card Labelings :=
    Fintype.card_congr ⟨toLab, fromLab, hleft, hright⟩
  rw [← hLab_card, ← hcard_sub, Fintype.card_subtype]

/-- Nonemptiness of `ValidPairing d σ` whenever $\mathbf{d}$ is graphical and $\sigma \in
\mathcal{R}_{\mathbf{d}}(m - k)$. -/
theorem validPairing_nonempty {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k)) :
    Nonempty (ValidPairing d σ) := by
  have hpure : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  obtain ⟨η₀, hη₀⟩ := SimplicialComplex.level_nonempty_of_isPureOfDim hpure le_rfl
  have hpos : 0 < (univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η₀)).card := by
    rw [card_validPairing_fiber hd hk hσ ⟨η₀, hη₀⟩]
    exact prod_pos fun v _ ↦ Nat.factorial_pos _
  obtain ⟨X, _⟩ := card_pos.mp hpos
  exact ⟨X⟩

/-- Uniform probability law $\pi_{\mathcal{Q}}$ on `ValidPairing d σ`. -/
noncomputable def validPairingProb (d : V → ℕ) (σ : Finset (Sym2 V)) :
    ValidPairing d σ → ℝ :=
  fun _ ↦ 1 / (Fintype.card (ValidPairing d σ) : ℝ)

lemma validPairingProb_apply (d : V → ℕ) (σ : Finset (Sym2 V)) (X : ValidPairing d σ) :
    validPairingProb d σ X = 1 / (Fintype.card (ValidPairing d σ) : ℝ) := by
  unfold validPairingProb; rfl

theorem isProbDist_validPairingProb {d : V → ℕ} {σ : Finset (Sym2 V)}
    [Nonempty (ValidPairing d σ)] :
    IsProbDist (validPairingProb d σ) := by
  refine ⟨fun _ ↦ by unfold validPairingProb; positivity, ?_⟩
  unfold validPairingProb
  rw [sum_const, card_univ, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Extension $\widehat{f} : \mathrm{Sym2}(\mathcal{S}) \to \mathbb{R}$ of a link-$1$-face function
$f : \mathcal{R}_{\mathbf{d}}^{(\sigma)}(1) \to \mathbb{R}$, equal to $f(\{\{u, v\}\})$ when
$\{\{u, v\}\} \in \mathcal{R}_{\mathbf{d}}^{(\sigma)}(1)$ and $\alpha = \{\vec{u}, \vec{v}\}$ is
non-diagonal, and $0$ otherwise. -/
def stubPairExtend {d : V → ℕ} {σ : Finset (Sym2 V)}
    (f : ((switchComplex d).link σ).Level 1 → ℝ) (α : Sym2 (Stub d σ)) : ℝ :=
  if ¬ α.IsDiag then
    if h : ({Sym2.map Sigma.fst α} : Finset (Sym2 V)) ∈ ((switchComplex d).link σ).level 1 then
      f ⟨{Sym2.map Sigma.fst α}, h⟩
    else 0
  else 0

lemma stubPairExtend_of_isDiag {d : V → ℕ} {σ : Finset (Sym2 V)}
    (f : ((switchComplex d).link σ).Level 1 → ℝ) {α : Sym2 (Stub d σ)} (h : α.IsDiag) :
    stubPairExtend f α = 0 := by
  unfold stubPairExtend; simp [h]

lemma stubPairExtend_of_not_isDiag {d : V → ℕ} {σ : Finset (Sym2 V)}
    (f : ((switchComplex d).link σ).Level 1 → ℝ) {α : Sym2 (Stub d σ)} (hnd : ¬ α.IsDiag) :
    stubPairExtend f α =
      if h : ({Sym2.map Sigma.fst α} : Finset (Sym2 V)) ∈ ((switchComplex d).link σ).level 1 then
        f ⟨{Sym2.map Sigma.fst α}, h⟩
      else 0 := by
  unfold stubPairExtend; simp [hnd]

/-- Lift operator $\mathbf{T} : \ell^2(\mathcal{R}_{\mathbf{d}}^{(\sigma)}(1), \pi_1^\sigma) \to
\mathbb{R}^{\mathcal{P}}$ defined by $(\mathbf{T} f)(X) = \sum_{\alpha \in X} \widehat{f}(\alpha)$.
-/
def liftOp {d : V → ℕ} {σ : Finset (Sym2 V)}
    (f : ((switchComplex d).link σ).Level 1 → ℝ) (X : Pairing (Stub d σ)) : ℝ :=
  ∑ α ∈ X.pairs, stubPairExtend f α

lemma liftOp_apply {d : V → ℕ} {σ : Finset (Sym2 V)}
    (f : ((switchComplex d).link σ).Level 1 → ℝ) (X : Pairing (Stub d σ)) :
    liftOp f X = ∑ α ∈ X.pairs, stubPairExtend f α := by
  unfold liftOp; rfl

/-- Marginal probability $p_\alpha = \mathbb{P}_{X \sim \pi_{\mathcal{Q}}}(\alpha \in X)$ of a stub
pair $\alpha$ under the uniform valid pairing law. -/
noncomputable def validMarginal (d : V → ℕ) (σ : Finset (Sym2 V))
    (α : Sym2 (Stub d σ)) : ℝ :=
  probExpect (validPairingProb d σ) (fun X ↦ if α ∈ X.1.pairs then 1 else 0)

lemma validMarginal_def (d : V → ℕ) (σ : Finset (Sym2 V)) (α : Sym2 (Stub d σ)) :
    validMarginal d σ α =
      probExpect (validPairingProb d σ) (fun X ↦ if α ∈ X.1.pairs then 1 else 0) := by
  unfold validMarginal; rfl

theorem validMarginal_eq_card_div {d : V → ℕ} {σ : Finset (Sym2 V)}
    (α : Sym2 (Stub d σ)) :
    validMarginal d σ α =
      ((univ.filter (fun X : ValidPairing d σ ↦ α ∈ X.1.pairs)).card : ℝ) /
        (Fintype.card (ValidPairing d σ) : ℝ) := by
  rw [validMarginal_def, probExpect_def]
  unfold validPairingProb
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

theorem validMarginal_nonneg (d : V → ℕ) (σ : Finset (Sym2 V)) (α : Sym2 (Stub d σ)) :
    0 ≤ validMarginal d σ α := by
  rw [validMarginal_eq_card_div]
  positivity

/-- Value of `liftOp f X` on a valid pairing `X` depends only on $\Phi(X) \in
\mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$ and equals $\sum_{e \in \Phi(X)} f(\{e\})$. -/
theorem liftOp_eq_sum_projPairing {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) (X : ValidPairing d σ) :
    liftOp f X.1 =
      ∑ v ∈ (univ : Finset (((switchComplex d).link σ).Level 1)),
        if v.1 ⊆ projPairing X.1 then f v else 0 := by
  have hproj_mem := projPairing_mem_link_level hd hk hσ X.2
  have hproj_L := (((switchComplex d).link σ).mem_level_iff k _).mp hproj_mem |>.1
  rw [liftOp_apply]
  unfold projPairing
  rw [← sum_filter]
  refine sum_bij (fun α hα ↦ ⟨{Sym2.map Sigma.fst α},
      (((switchComplex d).link σ).mem_level_iff 1 _).mpr
        ⟨((switchComplex d).link σ).down_closed hproj_L
          (singleton_subset_iff.mpr (mem_image_of_mem _ hα)), card_singleton _⟩⟩)
    ?_ ?_ ?_ ?_
  · intro α hα
    exact mem_filter.mpr ⟨mem_univ _, singleton_subset_iff.mpr (mem_image_of_mem _ hα)⟩
  · intro α₁ hα₁ α₂ hα₂ heq
    exact injOn_projPairing X.2 hα₁ hα₂ (singleton_injective (Subtype.ext_iff.mp heq))
  · intro v hv
    have hsub := (mem_filter.mp hv).2
    have hcard1 := (((switchComplex d).link σ).mem_level_iff 1 v.1).mp v.2 |>.2
    obtain ⟨e, he⟩ := card_eq_one.mp hcard1
    have he_in : e ∈ X.1.pairs.image (Sym2.map Sigma.fst) :=
      singleton_subset_iff.mp (he ▸ hsub)
    obtain ⟨α, hα, rfl⟩ := mem_image.mp he_in
    exact ⟨α, hα, Subtype.ext he.symm⟩
  · intro α hα
    have hmem1 : ({Sym2.map Sigma.fst α} : Finset (Sym2 V)) ∈
        ((switchComplex d).link σ).level 1 :=
      (((switchComplex d).link σ).mem_level_iff 1 _).mpr
        ⟨((switchComplex d).link σ).down_closed hproj_L
          (singleton_subset_iff.mpr (mem_image_of_mem _ hα)), card_singleton _⟩
    rw [stubPairExtend_of_not_isDiag f (X.1.not_isDiag_of_mem_pairs hα)]
    simp only [hmem1, ↓reduceDIte]

/-- Pushforward law identity: for any function $\psi : \mathcal{R}_{\mathbf{d}}^{(\sigma)}(k) \to
\mathbb{R}$, $\mathbb{E}_{X \sim \pi_{\mathcal{Q}}}[\psi(\Phi(X))] = \mathbb{E}_{\eta \sim
\pi_k^\sigma}[\psi(\eta)]$. -/
theorem probExpect_projPairing {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (ψ : ((switchComplex d).link σ).Level k → ℝ) :
    probExpect (validPairingProb d σ)
      (fun X ↦ ψ ⟨projPairing X.1, projPairing_mem_link_level hd hk hσ X.2⟩) =
      probExpect (((switchComplex d).link σ).faceProb k k) ψ := by
  have _ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  set M : ℕ := ∏ v : V, Nat.factorial (resDeg d σ v)
  have hM_pos : 0 < M := prod_pos fun v _ ↦ Nat.factorial_pos _
  let φ : ValidPairing d σ → ((switchComplex d).link σ).Level k :=
    fun X ↦ ⟨projPairing X.1, projPairing_mem_link_level hd hk hσ X.2⟩
  have hcard_Q : Fintype.card (ValidPairing d σ) =
      (((switchComplex d).link σ).level k).card * M := by
    rw [← card_univ, card_eq_sum_card_image φ univ]
    have hfib : ∀ η ∈ univ.image φ, (univ.filter (fun X ↦ φ X = η)).card = M := by
      intro η _
      have heq_f : univ.filter (fun X : ValidPairing d σ ↦ φ X = η) =
          univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η.1) := by
        ext X; simp [φ, Subtype.ext_iff]
      rw [heq_f, card_validPairing_fiber hd hk hσ η]
    have himg : univ.image φ = univ := by
      ext η; simp only [mem_image, mem_univ, true_and, iff_true]
      have hpos : 0 < (univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η.1)).card := by
        rw [card_validPairing_fiber hd hk hσ η]; exact hM_pos
      obtain ⟨X, hX⟩ := card_pos.mp hpos
      exact ⟨X, Subtype.ext (mem_filter.mp hX).2⟩
    rw [sum_congr rfl hfib, himg, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  rw [probExpect_def, probExpect_def]
  have hgroup :
      (∑ X : ValidPairing d σ, validPairingProb d σ X * ψ (φ X)) =
        ∑ η : ((switchComplex d).link σ).Level k,
          ∑ X ∈ univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η.1),
            (1 / (Fintype.card (ValidPairing d σ) : ℝ)) * ψ η := by
    unfold validPairingProb
    rw [← sum_fiberwise_of_maps_to (g := φ) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun η _ ↦ ?_
    have heq_f : univ.filter (fun X : ValidPairing d σ ↦ φ X = η) =
        univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η.1) := by
      ext X; simp [φ, Subtype.ext_iff]
    rw [heq_f]
    exact sum_congr rfl fun X hX ↦ by
      have hφ : φ X = η := Subtype.ext (mem_filter.mp hX).2
      rw [hφ]
  rw [hgroup]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [sum_const, card_validPairing_fiber hd hk hσ η, nsmul_eq_mul,
    ((switchComplex d).link σ).faceProb_top k η, hcard_Q]
  have hM_def : (∏ v : V, Nat.factorial (resDeg d σ v)) = M := rfl
  rw [hM_def]
  push_cast
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hc_pos : 0 < (((switchComplex d).link σ).level k).card := card_pos.mpr ⟨η.1, η.2⟩
  have hc_ne : ((((switchComplex d).link σ).level k).card : ℝ) ≠ 0 := by positivity
  field_simp [hM_ne, hc_ne]

/-- Basic calculus for $\pi_{\mathcal{Q}}$, $\pi_k^\sigma$, and the lift operator $\mathbf{T}$:
(i) every $\eta' \in \mathcal{R}_{\mathbf{d}}^{(\sigma)}(k)$ has $\prod_{v \in V}
\mathrm{res}_\sigma(v)!$ valid preimages, so $\Phi(X) \sim \pi_k^\sigma$ when $X \sim
\pi_{\mathcal{Q}}$;
(ii) $\mathbb{E}_{X \sim \pi_{\mathcal{Q}}}[(\mathbf{T} f)(X)] = k \,
\mathbb{E}_{e \sim \pi_1^\sigma}[f(e)]$;
(iii) $\mathrm{Var}_{X \sim \pi_{\mathcal{Q}}}((\mathbf{T} f)(X)) =
\mathrm{Var}_{\eta \sim \pi_k^\sigma}(\sum_{e \in \eta} f(e))$;
(iv) $\sum_{\alpha \in \mathrm{Sym2}(\mathcal{S})} p_\alpha \widehat{f}(\alpha)^2 = k
\|f\|_{\pi_1^\sigma}^2$. -/
theorem uniform_projection_lift {d : V → ℕ} (hd : SimpleGraph.IsGraphical d)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ edgeCount d)
    {σ : Finset (Sym2 V)} (hσ : σ ∈ (switchComplex d).level (edgeCount d - k))
    (f : ((switchComplex d).link σ).Level 1 → ℝ) :
    (∀ η' : ((switchComplex d).link σ).Level k,
      (univ.filter (fun X : ValidPairing d σ ↦ projPairing X.1 = η'.1)).card =
        ∏ v : V, Nat.factorial (resDeg d σ v)) ∧
    probExpect (validPairingProb d σ) (fun X ↦ liftOp f X.1) =
      (k : ℝ) * probExpect (((switchComplex d).link σ).faceProb k 1) f ∧
    probVar (validPairingProb d σ) (fun X ↦ liftOp f X.1) =
      probVar (((switchComplex d).link σ).faceProb k k)
        (fun η ↦ ∑ e : ((switchComplex d).link σ).Level 1,
          if e.1 ⊆ η.1 then f e else 0) ∧
    (∑ α : Sym2 (Stub d σ), validMarginal d σ α * (stubPairExtend f α) ^ 2) =
      (k : ℝ) * weightedNormSq (((switchComplex d).link σ).faceProb k 1) f := by
  have _ : Nonempty (ValidPairing d σ) := validPairing_nonempty hd hk hσ
  have hpure : ((switchComplex d).link σ).IsPureOfDim k := by
    have hp := (switchComplex d).isPureOfDim_link (isPureOfDim_switchComplex hd)
      hσ (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hk] at hp
  have hexp_sum : ∀ g : ((switchComplex d).link σ).Level 1 → ℝ,
      probExpect (((switchComplex d).link σ).faceProb k k)
        (fun η ↦ ∑ e : ((switchComplex d).link σ).Level 1,
          if e.1 ⊆ η.1 then g e else 0) =
        (k : ℝ) * probExpect (((switchComplex d).link σ).faceProb k 1) g := fun g ↦ by
    rw [probExpect_def, probExpect_def, mul_sum]
    calc (∑ η : ((switchComplex d).link σ).Level k,
          ((switchComplex d).link σ).faceProb k k η *
            ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then g e else 0)
        = ∑ e : ((switchComplex d).link σ).Level 1,
            (∑ η : ((switchComplex d).link σ).Level k,
              if e.1 ⊆ η.1 then ((switchComplex d).link σ).faceProb k k η else 0) * g e := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun e _ ↦ by
            rw [sum_mul]; exact sum_congr rfl fun η _ ↦ by split_ifs <;> ring
      _ = ∑ e : ((switchComplex d).link σ).Level 1,
            (k : ℝ) * (((switchComplex d).link σ).faceProb k 1 e * g e) := by
          refine sum_congr rfl fun e _ ↦ ?_
          rw [((switchComplex d).link σ).sum_faceProb_top_superset hpure hk1 e,
            Nat.choose_one_right, mul_assoc]
  have hexp_lift : ∀ g : ((switchComplex d).link σ).Level 1 → ℝ,
      probExpect (validPairingProb d σ) (fun X ↦ liftOp g X.1) =
        (k : ℝ) * probExpect (((switchComplex d).link σ).faceProb k 1) g := fun g ↦ by
    have hcongr : (fun X : ValidPairing d σ ↦ liftOp g X.1) =
        fun X ↦ (fun η : ((switchComplex d).link σ).Level k ↦
          ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then g e else 0)
          ⟨projPairing X.1, projPairing_mem_link_level hd hk hσ X.2⟩ :=
      funext fun X ↦ liftOp_eq_sum_projPairing hd hk hσ g X
    rw [hcongr, probExpect_projPairing hd hk hσ
      (fun η ↦ ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then g e else 0),
      hexp_sum g]
  refine ⟨fun η' ↦ card_validPairing_fiber hd hk hσ η', hexp_lift f, ?_, ?_⟩
  · set S_fn : ((switchComplex d).link σ).Level k → ℝ :=
      fun η ↦ ∑ e : ((switchComplex d).link σ).Level 1, if e.1 ⊆ η.1 then f e else 0
    have h1 : probExpect (validPairingProb d σ) (fun X ↦ liftOp f X.1) =
        probExpect (((switchComplex d).link σ).faceProb k k) S_fn := by
      rw [hexp_lift f, ← hexp_sum f]
    have h2 : weightedNormSq (validPairingProb d σ) (fun X ↦ liftOp f X.1) =
        weightedNormSq (((switchComplex d).link σ).faceProb k k) S_fn := by
      rw [weightedNormSq_def, weightedNormSq_def, ← probExpect_def, ← probExpect_def,
        ← probExpect_projPairing hd hk hσ (fun η ↦ S_fn η ^ 2)]
      congr 1; funext X; dsimp only [S_fn]
      rw [liftOp_eq_sum_projPairing hd hk hσ f X]
    rw [probVar_eq_weightedNormSq_sub_sq isProbDist_validPairingProb,
      probVar_eq_weightedNormSq_sub_sq
        (((switchComplex d).link σ).isProbDist_faceProb hpure le_rfl),
      h1, h2]
  · have hlhs :
        (∑ α : Sym2 (Stub d σ), validMarginal d σ α * (stubPairExtend f α) ^ 2) =
          probExpect (validPairingProb d σ) (fun X ↦ liftOp (fun e ↦ f e ^ 2) X.1) := by
      simp only [validMarginal_def, probExpect_def, sum_mul, liftOp_apply]
      rw [sum_comm]
      refine sum_congr rfl fun X _ ↦ ?_
      rw [mul_sum]
      rw [← sum_subset (subset_univ X.1.pairs)]
      · refine sum_congr rfl fun α hα ↦ ?_
        simp only [hα, ↓reduceIte]
        have hsq : (stubPairExtend f α) ^ 2 = stubPairExtend (fun e ↦ f e ^ 2) α := by
          rw [stubPairExtend_of_not_isDiag _ (X.1.not_isDiag_of_mem_pairs hα),
            stubPairExtend_of_not_isDiag _ (X.1.not_isDiag_of_mem_pairs hα)]
          split_ifs <;> simp
        rw [hsq]; ring
      · intro α _ hα; simp [hα]
    rw [hlhs, hexp_lift (fun e ↦ f e ^ 2), probExpect_def, weightedNormSq_def]

end ValidPairingsDefs

end Papers.arxiv_2610_09506
