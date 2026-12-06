module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.ValveDefs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delayed-Relay Hysteresis Properties and Open Relay Variant

Analytical properties of the Visintin closed delayed-relay hysteresis operator and associated
pressure-independent one-way valve flow law, including excursion-set separation, left-continuous
supremum trichotomy, graph admissibility, causality, rate-independence, the evolutionary semigroup
property, operating-mode classification, and the open delayed-relay counterpart, formalized under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.18242».historySup_eq_bot_iff`, `historySup_eq_coe_sSup`,
  `closure_lowerHistorySet_inter_closure_upperHistorySet`,
  `historySup_lowerHistorySet_ne_upperHistorySet`: extended-real excursion supremum API,
  topological separation under continuous inputs, and supremum trichotomy under left-continuous
  inputs.
* `Papers.«arxiv-2610.18242».relayHysteresis_mem_valveModes`,
  `mem_relayGraphSet_relayHysteresis`, `valveFlowLaw_mem_range`, `relayHysteresis_congr_Icc`,
  `valveFlowLaw_congr_Icc`: admissibility in $\mathcal{L}$, valve flow range
  $\{0\} \cup [q_*^-, q_*]$, and causal dependence on $[0, t]$.
* `Papers.«arxiv-2610.18242».relayHysteresis_comp_timeRescaling`, `relayHysteresis_semigroup`:
  rate-independence under positive time rescalings and the evolutionary semigroup identity on
  $[0, t]$.
* `Papers.«arxiv-2610.18242».valveFlowLaw_operating_a`, `valveFlowLaw_operating_b`,
  `valveFlowLaw_operating_c`, `valveFlowLaw_operating_d`, `valveFlowLaw_operating_e`,
  `relayHysteresis_operating_classification`: coincidence of the hysteresis law with the five
  valve operating regimes.
* `Papers.«arxiv-2610.18242».openRelayHysteresis`, `mem_openRelayGraphSet_openRelayHysteresis`,
  `openRelayHysteresis_eq_zero_of_le`, `openRelayHysteresis_eq_one_of_ge`,
  `openRelayHysteresis_comp_timeRescaling`, `openRelayHysteresis_semigroup`: open delayed-relay
  operator and its admissibility, exact threshold switching, rate-independence, and semigroup
  property.

## Source correspondence

* `arXiv:2610.18242v1`, Section 4.1 (`\label{s:descr}`): `\label{e:VOLA}`, `\label{e:TT}`,
  items `\label{i:v-i}`–`\label{i:v-v}`, `\label{e:L}`, `\label{e:hrelay}`, `\label{e:h=H}`,
  `\label{rmk:leftcont}`, `\label{r:caus}`, Proposition 4.4 (`\label{e:Landmvrks}`,
  `\label{e:Zytecki}`), Proposition 4.6, `\label{e:valveA02}`.
* `arXiv:2610.18242v1`, Section 7 (`\label{s:final}`): open delayed-relay admissible graph
  $\mathcal{L}^\circ$, threshold sets $(\mathcal{T}_t^\pm)^\circ$, and induced hysteresis
  operator.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open Set Filter
open scoped Topology

/-! ### Extended-real excursion supremum and threshold separation -/

/-- The extended-real supremum `historySup S` equals `⊥` if and only if `S` is empty. -/
@[simp]
theorem historySup_eq_bot_iff {S : Set ℝ} : historySup S = ⊥ ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    rcases nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
    have hxle : (x : EReal) ≤ historySup S := by
      rw [historySup_def]
      exact le_sSup ⟨x, hx, rfl⟩
    rw [h] at hxle
    exact EReal.coe_ne_bot x (le_bot_iff.mp hxle)
  · rintro rfl
    exact historySup_empty

/-- Monotonicity of `historySup` with respect to set inclusion. -/
theorem historySup_mono {S₁ S₂ : Set ℝ} (h : S₁ ⊆ S₂) : historySup S₁ ≤ historySup S₂ := by
  rw [historySup_def, historySup_def]
  exact sSup_le_sSup (image_mono h)

/-- `historySup` distributes over binary unions as `max`. -/
theorem historySup_union (S₁ S₂ : Set ℝ) :
    historySup (S₁ ∪ S₂) = max (historySup S₁) (historySup S₂) := by
  rw [historySup_def, historySup_def, historySup_def, image_union, sSup_union]

/-- For a nonempty bounded-above real set `S`, `historySup S` coincides with `(sSup S : EReal)`. -/
theorem historySup_eq_coe_sSup {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    historySup S = ((sSup S : ℝ) : EReal) := by
  rw [historySup_def]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd hτ)
  · rcases hne with ⟨x₀, hx₀⟩
    rcases hbdd with ⟨M, hM⟩
    have hbot : sSup ((fun τ : ℝ ↦ (τ : EReal)) '' S) ≠ ⊥ := by
      intro hb
      have hle : (x₀ : EReal) ≤ ⊥ := hb ▸ le_sSup ⟨x₀, hx₀, rfl⟩
      exact EReal.coe_ne_bot x₀ (le_bot_iff.mp hle)
    have htop : sSup ((fun τ : ℝ ↦ (τ : EReal)) '' S) ≠ ⊤ := by
      have hleM : sSup ((fun τ : ℝ ↦ (τ : EReal)) '' S) ≤ (M : EReal) := by
        refine sSup_le ?_
        rintro _ ⟨τ, hτ, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hM hτ)
      intro ht
      rw [ht] at hleM
      exact EReal.coe_ne_top M (top_le_iff.mp hleM)
    lift sSup ((fun τ : ℝ ↦ (τ : EReal)) '' S) to ℝ using ⟨htop, hbot⟩ with r hr
    rw [EReal.coe_le_coe_iff]
    refine csSup_le ⟨x₀, hx₀⟩ fun τ hτ ↦ EReal.coe_le_coe_iff.mp ?_
    rw [hr]
    exact le_sSup ⟨τ, hτ, rfl⟩

/-- Bounds on `historySup S` for a nonempty subset `S ⊆ [a, b]`. -/
theorem historySup_mem_Icc_of_subset {S : Set ℝ} {a b : ℝ} (hS : S ⊆ Icc a b) (hne : S.Nonempty) :
    (a : EReal) ≤ historySup S ∧ historySup S ≤ (b : EReal) := by
  rw [historySup_eq_coe_sSup hne (bddAbove_Icc.mono hS)]
  rcases hne with ⟨x₀, hx₀⟩
  exact ⟨EReal.coe_le_coe_iff.mpr (le_trans (hS hx₀).1 (le_csSup (bddAbove_Icc.mono hS) hx₀)),
    EReal.coe_le_coe_iff.mpr (csSup_le ⟨x₀, hx₀⟩ fun τ hτ ↦ (hS hτ).2)⟩

/-- Upper bound `historySup S ≤ b` for any (possibly empty) subset `S ⊆ (-∞, b]`. -/
theorem historySup_le_coe_of_subset_Iic {S : Set ℝ} {b : ℝ} (hS : S ⊆ Iic b) :
    historySup S ≤ (b : EReal) := by
  rw [historySup_def]
  refine sSup_le ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hS hτ)

private lemma historySup_le_of_mem {S₁ S₂ : Set ℝ} {t : ℝ} (hsub : S₁ ⊆ Iic t) (ht : t ∈ S₂) :
    historySup S₁ ≤ historySup S₂ :=
  le_trans (historySup_le_coe_of_subset_Iic hsub)
    (by rw [historySup_def]; exact le_sSup ⟨t, ht, rfl⟩)

/-- Under a continuous input `η` on `[0, t]` and separated thresholds `qStarMinus < qStarPlus`,
the closures of `lowerHistorySet` and `upperHistorySet` are disjoint. -/
theorem closure_lowerHistorySet_inter_closure_upperHistorySet
    {qStarMinus qStarPlus t : ℝ} {η : ℝ → ℝ}
    (hq : qStarMinus < qStarPlus) (hcont : ContinuousOn η (Icc 0 t)) :
    closure (lowerHistorySet qStarMinus η t) ∩ closure (upperHistorySet qStarPlus η t) = ∅ := by
  ext τ
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hlow, hupp⟩
  have hClosedLow : IsClosed {s ∈ Icc 0 t | η s ≤ qStarMinus} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hClosedUpp : IsClosed {s ∈ Icc 0 t | qStarPlus ≤ η s} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hle : η τ ≤ qStarMinus :=
    (hClosedLow.closure_subset_iff.mpr
      (fun s hs ↦ ⟨((mem_lowerHistorySet_iff _ _ _ _).mp hs).1,
        le_of_lt ((mem_lowerHistorySet_iff _ _ _ _).mp hs).2⟩) hlow).2
  have hge : qStarPlus ≤ η τ :=
    (hClosedUpp.closure_subset_iff.mpr
      (fun s hs ↦ ⟨((mem_upperHistorySet_iff _ _ _ _).mp hs).1,
        le_of_lt ((mem_upperHistorySet_iff _ _ _ _).mp hs).2⟩) hupp).2
  linarith

private lemma le_of_leftCont_csSup {f : ℝ → ℝ} {S : Set ℝ} {c m : ℝ}
    (hne : S.Nonempty) (hbdd : BddAbove S) (hm : sSup S = m)
    (hcont : ContinuousWithinAt f (Iic m) m) (hle : ∀ s ∈ S, f s ≤ c) : f m ≤ c := by
  by_contra! hgt
  have hmem : {x | c < f x} ∈ 𝓝[Iic m] m := hcont.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hgt)
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem with ⟨U, hU, hUsub⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  rcases exists_lt_of_lt_csSup hne (by linarith : m - ε < sSup S) with ⟨s, hs, hs_gt⟩
  have hs_le : s ≤ m := hm ▸ le_csSup hbdd hs
  have hs_ball : s ∈ Metric.ball m ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact not_lt_of_ge (hle s hs) (hUsub ⟨hball hs_ball, hs_le⟩)

private lemma historySup_ne_of_subset_le_ge
    {qStarMinus qStarPlus a b : ℝ} {η : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hq : qStarMinus < qStarPlus)
    (hS₁ : S₁ ⊆ {τ ∈ Icc a b | η τ ≤ qStarMinus})
    (hS₂ : S₂ ⊆ {τ ∈ Icc a b | qStarPlus ≤ η τ})
    (hleft : ∀ s ∈ Ioc a b, ContinuousWithinAt η (Iic s) s)
    (hne : S₁.Nonempty ∨ S₂.Nonempty) :
    historySup S₁ ≠ historySup S₂ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne₁
  · rcases hne with h₁ | hne₂
    · exact absurd rfl h₁.ne_empty
    · rw [historySup_empty]; exact Ne.symm (mt historySup_eq_bot_iff.mp hne₂.ne_empty)
  · rcases S₂.eq_empty_or_nonempty with rfl | hne₂
    · rw [historySup_empty]; exact mt historySup_eq_bot_iff.mp hne₁.ne_empty
    · have hsub₁ : S₁ ⊆ Icc a b := fun τ hτ ↦ (hS₁ hτ).1
      have hsub₂ : S₂ ⊆ Icc a b := fun τ hτ ↦ (hS₂ hτ).1
      rw [historySup_eq_coe_sSup hne₁ (bddAbove_Icc.mono hsub₁),
        historySup_eq_coe_sSup hne₂ (bddAbove_Icc.mono hsub₂)]
      intro heq
      have hsup_eq : sSup S₁ = sSup S₂ := EReal.coe_eq_coe_iff.mp heq
      set τStar := sSup S₁
      have hτStar_Icc : τStar ∈ Icc a b := by
        rcases hne₁ with ⟨x₁, hx₁⟩
        exact ⟨le_trans (hsub₁ hx₁).1 (le_csSup (bddAbove_Icc.mono hsub₁) hx₁),
          csSup_le ⟨x₁, hx₁⟩ fun τ hτ ↦ (hsub₁ hτ).2⟩
      rcases eq_or_lt_of_le hτStar_Icc.1 with h_eq_a | ha_lt
      · rcases hne₁ with ⟨x₁, hx₁⟩; rcases hne₂ with ⟨x₂, hx₂⟩
        have hx₁_eq : x₁ = a := le_antisymm
          (le_trans (le_csSup (bddAbove_Icc.mono hsub₁) hx₁) h_eq_a.symm.le) (hsub₁ hx₁).1
        have hx₂_eq : x₂ = a := le_antisymm
          (le_trans (le_csSup (bddAbove_Icc.mono hsub₂) hx₂) (hsup_eq ▸ h_eq_a.symm).le)
          (hsub₂ hx₂).1
        linarith [hx₁_eq ▸ (hS₁ hx₁).2, hx₂_eq ▸ (hS₂ hx₂).2]
      · have hcont_at := hleft τStar ⟨ha_lt, hτStar_Icc.2⟩
        have hle := le_of_leftCont_csSup hne₁ (bddAbove_Icc.mono hsub₁) rfl hcont_at
          fun s hs ↦ (hS₁ hs).2
        have hge := le_of_leftCont_csSup (f := fun x ↦ -η x) hne₂ (bddAbove_Icc.mono hsub₂)
          hsup_eq.symm hcont_at.neg fun r hr ↦ neg_le_neg (hS₂ hr).2
        linarith

/-- Left-continuous inputs on `(0, t]` cannot attain equal suprema on `lowerHistorySet` and
`upperHistorySet` unless both sets are empty. -/
theorem historySup_lowerHistorySet_ne_upperHistorySet
    {qStarMinus qStarPlus t : ℝ} {η : ℝ → ℝ}
    (hq : qStarMinus < qStarPlus)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s)
    (hne : (lowerHistorySet qStarMinus η t).Nonempty ∨
      (upperHistorySet qStarPlus η t).Nonempty) :
    historySup (lowerHistorySet qStarMinus η t) ≠
      historySup (upperHistorySet qStarPlus η t) :=
  historySup_ne_of_subset_le_ge hq
    (fun _ hs ↦ ⟨((mem_lowerHistorySet_iff _ _ _ _).mp hs).1,
      le_of_lt ((mem_lowerHistorySet_iff _ _ _ _).mp hs).2⟩)
    (fun _ hs ↦ ⟨((mem_upperHistorySet_iff _ _ _ _).mp hs).1,
      le_of_lt ((mem_upperHistorySet_iff _ _ _ _).mp hs).2⟩)
    hleft hne

/-- Supremum trichotomy for `lowerHistorySet` and `upperHistorySet` under left-continuous inputs
on `(0, t]`: either both excursion sets are empty, or their extended-real suprema are strictly
ordered. -/
theorem relayHysteresis_sup_trichotomy
    {qStarMinus qStarPlus t : ℝ} {η : ℝ → ℝ}
    (hq : qStarMinus < qStarPlus)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    (lowerHistorySet qStarMinus η t = ∅ ∧ upperHistorySet qStarPlus η t = ∅) ∨
      historySup (lowerHistorySet qStarMinus η t) <
        historySup (upperHistorySet qStarPlus η t) ∨
      historySup (upperHistorySet qStarPlus η t) <
        historySup (lowerHistorySet qStarMinus η t) := by
  by_cases hempty : lowerHistorySet qStarMinus η t = ∅ ∧ upperHistorySet qStarPlus η t = ∅
  · exact Or.inl hempty
  · right
    have hne : (lowerHistorySet qStarMinus η t).Nonempty ∨
        (upperHistorySet qStarPlus η t).Nonempty := by
      rcases (lowerHistorySet qStarMinus η t).eq_empty_or_nonempty with h₁ | h₁
      · exact Or.inr ((upperHistorySet qStarPlus η t).eq_empty_or_nonempty.resolve_left
          fun h₂ ↦ hempty ⟨h₁, h₂⟩)
      · exact Or.inl h₁
    exact lt_or_gt_of_ne (historySup_lowerHistorySet_ne_upperHistorySet hq hleft hne)

/-- Evaluation of `relayHysteresis` when both excursion sets are empty. -/
theorem relayHysteresis_eq_init_of_empty {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (hminus : lowerHistorySet qStarMinus η t = ∅)
    (hplus : upperHistorySet qStarPlus η t = ∅) :
    relayHysteresis qStarMinus qStarPlus η h₀ t = h₀ := by
  rw [relayHysteresis_def]; simp [hminus, hplus]

/-- Evaluation of `relayHysteresis` when the upper excursion supremum exceeds the lower one. -/
theorem relayHysteresis_eq_one_of_lt {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (hlt : historySup (lowerHistorySet qStarMinus η t) <
      historySup (upperHistorySet qStarPlus η t)) :
    relayHysteresis qStarMinus qStarPlus η h₀ t = 1 := by
  have hne : ¬ (lowerHistorySet qStarMinus η t = ∅ ∧ upperHistorySet qStarPlus η t = ∅) :=
    fun ⟨h₁, h₂⟩ ↦ lt_irrefl _ (h₁ ▸ h₂ ▸ hlt)
  rw [relayHysteresis_def]; simp [hne, hlt]

/-- Evaluation of `relayHysteresis` when the lower excursion supremum exceeds the upper one. -/
theorem relayHysteresis_eq_zero_of_gt {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (hgt : historySup (upperHistorySet qStarPlus η t) <
      historySup (lowerHistorySet qStarMinus η t)) :
    relayHysteresis qStarMinus qStarPlus η h₀ t = 0 := by
  have hne : ¬ (lowerHistorySet qStarMinus η t = ∅ ∧ upperHistorySet qStarPlus η t = ∅) :=
    fun ⟨h₁, h₂⟩ ↦ lt_irrefl _ (h₁ ▸ h₂ ▸ hgt)
  rw [relayHysteresis_def]; simp [hne, not_lt_of_gt hgt]

/-! ### Admissibility in $\mathcal{L}$, valve flow range, and causality -/

/-- The closed delayed-relay output belongs to `valveModes = {0, 1}` whenever `h₀ ∈ valveModes`. -/
theorem relayHysteresis_mem_valveModes (qStarMinus qStarPlus : ℝ) (η : ℝ → ℝ) {h₀ : ℝ} (t : ℝ)
    (hh₀ : h₀ ∈ valveModes) :
    relayHysteresis qStarMinus qStarPlus η h₀ t ∈ valveModes := by
  rw [relayHysteresis_def]; dsimp only
  split_ifs
  · exact hh₀
  · exact mem_valveModes_iff.mpr (Or.inr rfl)
  · exact mem_valveModes_iff.mpr (Or.inl rfl)

/-- Admissibility `(η t, H[η, h₀](t)) ∈ relayGraphSet` for nonnegative left-continuous inputs on
`[0, t]` starting in `relayGraphSet`. -/
theorem mem_relayGraphSet_relayHysteresis
    {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (ht : 0 ≤ t) (hq : qStarMinus < qStarPlus)
    (hinit : (η 0, h₀) ∈ relayGraphSet qStarMinus qStarPlus)
    (hnonneg : ∀ s ∈ Icc 0 t, 0 ≤ η s)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    (η t, relayHysteresis qStarMinus qStarPlus η h₀ t) ∈ relayGraphSet qStarMinus qStarPlus := by
  have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hηt_nonneg : 0 ≤ η t := hnonneg t ht_mem
  rcases relayHysteresis_sup_trichotomy hq hleft with ⟨hemp_m, hemp_p⟩ | hlt | hgt
  · rw [relayHysteresis_eq_init_of_empty hemp_m hemp_p]
    have hge : qStarMinus ≤ η t := by
      by_contra! h
      exact (hemp_m ▸ (mem_lowerHistorySet_iff _ _ _ _).mpr ⟨ht_mem, h⟩ : t ∈ (∅ : Set ℝ))
    have hle : η t ≤ qStarPlus := by
      by_contra! h
      exact (hemp_p ▸ (mem_upperHistorySet_iff _ _ _ _).mpr ⟨ht_mem, h⟩ : t ∈ (∅ : Set ℝ))
    rcases (mem_relayGraphSet_iff _ _ _).mp hinit with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (mem_relayGraphSet_iff _ _ _).mpr (Or.inl ⟨⟨hηt_nonneg, hle⟩, rfl⟩)
    · exact (mem_relayGraphSet_iff _ _ _).mpr (Or.inr ⟨hge, rfl⟩)
  · rw [relayHysteresis_eq_one_of_lt hlt]
    refine (mem_relayGraphSet_iff _ _ _).mpr (Or.inr ⟨?_, rfl⟩)
    by_contra! hlt_t
    exact not_lt_of_ge (historySup_le_of_mem
      (fun _ hs ↦ ((mem_upperHistorySet_iff _ _ _ _).mp hs).1.2)
      ((mem_lowerHistorySet_iff _ _ _ _).mpr ⟨ht_mem, hlt_t⟩)) hlt
  · rw [relayHysteresis_eq_zero_of_gt hgt]
    refine (mem_relayGraphSet_iff _ _ _).mpr (Or.inl ⟨⟨hηt_nonneg, ?_⟩, rfl⟩)
    by_contra! hgt_t
    exact not_lt_of_ge (historySup_le_of_mem
      (fun _ hs ↦ ((mem_lowerHistorySet_iff _ _ _ _).mp hs).1.2)
      ((mem_upperHistorySet_iff _ _ _ _).mpr ⟨ht_mem, hgt_t⟩)) hgt

private lemma demandFlow_pos_of_stateDomain {a : ℝ} {u : ℝ × ℝ} (ha : 0 < a)
    (hu : u ∈ stateDomain) : 0 < demandFlow a u := by
  have hu1 : 0 < u.1 := mem_stateDomain_iff.mp hu
  by_cases hv : a ≤ velocity u
  · rw [demandFlow_of_ge hv]
    rw [velocity_def, le_div_iff₀ hu1] at hv
    exact lt_of_lt_of_le (mul_pos ha hu1) hv
  · rw [demandFlow_of_lt (lt_of_not_ge hv), subsonicDemand_def]
    exact mul_pos (div_pos (mul_pos ha hu1) (Real.exp_pos 1)) (Real.exp_pos _)

/-- Admissibility of `(demandFlow a (uL0 t), H[demandFlow a ∘ uL0, h₀](t))` in `relayGraphSet`. -/
theorem mem_relayGraphSet_demandFlow_relayHysteresis
    {a qStarMinus qStarPlus h₀ t : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hq : qStarMinus < qStarPlus)
    (hu : ∀ s ∈ Icc 0 t, uL0 s ∈ stateDomain)
    (hinit : (demandFlow a (uL0 0), h₀) ∈ relayGraphSet qStarMinus qStarPlus)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt (fun r ↦ demandFlow a (uL0 r)) (Iic s) s) :
    (demandFlow a (uL0 t),
      relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ t) ∈
        relayGraphSet qStarMinus qStarPlus :=
  mem_relayGraphSet_relayHysteresis ht hq hinit
    (fun s hs ↦ le_of_lt (demandFlow_pos_of_stateDomain ha (hu s hs))) hleft

/-- For thresholds `qStarMinus ≤ qStar < qStarPlus` and left-continuous demand history on `[0, t]`,
the valve flow `valveFlowLaw` takes values in `{0} ∪ [qStarMinus, qStar]`. -/
theorem valveFlowLaw_mem_range
    {a qStarMinus qStar qStarPlus h₀ t : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hq1 : qStarMinus ≤ qStar) (hq2 : qStar < qStarPlus)
    (hu : ∀ s ∈ Icc 0 t, uL0 s ∈ stateDomain)
    (hinit : (demandFlow a (uL0 0), h₀) ∈ relayGraphSet qStarMinus qStarPlus)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt (fun r ↦ demandFlow a (uL0 r)) (Iic s) s) :
    valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t ∈
      ({0} : Set ℝ) ∪ Icc qStarMinus qStar := by
  have hadm := mem_relayGraphSet_demandFlow_relayHysteresis ha ht (lt_of_le_of_lt hq1 hq2)
    hu hinit hleft
  rw [valveFlowLaw_def]
  rcases (mem_relayGraphSet_iff _ _ _).mp hadm with ⟨_, hh0⟩ | ⟨hge, hh1⟩
  · dsimp only at hh0
    rw [hh0, zero_mul]
    exact Or.inl rfl
  · dsimp only at hge hh1
    rw [hh1, one_mul]
    exact Or.inr ⟨le_min hq1 hge, min_le_left _ _⟩

/-- `lowerHistorySet` depends only on the values of the input on `[0, t]`. -/
theorem lowerHistorySet_congr_Icc {qStarMinus t : ℝ} {η₁ η₂ : ℝ → ℝ}
    (h : ∀ s ∈ Icc 0 t, η₁ s = η₂ s) :
    lowerHistorySet qStarMinus η₁ t = lowerHistorySet qStarMinus η₂ t := by
  ext s
  simp only [mem_lowerHistorySet_iff]
  exact and_congr_right fun hs ↦ by rw [h s hs]

/-- `upperHistorySet` depends only on the values of the input on `[0, t]`. -/
theorem upperHistorySet_congr_Icc {qStarPlus t : ℝ} {η₁ η₂ : ℝ → ℝ}
    (h : ∀ s ∈ Icc 0 t, η₁ s = η₂ s) :
    upperHistorySet qStarPlus η₁ t = upperHistorySet qStarPlus η₂ t := by
  ext s
  simp only [mem_upperHistorySet_iff]
  exact and_congr_right fun hs ↦ by rw [h s hs]

/-- Causality of `relayHysteresis`: the output at time `t` depends only on the input history on
`[0, t]`. -/
theorem relayHysteresis_congr_Icc {qStarMinus qStarPlus h₀ t : ℝ} {η₁ η₂ : ℝ → ℝ}
    (h : ∀ s ∈ Icc 0 t, η₁ s = η₂ s) :
    relayHysteresis qStarMinus qStarPlus η₁ h₀ t =
      relayHysteresis qStarMinus qStarPlus η₂ h₀ t := by
  rw [relayHysteresis_def, relayHysteresis_def, lowerHistorySet_congr_Icc h,
    upperHistorySet_congr_Icc h]

/-- Causality of `valveFlowLaw`: the valve flow at time `t ≥ 0` depends only on the upstream trace
on `[0, t]`. -/
theorem valveFlowLaw_congr_Icc {a qStarMinus qStar qStarPlus h₀ t : ℝ} {u₁ u₂ : ℝ → ℝ × ℝ}
    (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, u₁ s = u₂ s) :
    valveFlowLaw a qStarMinus qStar qStarPlus u₁ h₀ t =
      valveFlowLaw a qStarMinus qStar qStarPlus u₂ h₀ t := by
  rw [valveFlowLaw_def, valveFlowLaw_def,
    relayHysteresis_congr_Icc (fun s hs ↦ by rw [h s hs]), h t ⟨ht, le_rfl⟩]

/-! ### Rate-independence and evolutionary semigroup property -/

private lemma strictMonoOn_bijOn_Ici_zero_and_image_Icc {φ : ℝ → ℝ} {t : ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0)) (ht : 0 ≤ t) :
    φ 0 = 0 ∧ φ '' Icc 0 t = Icc 0 (φ t) := by
  have h0_mem : (0 : ℝ) ∈ Ici 0 := le_rfl
  have hφ0_nonneg : 0 ≤ φ 0 := hbij.mapsTo h0_mem
  rcases hbij.surjOn h0_mem with ⟨x₀, hx₀, hφx₀⟩
  have hx₀_eq : x₀ = 0 := by
    by_contra hx_ne
    have hx_pos : 0 < x₀ := lt_of_le_of_ne hx₀ (Ne.symm hx_ne)
    have hlt : φ 0 < φ x₀ := hmono h0_mem hx₀ hx_pos
    linarith
  have hφ0 : φ 0 = 0 := hx₀_eq ▸ hφx₀
  refine ⟨hφ0, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨hφ0 ▸ hmono.monotoneOn h0_mem hs.1 hs.1,
      hmono.monotoneOn hs.1 ht hs.2⟩
  · intro y hy
    rcases hbij.surjOn hy.1 with ⟨s, hs, rfl⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    by_contra! hts
    exact not_lt_of_ge hy.2 (hmono ht hs hts)

private lemma sSup_image_eq_of_strictMonoOn_image_Icc {φ : ℝ → ℝ} {t : ℝ} {S : Set ℝ}
    (hmono : StrictMonoOn φ (Icc 0 t)) (him : φ '' Icc 0 t = Icc 0 (φ t))
    (hS : S ⊆ Icc 0 t) (hne : S.Nonempty) :
    sSup (φ '' S) = φ (sSup S) := by
  have hsub_im : φ '' S ⊆ Icc 0 (φ t) := him ▸ image_mono hS
  have hne_im : (φ '' S).Nonempty := hne.image φ
  have hm_mem : sSup S ∈ Icc 0 t := by
    rcases hne with ⟨x₀, hx₀⟩
    exact ⟨le_trans (hS hx₀).1 (le_csSup (bddAbove_Icc.mono hS) hx₀),
      csSup_le ⟨x₀, hx₀⟩ fun s hs ↦ (hS hs).2⟩
  have hy_mem : sSup (φ '' S) ∈ Icc 0 (φ t) := by
    rcases hne_im with ⟨y₀, hy₀⟩
    exact ⟨le_trans (hsub_im hy₀).1 (le_csSup (bddAbove_Icc.mono hsub_im) hy₀),
      csSup_le ⟨y₀, hy₀⟩ fun y hy ↦ (hsub_im hy).2⟩
  rw [← him] at hy_mem
  rcases hy_mem with ⟨r, hr, hφr⟩
  have hle1 : sSup (φ '' S) ≤ φ (sSup S) := by
    refine csSup_le hne_im ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hmono.monotoneOn (hS hs) hm_mem (le_csSup (bddAbove_Icc.mono hS) hs)
  have hm_le_r : sSup S ≤ r := by
    refine csSup_le hne fun s hs ↦ ?_
    by_contra! hrs
    have hlt : φ r < φ s := hmono hr (hS hs) hrs
    have hle_sup : φ s ≤ sSup (φ '' S) :=
      le_csSup (bddAbove_Icc.mono hsub_im) ⟨s, hs, rfl⟩
    linarith
  exact le_antisymm hle1 (hφr ▸ hmono.monotoneOn hm_mem hr hm_le_r)

private lemma historySup_image_lt_iff {φ : ℝ → ℝ} {t : ℝ} {S₁ S₂ : Set ℝ}
    (hmono : StrictMonoOn φ (Icc 0 t)) (him : φ '' Icc 0 t = Icc 0 (φ t))
    (hS₁ : S₁ ⊆ Icc 0 t) (hS₂ : S₂ ⊆ Icc 0 t) :
    historySup (φ '' S₁) < historySup (φ '' S₂) ↔ historySup S₁ < historySup S₂ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne₁
  · rcases S₂.eq_empty_or_nonempty with rfl | hne₂
    · simp
    · rw [image_empty, historySup_empty,
        historySup_eq_coe_sSup (hne₂.image φ) (bddAbove_Icc.mono (him ▸ image_mono hS₂)),
        historySup_eq_coe_sSup hne₂ (bddAbove_Icc.mono hS₂)]
      exact ⟨fun _ ↦ EReal.bot_lt_coe _, fun _ ↦ EReal.bot_lt_coe _⟩
  · rcases S₂.eq_empty_or_nonempty with rfl | hne₂
    · simp
    · rw [historySup_eq_coe_sSup (hne₁.image φ) (bddAbove_Icc.mono (him ▸ image_mono hS₁)),
        historySup_eq_coe_sSup (hne₂.image φ) (bddAbove_Icc.mono (him ▸ image_mono hS₂)),
        historySup_eq_coe_sSup hne₁ (bddAbove_Icc.mono hS₁),
        historySup_eq_coe_sSup hne₂ (bddAbove_Icc.mono hS₂),
        sSup_image_eq_of_strictMonoOn_image_Icc hmono him hS₁ hne₁,
        sSup_image_eq_of_strictMonoOn_image_Icc hmono him hS₂ hne₂,
        EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      have hm₁ : sSup S₁ ∈ Icc 0 t := by
        rcases hne₁ with ⟨x, hx⟩
        exact ⟨le_trans (hS₁ hx).1 (le_csSup (bddAbove_Icc.mono hS₁) hx),
          csSup_le ⟨x, hx⟩ fun s hs ↦ (hS₁ hs).2⟩
      have hm₂ : sSup S₂ ∈ Icc 0 t := by
        rcases hne₂ with ⟨x, hx⟩
        exact ⟨le_trans (hS₂ hx).1 (le_csSup (bddAbove_Icc.mono hS₂) hx),
          csSup_le ⟨x, hx⟩ fun s hs ↦ (hS₂ hs).2⟩
      exact ⟨fun hlt ↦ by
          by_contra! hge
          exact not_lt_of_ge (hmono.monotoneOn hm₂ hm₁ hge) hlt,
        fun hlt ↦ hmono hm₁ hm₂ hlt⟩

/-- Image identity `φ '' lowerHistorySet qStarMinus (η ∘ φ) t = lowerHistorySet qStarMinus η (φ t)`
under any map `φ` sending `[0, t]` onto `[0, φ t]`. -/
theorem image_lowerHistorySet_comp {qStarMinus t : ℝ} {η φ : ℝ → ℝ}
    (him : φ '' Icc 0 t = Icc 0 (φ t)) :
    φ '' lowerHistorySet qStarMinus (η ∘ φ) t = lowerHistorySet qStarMinus η (φ t) := by
  ext u
  simp only [mem_image, mem_lowerHistorySet_iff, Function.comp_apply]
  constructor
  · rintro ⟨s, ⟨hs, hlt⟩, rfl⟩
    exact ⟨him ▸ ⟨s, hs, rfl⟩, hlt⟩
  · rintro ⟨hu, hlt⟩
    rw [← him] at hu
    rcases hu with ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs, hlt⟩, rfl⟩

/-- Image identity `φ '' upperHistorySet qStarPlus (η ∘ φ) t = upperHistorySet qStarPlus η (φ t)`
under any map `φ` sending `[0, t]` onto `[0, φ t]`. -/
theorem image_upperHistorySet_comp {qStarPlus t : ℝ} {η φ : ℝ → ℝ}
    (him : φ '' Icc 0 t = Icc 0 (φ t)) :
    φ '' upperHistorySet qStarPlus (η ∘ φ) t = upperHistorySet qStarPlus η (φ t) := by
  ext u
  simp only [mem_image, mem_upperHistorySet_iff, Function.comp_apply]
  constructor
  · rintro ⟨s, ⟨hs, hgt⟩, rfl⟩
    exact ⟨him ▸ ⟨s, hs, rfl⟩, hgt⟩
  · rintro ⟨hu, hgt⟩
    rw [← him] at hu
    rcases hu with ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hs, hgt⟩, rfl⟩

/-- Rate-independence of `relayHysteresis` on `[0, t]` for any strictly increasing map `φ` sending
`[0, t]` onto `[0, φ t]` (satisfied in particular by any continuous strictly increasing `φ` on
`[0, +∞)` with `φ 0 = 0`). -/
theorem relayHysteresis_comp_of_image_Icc {qStarMinus qStarPlus h₀ t : ℝ} {η φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Icc 0 t)) (him : φ '' Icc 0 t = Icc 0 (φ t)) :
    relayHysteresis qStarMinus qStarPlus (η ∘ φ) h₀ t =
      relayHysteresis qStarMinus qStarPlus η h₀ (φ t) := by
  have hsub₁ : lowerHistorySet qStarMinus (η ∘ φ) t ⊆ Icc 0 t :=
    fun _ hs ↦ ((mem_lowerHistorySet_iff _ _ _ _).mp hs).1
  have hsub₂ : upperHistorySet qStarPlus (η ∘ φ) t ⊆ Icc 0 t :=
    fun _ hs ↦ ((mem_upperHistorySet_iff _ _ _ _).mp hs).1
  rw [relayHysteresis_def, relayHysteresis_def, ← image_lowerHistorySet_comp him,
    ← image_upperHistorySet_comp him]
  simp only [image_eq_empty, historySup_image_lt_iff hmono him hsub₁ hsub₂]

/-- Rate-independence of `relayHysteresis` under any continuous strictly increasing map `φ` on
`[0, +∞)` fixing `0`. -/
theorem relayHysteresis_comp_continuous_strictMonoOn
    {qStarMinus qStarPlus h₀ t : ℝ} {η φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hcont : ContinuousOn φ (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    (ht : 0 ≤ t) :
    relayHysteresis qStarMinus qStarPlus (η ∘ φ) h₀ t =
      relayHysteresis qStarMinus qStarPlus η h₀ (φ t) := by
  refine relayHysteresis_comp_of_image_Icc (hmono.mono Icc_subset_Ici_self) ?_
  rw [(hcont.mono Icc_subset_Ici_self).image_Icc_of_monotoneOn ht
    (hmono.monotoneOn.mono Icc_subset_Ici_self), hφ0]

/-- Rate-independence of `relayHysteresis` under any strictly increasing bijection (in particular,
any increasing homeomorphism) `φ` of `[0, +∞)` onto itself. -/
theorem relayHysteresis_comp_timeRescaling {qStarMinus qStarPlus h₀ t : ℝ} {η φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0)) (ht : 0 ≤ t) :
    relayHysteresis qStarMinus qStarPlus (η ∘ φ) h₀ t =
      relayHysteresis qStarMinus qStarPlus η h₀ (φ t) :=
  relayHysteresis_comp_of_image_Icc (hmono.mono Icc_subset_Ici_self)
    (strictMonoOn_bijOn_Ici_zero_and_image_Icc hbij hmono ht).2

/-- Rate-independence of the hysteretic valve operator applied to the demand history
`demandFlow a ∘ uL0` under any strictly increasing bijection `φ` of `[0, +∞)`. -/
theorem relayHysteresis_demandFlow_comp_timeRescaling
    {a qStarMinus qStarPlus h₀ t : ℝ} {uL0 : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0)) (ht : 0 ≤ t) :
    relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a ((uL0 ∘ φ) s)) h₀ t =
      relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ (φ t) :=
  relayHysteresis_comp_timeRescaling (η := fun s ↦ demandFlow a (uL0 s)) hbij hmono ht

private lemma historySup_shift_lt_iff {τ t : ℝ} {S₁ S₂ : Set ℝ}
    (hS₁ : S₁ ⊆ Icc 0 (t - τ)) (hS₂ : S₂ ⊆ Icc 0 (t - τ)) :
    historySup S₁ < historySup S₂ ↔
      historySup ((· + τ) '' S₁) < historySup ((· + τ) '' S₂) := by
  have hbdd_shift : ∀ {S : Set ℝ}, S ⊆ Icc 0 (t - τ) → BddAbove ((· + τ) '' S) := by
    intro S hS
    refine ⟨t, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    linarith [(hS hr).2]
  rcases S₁.eq_empty_or_nonempty with rfl | hne₁
  · rcases S₂.eq_empty_or_nonempty with rfl | hne₂
    · simp
    · rw [image_empty, historySup_empty,
        historySup_eq_coe_sSup hne₂ (bddAbove_Icc.mono hS₂),
        historySup_eq_coe_sSup (hne₂.image _) (hbdd_shift hS₂)]
      exact ⟨fun _ ↦ EReal.bot_lt_coe _, fun _ ↦ EReal.bot_lt_coe _⟩
  · rcases S₂.eq_empty_or_nonempty with rfl | hne₂
    · simp
    · have hsup_add : ∀ {S : Set ℝ}, S ⊆ Icc 0 (t - τ) → S.Nonempty →
          sSup ((· + τ) '' S) = sSup S + τ := by
        intro S hS hne
        refine le_antisymm (csSup_le (hne.image _) ?_) ?_
        · rintro _ ⟨r, hr, rfl⟩
          linarith [le_csSup (bddAbove_Icc.mono hS) hr]
        · have hle : sSup S ≤ sSup ((· + τ) '' S) - τ :=
            csSup_le hne fun r hr ↦ by linarith [le_csSup (hbdd_shift hS) ⟨r, hr, rfl⟩]
          linarith
      rw [historySup_eq_coe_sSup hne₁ (bddAbove_Icc.mono hS₁),
        historySup_eq_coe_sSup hne₂ (bddAbove_Icc.mono hS₂),
        historySup_eq_coe_sSup (hne₁.image _) (hbdd_shift hS₁),
        historySup_eq_coe_sSup (hne₂.image _) (hbdd_shift hS₂),
        hsup_add hS₁ hne₁, hsup_add hS₂ hne₂, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma relayFormula_semigroup
    {qStarMinus qStarPlus h₀ τ t : ℝ} {η : ℝ → ℝ} {PMinus PPlus : ℝ → Prop}
    (hq : qStarMinus < qStarPlus) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hPM : ∀ x, PMinus x → x ≤ qStarMinus) (hPP : ∀ x, PPlus x → qStarPlus ≤ x)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    let F := fun (η' : ℝ → ℝ) (hInit r : ℝ) ↦
      let sM := {s ∈ Icc 0 r | PMinus (η' s)}
      let sP := {s ∈ Icc 0 r | PPlus (η' s)}
      if sM = ∅ ∧ sP = ∅ then hInit
      else if historySup sM < historySup sP then (1 : ℝ) else 0
    F η h₀ t = F (fun r ↦ η (r + τ)) (F η h₀ τ) (t - τ) := by
  intro F
  have him : ∀ P : ℝ → Prop,
      (· + τ) '' {r ∈ Icc 0 (t - τ) | P (η (r + τ))} = {s ∈ Icc τ t | P (η s)} := by
    intro P; ext s; simp only [mem_image, mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨r, ⟨⟨h1, h2⟩, hp⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3 ▸ hp⟩,
      fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨s - τ, ⟨⟨by linarith, by linarith⟩, by simpa using hp⟩, by ring⟩⟩
  have hunion : ∀ P : ℝ → Prop,
      {s ∈ Icc 0 t | P (η s)} = {s ∈ Icc 0 τ | P (η s)} ∪ {s ∈ Icc τ t | P (η s)} := by
    intro P; ext s; simp only [mem_union, mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ (le_total s τ).elim (fun h ↦ Or.inl ⟨⟨h1, h⟩, hp⟩)
        (fun h ↦ Or.inr ⟨⟨h, h2⟩, hp⟩),
      fun h ↦ h.elim (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1, le_trans h2 hτt⟩, hp⟩)
        (fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨le_trans hτ0 h1, h2⟩, hp⟩)⟩
  have himM := him PMinus; have himP := him PPlus
  have hunionM := hunion PMinus; have hunionP := hunion PPlus
  set sM_t := {s ∈ Icc 0 t | PMinus (η s)}; set sP_t := {s ∈ Icc 0 t | PPlus (η s)}
  set sM_τ := {s ∈ Icc 0 τ | PMinus (η s)}; set sP_τ := {s ∈ Icc 0 τ | PPlus (η s)}
  set sM_sh := {r ∈ Icc 0 (t - τ) | PMinus (η (r + τ))}
  set sP_sh := {r ∈ Icc 0 (t - τ) | PPlus (η (r + τ))}
  set sM_tail := {s ∈ Icc τ t | PMinus (η s)}; set sP_tail := {s ∈ Icc τ t | PPlus (η s)}
  have hMτ_le : historySup sM_τ ≤ (τ : EReal) := historySup_le_coe_of_subset_Iic fun _ hs ↦ hs.1.2
  have hPτ_le : historySup sP_τ ≤ (τ : EReal) := historySup_le_coe_of_subset_Iic fun _ hs ↦ hs.1.2
  by_cases hemp_sh : sM_sh = ∅ ∧ sP_sh = ∅
  · have htailM : sM_tail = ∅ := by rw [← himM, hemp_sh.1, image_empty]
    have htailP : sP_tail = ∅ := by rw [← himP, hemp_sh.2, image_empty]
    have heqM : sM_t = sM_τ := by rw [hunionM, htailM, union_empty]
    have heqP : sP_t = sP_τ := by rw [hunionP, htailP, union_empty]
    dsimp only [F]
    simp only [sM_t, sP_t, sM_sh, sP_sh, hemp_sh, and_self, ↓reduceIte, heqM, heqP]
    rfl
  · by_cases hlt_sh : historySup sM_sh < historySup sP_sh
    · have hlt_tail : historySup sM_tail < historySup sP_tail := by
        rw [← himM, ← himP]
        exact (historySup_shift_lt_iff (S₁ := sM_sh) (S₂ := sP_sh)
          (fun _ hs ↦ hs.1) (fun _ hs ↦ hs.1)).mp hlt_sh
      have hne_tailP : sP_tail.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
        rw [he, historySup_empty] at hlt_tail; exact not_lt_bot hlt_tail
      have hτ_le : (τ : EReal) ≤ historySup sP_tail :=
        (historySup_mem_Icc_of_subset (S := sP_tail) (fun _ hs ↦ hs.1) hne_tailP).1
      have hsupP : historySup sP_t = historySup sP_tail := by
        rw [hunionP, historySup_union, max_eq_right (le_trans hPτ_le hτ_le)]
      have hsupM : historySup sM_t ≤ historySup sP_t := by
        rw [hunionM, historySup_union, hsupP]
        exact max_le (le_trans hMτ_le hτ_le) (le_of_lt hlt_tail)
      have hne_t : sM_t.Nonempty ∨ sP_t.Nonempty :=
        Or.inr (hne_tailP.mono (by rw [hunionP]; exact subset_union_right))
      have hlt_t : historySup sM_t < historySup sP_t := lt_of_le_of_ne hsupM
        (historySup_ne_of_subset_le_ge hq (fun _ hs ↦ ⟨hs.1, hPM _ hs.2⟩)
          (fun _ hs ↦ ⟨hs.1, hPP _ hs.2⟩) hleft hne_t)
      have hnot_emp : ¬ (sM_t = ∅ ∧ sP_t = ∅) := fun ⟨_, h₂⟩ ↦
        hne_tailP.ne_empty (eq_empty_of_subset (by rw [hunionP]; exact subset_union_right) h₂)
      dsimp only [F]
      simp only [sM_t, sP_t, sM_sh, sP_sh, hnot_emp, hemp_sh, hlt_t, hlt_sh, ↓reduceIte]
    · have hne_sh : sM_sh.Nonempty ∨ sP_sh.Nonempty := by
        rcases sM_sh.eq_empty_or_nonempty with h₁ | h₁
        · exact Or.inr (sP_sh.eq_empty_or_nonempty.resolve_left fun h₂ ↦ hemp_sh ⟨h₁, h₂⟩)
        · exact Or.inl h₁
      have hleft_sh : ∀ r ∈ Ioc 0 (t - τ), ContinuousWithinAt (fun u ↦ η (u + τ)) (Iic r) r := by
        intro r ⟨hr1, hr2⟩
        exact ContinuousWithinAt.comp (f := fun u ↦ u + τ) (g := η)
          (hleft (r + τ) ⟨by linarith, by linarith⟩)
          (continuous_id.add continuous_const).continuousWithinAt
          (fun u hu ↦ by rw [mem_Iic] at hu ⊢; linarith)
      have hgt_sh : historySup sP_sh < historySup sM_sh :=
        lt_of_le_of_ne (le_of_not_gt hlt_sh)
          (historySup_ne_of_subset_le_ge (S₁ := sM_sh) (S₂ := sP_sh) hq
            (fun _ hr ↦ ⟨hr.1, hPM _ hr.2⟩) (fun _ hr ↦ ⟨hr.1, hPP _ hr.2⟩) hleft_sh hne_sh).symm
      have hgt_tail : historySup sP_tail < historySup sM_tail := by
        rw [← himP, ← himM]
        exact (historySup_shift_lt_iff (S₁ := sP_sh) (S₂ := sM_sh)
          (fun _ hs ↦ hs.1) (fun _ hs ↦ hs.1)).mp hgt_sh
      have hne_tailM : sM_tail.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
        rw [he, historySup_empty] at hgt_tail; exact not_lt_bot hgt_tail
      have hτ_le : (τ : EReal) ≤ historySup sM_tail :=
        (historySup_mem_Icc_of_subset (S := sM_tail) (fun _ hs ↦ hs.1) hne_tailM).1
      have hsupM : historySup sM_t = historySup sM_tail := by
        rw [hunionM, historySup_union, max_eq_right (le_trans hMτ_le hτ_le)]
      have hnot_lt_t : ¬ (historySup sM_t < historySup sP_t) := not_lt_of_ge <| by
        rw [hunionP, historySup_union, hsupM]
        exact max_le (le_trans hPτ_le hτ_le) (le_of_lt hgt_tail)
      have hnot_emp : ¬ (sM_t = ∅ ∧ sP_t = ∅) := fun ⟨h₁, _⟩ ↦
        hne_tailM.ne_empty (eq_empty_of_subset (by rw [hunionM]; exact subset_union_right) h₁)
      dsimp only [F]
      simp only [sM_t, sP_t, sM_sh, sP_sh, hnot_emp, hemp_sh, hnot_lt_t, hlt_sh, ↓reduceIte]

/-- Initial-time consistency `H[η, h₀](0) = h₀` whenever `(η 0, h₀) ∈ relayGraphSet`. -/
theorem relayHysteresis_zero {qStarMinus qStarPlus h₀ : ℝ} {η : ℝ → ℝ}
    (hinit : (η 0, h₀) ∈ relayGraphSet qStarMinus qStarPlus) :
    relayHysteresis qStarMinus qStarPlus η h₀ 0 = h₀ := by
  rcases (mem_relayGraphSet_iff _ _ _).mp hinit with ⟨⟨_, hle⟩, rfl⟩ | ⟨hge, rfl⟩
  · have hempP : upperHistorySet qStarPlus η 0 = ∅ := by
      ext r; simp only [mem_upperHistorySet_iff, Icc_self, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact not_lt_of_ge hle
    rw [relayHysteresis_def]; simp [hempP]
  · have hempM : lowerHistorySet qStarMinus η 0 = ∅ := by
      ext r; simp only [mem_lowerHistorySet_iff, Icc_self, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact not_lt_of_ge hge
    by_cases hempP : upperHistorySet qStarPlus η 0 = ∅
    · exact relayHysteresis_eq_init_of_empty hempM hempP
    · have hneP : (upperHistorySet qStarPlus η 0).Nonempty := nonempty_iff_ne_empty.mpr hempP
      refine relayHysteresis_eq_one_of_lt ?_
      rw [hempM, historySup_empty, historySup_eq_coe_sSup hneP
        (bddAbove_Icc.mono fun _ hr ↦ ((mem_upperHistorySet_iff _ _ _ _).mp hr).1)]
      exact EReal.bot_lt_coe _

/-- Evolutionary semigroup property of `relayHysteresis` on `[0, t]` for left-continuous inputs on
`(0, t]`: advancing from `0` to `t` coincides with advancing from `0` to `τ` followed by advancing
the shifted input `r ↦ η (r + τ)` over `t - τ`. -/
theorem relayHysteresis_semigroup
    {qStarMinus qStarPlus h₀ τ t : ℝ} {η : ℝ → ℝ}
    (hq : qStarMinus < qStarPlus) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    relayHysteresis qStarMinus qStarPlus η h₀ t =
      relayHysteresis qStarMinus qStarPlus (fun r ↦ η (r + τ))
        (relayHysteresis qStarMinus qStarPlus η h₀ τ) (t - τ) := by
  simpa only [relayHysteresis_def, lowerHistorySet_def, upperHistorySet_def] using
    relayFormula_semigroup (h₀ := h₀) hq hτ0 hτt
      (PMinus := fun x ↦ x < qStarMinus) (PPlus := fun x ↦ qStarPlus < x)
      (fun _ hx ↦ le_of_lt hx) (fun _ hx ↦ le_of_lt hx) hleft

/-- Evolutionary semigroup property of `relayHysteresis` specialized to the upstream demand history
`s ↦ demandFlow a (uL0 s)`. -/
theorem relayHysteresis_demandFlow_semigroup
    {a qStarMinus qStarPlus h₀ τ t : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (hq : qStarMinus < qStarPlus) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt (fun r ↦ demandFlow a (uL0 r)) (Iic s) s) :
    relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ t =
      relayHysteresis qStarMinus qStarPlus (fun r ↦ demandFlow a (uL0 (r + τ)))
        (relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ τ) (t - τ) :=
  relayHysteresis_semigroup hq hτ0 hτt hleft

/-! ### Coincidence with valve operating regimes -/

private lemma leftCont_of_continuousOn_Ici {η : ℝ → ℝ} (hcont : ContinuousOn η (Ici 0)) {t : ℝ} :
    ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s := fun s hs ↦
  ((continuousWithinAt_iff_continuousAt (Ici_mem_nhds hs.1)).mp
    (hcont s (le_of_lt hs.1))).continuousWithinAt

private lemma exists_Ico_of_continuousOn_Ici {P : ℝ → Prop} {η : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hcont : ContinuousOn η (Ici 0)) (hopen : IsOpen {x | P x}) (hp : P (η t₀)) :
    ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ), P (η t) := by
  have hnhds : {s | P (η s)} ∈ 𝓝[Ici 0] t₀ :=
    (hcont t₀ ht₀).preimage_mem_nhdsWithin (hopen.mem_nhds hp)
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds with ⟨U, hU, hUsub⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun t ht ↦ hUsub ⟨hball ?_, le_trans ht₀ ht.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Pointwise classification of `relayHysteresis` under positive left-continuous inputs on
`[0, t]` (`t ≥ 0`): either the input stays inside `[qStarMinus, qStarPlus]` on `[0, t]` with output
`h₀`, or the upper excursion supremum dominates with `η t ≥ qStarMinus` and output `1`, or the
lower excursion supremum dominates with `η t ∈ (0, qStarPlus]` and output `0`. -/
theorem relayHysteresis_operating_classification
    {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (ht : 0 ≤ t) (hq : qStarMinus < qStarPlus) (hpos : ∀ s ∈ Icc 0 t, 0 < η s)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    (lowerHistorySet qStarMinus η t = ∅ ∧ upperHistorySet qStarPlus η t = ∅ ∧
        (∀ s ∈ Icc 0 t, η s ∈ Icc qStarMinus qStarPlus) ∧
        relayHysteresis qStarMinus qStarPlus η h₀ t = h₀) ∨
      (historySup (lowerHistorySet qStarMinus η t) <
          historySup (upperHistorySet qStarPlus η t) ∧
        qStarMinus ≤ η t ∧ relayHysteresis qStarMinus qStarPlus η h₀ t = 1) ∨
      (historySup (upperHistorySet qStarPlus η t) <
          historySup (lowerHistorySet qStarMinus η t) ∧
        η t ∈ Ioc 0 qStarPlus ∧ relayHysteresis qStarMinus qStarPlus η h₀ t = 0) := by
  rcases relayHysteresis_sup_trichotomy hq hleft with ⟨hm, hp⟩ | hlt | hgt
  · refine Or.inl ⟨hm, hp, fun s hs ↦ ⟨?_, ?_⟩, relayHysteresis_eq_init_of_empty hm hp⟩
    · by_contra! h; exact (hm ▸ (mem_lowerHistorySet_iff _ _ _ _).mpr ⟨hs, h⟩ : s ∈ (∅ : Set ℝ))
    · by_contra! h; exact (hp ▸ (mem_upperHistorySet_iff _ _ _ _).mpr ⟨hs, h⟩ : s ∈ (∅ : Set ℝ))
  · refine Or.inr (Or.inl ⟨hlt, ?_, relayHysteresis_eq_one_of_lt hlt⟩)
    by_contra! h
    exact not_lt_of_ge (historySup_le_of_mem
      (fun _ hs ↦ ((mem_upperHistorySet_iff _ _ _ _).mp hs).1.2)
      ((mem_lowerHistorySet_iff _ _ _ _).mpr ⟨⟨ht, le_rfl⟩, h⟩)) hlt
  · refine Or.inr (Or.inr ⟨hgt, ⟨hpos t ⟨ht, le_rfl⟩, ?_⟩, relayHysteresis_eq_zero_of_gt hgt⟩)
    by_contra! h
    exact not_lt_of_ge (historySup_le_of_mem
      (fun _ hs ↦ ((mem_lowerHistorySet_iff _ _ _ _).mp hs).1.2)
      ((mem_upperHistorySet_iff _ _ _ _).mpr ⟨⟨ht, le_rfl⟩, h⟩)) hgt

/-- Operating regime (a): when `demandFlow a (uL0 t₀) < qStarMinus` and demand is continuous on
`[0, +∞)`, the valve remains closed with zero flow on a right-neighborhood `[t₀, t₀ + δ)`. -/
theorem valveFlowLaw_operating_a
    {a qStarMinus qStar qStarPlus h₀ t₀ : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (hq : qStarMinus < qStarPlus) (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousOn (fun s ↦ demandFlow a (uL0 s)) (Ici 0))
    (ha_low : demandFlow a (uL0 t₀) < qStarMinus) :
    ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ),
      relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ t = 0 ∧
        valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = 0 := by
  set η := fun s ↦ demandFlow a (uL0 s)
  rcases exists_Ico_of_continuousOn_Ici ht₀ hcont isOpen_Iio ha_low with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ lowerHistorySet qStarMinus η t :=
    (mem_lowerHistorySet_iff _ _ _ _).mpr ⟨⟨le_trans ht₀ ht.1, le_rfl⟩, hsub t ht⟩
  have hgt : historySup (upperHistorySet qStarPlus η t) <
      historySup (lowerHistorySet qStarMinus η t) :=
    lt_of_le_of_ne (historySup_le_of_mem
      (fun _ hs ↦ ((mem_upperHistorySet_iff _ _ _ _).mp hs).1.2) ht_mem)
      (historySup_lowerHistorySet_ne_upperHistorySet hq
        (leftCont_of_continuousOn_Ici hcont) (Or.inl ⟨t, ht_mem⟩)).symm
  have hh0 := relayHysteresis_eq_zero_of_gt (h₀ := h₀) hgt
  exact ⟨hh0, by rw [valveFlowLaw_def, hh0, zero_mul]⟩

/-- Operating regime (b): when `qStarPlus < demandFlow a (uL0 t₀)` with `qStar < qStarPlus` and
continuous demand on `[0, +∞)`, the valve remains open with saturated flow `qStar` on
`[t₀, t₀ + δ)`. -/
theorem valveFlowLaw_operating_b
    {a qStarMinus qStar qStarPlus h₀ t₀ : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (hq1 : qStarMinus < qStar) (hq2 : qStar < qStarPlus) (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousOn (fun s ↦ demandFlow a (uL0 s)) (Ici 0))
    (hb_high : qStarPlus < demandFlow a (uL0 t₀)) :
    ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ),
      relayHysteresis qStarMinus qStarPlus (fun s ↦ demandFlow a (uL0 s)) h₀ t = 1 ∧
        valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = qStar := by
  set η := fun s ↦ demandFlow a (uL0 s)
  rcases exists_Ico_of_continuousOn_Ici ht₀ hcont isOpen_Ioi hb_high with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht_gt : qStarPlus < η t := hsub t ht
  have ht_mem : t ∈ upperHistorySet qStarPlus η t :=
    (mem_upperHistorySet_iff _ _ _ _).mpr ⟨⟨le_trans ht₀ ht.1, le_rfl⟩, ht_gt⟩
  have hlt : historySup (lowerHistorySet qStarMinus η t) <
      historySup (upperHistorySet qStarPlus η t) :=
    lt_of_le_of_ne (historySup_le_of_mem
      (fun _ hs ↦ ((mem_lowerHistorySet_iff _ _ _ _).mp hs).1.2) ht_mem)
      (historySup_lowerHistorySet_ne_upperHistorySet (lt_trans hq1 hq2)
        (leftCont_of_continuousOn_Ici hcont) (Or.inr ⟨t, ht_mem⟩))
  have hh1 := relayHysteresis_eq_one_of_lt (h₀ := h₀) hlt
  exact ⟨hh1, by rw [valveFlowLaw_def, hh1, one_mul, min_eq_left (le_of_lt (lt_trans hq2 ht_gt))]⟩

/-- Operating regime (c): when the upper excursion supremum `τPlus` at `t₀ ≥ 0` dominates the
lower one, the valve stays open on `(τPlus, t₀]` with `demandFlow a (uL0 t) ∈ [qStarMinus,
qStarPlus]` and flow `min qStar (demandFlow a (uL0 t))`, and persists open on `[t₀, t₀ + δ)` as
long as demand does not bypass `qStarMinus` downward (in particular on some `[t₀, t₀ + δ)` when
`qStarMinus < demandFlow a (uL0 t₀)`). -/
theorem valveFlowLaw_operating_c
    {a qStarMinus qStar qStarPlus h₀ t₀ : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousOn (fun s ↦ demandFlow a (uL0 s)) (Ici 0))
    (hc_sup : historySup (lowerHistorySet qStarMinus (fun s ↦ demandFlow a (uL0 s)) t₀) <
      historySup (upperHistorySet qStarPlus (fun s ↦ demandFlow a (uL0 s)) t₀)) :
    let η := fun s ↦ demandFlow a (uL0 s)
    (relayHysteresis qStarMinus qStarPlus η h₀ t₀ = 1 ∧
      valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t₀ = min qStar (η t₀)) ∧
    (∃ τPlus ∈ Icc 0 t₀,
      historySup (upperHistorySet qStarPlus η t₀) = (τPlus : EReal) ∧
        ∀ t ∈ Ioc τPlus t₀,
          η t ∈ Icc qStarMinus qStarPlus ∧
            relayHysteresis qStarMinus qStarPlus η h₀ t = 1 ∧
            valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = min qStar (η t)) ∧
    (∀ δ > 0, (∀ t ∈ Ico t₀ (t₀ + δ), qStarMinus ≤ η t) →
      ∀ t ∈ Ico t₀ (t₀ + δ),
        relayHysteresis qStarMinus qStarPlus η h₀ t = 1 ∧
          valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = min qStar (η t)) ∧
    (qStarMinus < η t₀ → ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ),
      relayHysteresis qStarMinus qStarPlus η h₀ t = 1 ∧
        valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = min qStar (η t)) := by
  intro η
  have hht₀ := relayHysteresis_eq_one_of_lt (h₀ := h₀) hc_sup
  have hneP : (upperHistorySet qStarPlus η t₀).Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
    rw [he, historySup_empty] at hc_sup; exact not_lt_bot hc_sup
  have hsubP : upperHistorySet qStarPlus η t₀ ⊆ Icc 0 t₀ :=
    fun _ hs ↦ ((mem_upperHistorySet_iff _ _ _ _).mp hs).1
  set τPlus := sSup (upperHistorySet qStarPlus η t₀)
  have hτ_mem : τPlus ∈ Icc 0 t₀ := by
    rcases hneP with ⟨x, hx⟩
    exact ⟨le_trans (hsubP hx).1 (le_csSup (bddAbove_Icc.mono hsubP) hx),
      csSup_le ⟨x, hx⟩ fun _ hs ↦ (hsubP hs).2⟩
  have hsup_eq : historySup (upperHistorySet qStarPlus η t₀) = (τPlus : EReal) :=
    historySup_eq_coe_sSup hneP (bddAbove_Icc.mono hsubP)
  have hpersist : ∀ δ > 0, (∀ t ∈ Ico t₀ (t₀ + δ), qStarMinus ≤ η t) →
      ∀ t ∈ Ico t₀ (t₀ + δ),
        relayHysteresis qStarMinus qStarPlus η h₀ t = 1 ∧
          valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = min qStar (η t) := by
    intro δ _ hge t ht
    have hM_eq : lowerHistorySet qStarMinus η t = lowerHistorySet qStarMinus η t₀ := by
      ext s; simp only [mem_lowerHistorySet_iff, mem_Icc]
      refine ⟨fun ⟨⟨hs0, hst⟩, hslt⟩ ↦ ⟨⟨hs0, ?_⟩, hslt⟩,
        fun ⟨⟨hs0, hst₀⟩, hslt⟩ ↦ ⟨⟨hs0, le_trans hst₀ ht.1⟩, hslt⟩⟩
      by_contra! hgt_s
      exact not_lt_of_ge (hge s ⟨le_of_lt hgt_s, lt_of_le_of_lt hst ht.2⟩) hslt
    have hP_mono : historySup (upperHistorySet qStarPlus η t₀) ≤
        historySup (upperHistorySet qStarPlus η t) :=
      historySup_mono fun s hs ↦ by
        rcases (mem_upperHistorySet_iff _ _ _ _).mp hs with ⟨⟨hs0, hst₀⟩, hsgt⟩
        exact (mem_upperHistorySet_iff _ _ _ _).mpr ⟨⟨hs0, le_trans hst₀ ht.1⟩, hsgt⟩
    have hh1 := relayHysteresis_eq_one_of_lt (h₀ := h₀)
      (hM_eq ▸ lt_of_lt_of_le hc_sup hP_mono)
    exact ⟨hh1, by rw [valveFlowLaw_def, hh1, one_mul]⟩
  refine ⟨⟨hht₀, by rw [valveFlowLaw_def, hht₀, one_mul]⟩,
    ⟨τPlus, hτ_mem, hsup_eq, fun t ht ↦ ?_⟩, hpersist, fun hstrict ↦ ?_⟩
  · have ht_Icc : t ∈ Icc 0 t₀ := ⟨le_trans hτ_mem.1 (le_of_lt ht.1), ht.2⟩
    have hge : qStarMinus ≤ η t := by
      by_contra! hlt_t
      have h1 : (t : EReal) ≤ historySup (lowerHistorySet qStarMinus η t₀) := by
        rw [historySup_def]
        exact le_sSup ⟨t, (mem_lowerHistorySet_iff _ _ _ _).mpr ⟨ht_Icc, hlt_t⟩, rfl⟩
      exact not_lt_of_ge (le_of_lt ht.1)
        (EReal.coe_lt_coe_iff.mp (hsup_eq ▸ lt_of_le_of_lt h1 hc_sup))
    have hle : η t ≤ qStarPlus := by
      by_contra! hgt_t
      exact not_lt_of_ge (le_csSup (bddAbove_Icc.mono hsubP)
        ((mem_upperHistorySet_iff _ _ _ _).mpr ⟨ht_Icc, hgt_t⟩)) ht.1
    have hP_eq : upperHistorySet qStarPlus η t = upperHistorySet qStarPlus η t₀ := by
      ext s; simp only [mem_upperHistorySet_iff, mem_Icc]
      refine ⟨fun ⟨⟨hs0, hst⟩, hsgt⟩ ↦ ⟨⟨hs0, le_trans hst ht.2⟩, hsgt⟩, fun hs ↦ ?_⟩
      have hs_le := le_csSup (bddAbove_Icc.mono hsubP) ((mem_upperHistorySet_iff _ _ _ _).mpr hs)
      exact ⟨⟨hs.1.1, le_of_lt (lt_of_le_of_lt hs_le ht.1)⟩, hs.2⟩
    have hM_sub : historySup (lowerHistorySet qStarMinus η t) ≤
        historySup (lowerHistorySet qStarMinus η t₀) :=
      historySup_mono fun s hs ↦ by
        rcases (mem_lowerHistorySet_iff _ _ _ _).mp hs with ⟨⟨hs0, hst⟩, hslt⟩
        exact (mem_lowerHistorySet_iff _ _ _ _).mpr ⟨⟨hs0, le_trans hst ht.2⟩, hslt⟩
    have hh1 := relayHysteresis_eq_one_of_lt (h₀ := h₀) (hP_eq ▸ lt_of_le_of_lt hM_sub hc_sup)
    exact ⟨⟨hge, hle⟩, hh1, by rw [valveFlowLaw_def, hh1, one_mul]⟩
  · rcases exists_Ico_of_continuousOn_Ici ht₀ hcont isOpen_Ioi hstrict with ⟨δ, hδ, hsub⟩
    exact ⟨δ, hδ, hpersist δ hδ fun t ht ↦ le_of_lt (hsub t ht)⟩

/-- Operating regime (d): when the lower excursion supremum at `t₀ ≥ 0` dominates the upper one,
the valve stays closed with zero flow as long as demand does not bypass `qStarPlus` upward (in
particular on some `[t₀, t₀ + δ)` when `demandFlow a (uL0 t₀) < qStarPlus`). -/
theorem valveFlowLaw_operating_d
    {a qStarMinus qStar qStarPlus h₀ t₀ : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousOn (fun s ↦ demandFlow a (uL0 s)) (Ici 0))
    (hd_sup : historySup (upperHistorySet qStarPlus (fun s ↦ demandFlow a (uL0 s)) t₀) <
      historySup (lowerHistorySet qStarMinus (fun s ↦ demandFlow a (uL0 s)) t₀)) :
    let η := fun s ↦ demandFlow a (uL0 s)
    (relayHysteresis qStarMinus qStarPlus η h₀ t₀ = 0 ∧
      valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t₀ = 0) ∧
    (∀ δ > 0, (∀ t ∈ Ico t₀ (t₀ + δ), η t ≤ qStarPlus) →
      ∀ t ∈ Ico t₀ (t₀ + δ),
        relayHysteresis qStarMinus qStarPlus η h₀ t = 0 ∧
          valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = 0) ∧
    (η t₀ < qStarPlus → ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ),
      relayHysteresis qStarMinus qStarPlus η h₀ t = 0 ∧
        valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = 0) := by
  intro η
  have hht₀ := relayHysteresis_eq_zero_of_gt (h₀ := h₀) hd_sup
  have hpersist : ∀ δ > 0, (∀ t ∈ Ico t₀ (t₀ + δ), η t ≤ qStarPlus) →
      ∀ t ∈ Ico t₀ (t₀ + δ),
        relayHysteresis qStarMinus qStarPlus η h₀ t = 0 ∧
          valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = 0 := by
    intro δ _ hle t ht
    have hP_eq : upperHistorySet qStarPlus η t = upperHistorySet qStarPlus η t₀ := by
      ext s; simp only [mem_upperHistorySet_iff, mem_Icc]
      refine ⟨fun ⟨⟨hs0, hst⟩, hsgt⟩ ↦ ⟨⟨hs0, ?_⟩, hsgt⟩,
        fun ⟨⟨hs0, hst₀⟩, hsgt⟩ ↦ ⟨⟨hs0, le_trans hst₀ ht.1⟩, hsgt⟩⟩
      by_contra! hgt_s
      exact not_lt_of_ge (hle s ⟨le_of_lt hgt_s, lt_of_le_of_lt hst ht.2⟩) hsgt
    have hM_mono : historySup (lowerHistorySet qStarMinus η t₀) ≤
        historySup (lowerHistorySet qStarMinus η t) :=
      historySup_mono fun s hs ↦ by
        rcases (mem_lowerHistorySet_iff _ _ _ _).mp hs with ⟨⟨hs0, hst₀⟩, hslt⟩
        exact (mem_lowerHistorySet_iff _ _ _ _).mpr ⟨⟨hs0, le_trans hst₀ ht.1⟩, hslt⟩
    have hh0 := relayHysteresis_eq_zero_of_gt (h₀ := h₀) (hP_eq ▸ lt_of_lt_of_le hd_sup hM_mono)
    exact ⟨hh0, by rw [valveFlowLaw_def, hh0, zero_mul]⟩
  refine ⟨⟨hht₀, by rw [valveFlowLaw_def, hht₀, zero_mul]⟩, hpersist, fun hstrict ↦ ?_⟩
  rcases exists_Ico_of_continuousOn_Ici ht₀ hcont isOpen_Iio hstrict with ⟨δ, hδ, hsub⟩
  exact ⟨δ, hδ, hpersist δ hδ fun t ht ↦ le_of_lt (hsub t ht)⟩

/-- Operating regime (e): when both excursion sets at `t₀` are empty, the valve preserves its
initial mode `h₀` at `t₀` and on any `[t₀, t₀ + δ)` where demand remains in
`[qStarMinus, qStarPlus]` (in particular on some `[t₀, t₀ + δ)` when
`demandFlow a (uL0 t₀) ∈ (qStarMinus, qStarPlus)`). -/
theorem valveFlowLaw_operating_e
    {a qStarMinus qStar qStarPlus h₀ t₀ : ℝ} {uL0 : ℝ → ℝ × ℝ}
    (ht₀ : 0 ≤ t₀)
    (hcont : ContinuousOn (fun s ↦ demandFlow a (uL0 s)) (Ici 0))
    (he_low : lowerHistorySet qStarMinus (fun s ↦ demandFlow a (uL0 s)) t₀ = ∅)
    (he_upp : upperHistorySet qStarPlus (fun s ↦ demandFlow a (uL0 s)) t₀ = ∅) :
    let η := fun s ↦ demandFlow a (uL0 s)
    (relayHysteresis qStarMinus qStarPlus η h₀ t₀ = h₀ ∧
      valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t₀ = h₀ * min qStar (η t₀)) ∧
    (∀ δ > 0, (∀ t ∈ Ico t₀ (t₀ + δ), η t ∈ Icc qStarMinus qStarPlus) →
      ∀ t ∈ Ico t₀ (t₀ + δ),
        relayHysteresis qStarMinus qStarPlus η h₀ t = h₀ ∧
          valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = h₀ * min qStar (η t)) ∧
    (η t₀ ∈ Ioo qStarMinus qStarPlus → ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ),
      relayHysteresis qStarMinus qStarPlus η h₀ t = h₀ ∧
        valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = h₀ * min qStar (η t)) := by
  intro η
  have hht₀ := relayHysteresis_eq_init_of_empty (h₀ := h₀) he_low he_upp
  have hpersist : ∀ δ > 0, (∀ t ∈ Ico t₀ (t₀ + δ), η t ∈ Icc qStarMinus qStarPlus) →
      ∀ t ∈ Ico t₀ (t₀ + δ),
        relayHysteresis qStarMinus qStarPlus η h₀ t = h₀ ∧
          valveFlowLaw a qStarMinus qStar qStarPlus uL0 h₀ t = h₀ * min qStar (η t) := by
    intro δ _ hmid t ht
    have hM_emp : lowerHistorySet qStarMinus η t = ∅ := by
      ext s; simp only [mem_lowerHistorySet_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hs0, hst⟩, hslt⟩
      rcases le_or_gt s t₀ with hst₀ | hgt_s
      · exact (he_low ▸ (mem_lowerHistorySet_iff _ _ _ _).mpr ⟨⟨hs0, hst₀⟩, hslt⟩ :
          s ∈ (∅ : Set ℝ))
      · exact not_lt_of_ge (hmid s ⟨le_of_lt hgt_s, lt_of_le_of_lt hst ht.2⟩).1 hslt
    have hP_emp : upperHistorySet qStarPlus η t = ∅ := by
      ext s; simp only [mem_upperHistorySet_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hs0, hst⟩, hsgt⟩
      rcases le_or_gt s t₀ with hst₀ | hgt_s
      · exact (he_upp ▸ (mem_upperHistorySet_iff _ _ _ _).mpr ⟨⟨hs0, hst₀⟩, hsgt⟩ :
          s ∈ (∅ : Set ℝ))
      · exact not_lt_of_ge (hmid s ⟨le_of_lt hgt_s, lt_of_le_of_lt hst ht.2⟩).2 hsgt
    have hh := relayHysteresis_eq_init_of_empty (h₀ := h₀) hM_emp hP_emp
    exact ⟨hh, by rw [valveFlowLaw_def, hh]⟩
  refine ⟨⟨hht₀, by rw [valveFlowLaw_def, hht₀]⟩, hpersist, fun hstrict ↦ ?_⟩
  rcases exists_Ico_of_continuousOn_Ici ht₀ hcont isOpen_Ioo hstrict with ⟨δ, hδ, hsub⟩
  exact ⟨δ, hδ, hpersist δ hδ fun t ht ↦ ⟨le_of_lt (hsub t ht).1, le_of_lt (hsub t ht).2⟩⟩

/-! ### Open delayed-relay hysteresis operator -/

/-- Membership characterization for the open delayed-relay graph `openRelayGraphSet`. -/
@[simp]
theorem mem_openRelayGraphSet_iff (qStarMinus qStarPlus : ℝ) (p : ℝ × ℝ) :
    p ∈ openRelayGraphSet qStarMinus qStarPlus ↔
      (p.1 ∈ Ico 0 qStarPlus ∧ p.2 = 0) ∨ (qStarMinus < p.1 ∧ p.2 = 1) := by
  simp [openRelayGraphSet_def]

/-- Membership characterization for the open lower threshold set `openLowerHistorySet`. -/
@[simp]
theorem mem_openLowerHistorySet_iff (qStarMinus : ℝ) (η : ℝ → ℝ) (t τ : ℝ) :
    τ ∈ openLowerHistorySet qStarMinus η t ↔ τ ∈ Icc 0 t ∧ η τ ≤ qStarMinus := by
  simp [openLowerHistorySet_def]

/-- Membership characterization for the open upper threshold set `openUpperHistorySet`. -/
@[simp]
theorem mem_openUpperHistorySet_iff (qStarPlus : ℝ) (η : ℝ → ℝ) (t τ : ℝ) :
    τ ∈ openUpperHistorySet qStarPlus η t ↔ τ ∈ Icc 0 t ∧ qStarPlus ≤ η τ := by
  simp [openUpperHistorySet_def]

/-- Open delayed-relay hysteresis operator $H^\circ[\eta, h_o](t)$ associated to
$(\mathcal{T}_t^\pm)^\circ$, switching immediately upon reaching thresholds $q_*^\pm$. -/
def openRelayHysteresis (qStarMinus qStarPlus : ℝ) (η : ℝ → ℝ) (h₀ t : ℝ) : ℝ :=
  let tMinus := openLowerHistorySet qStarMinus η t
  let tPlus := openUpperHistorySet qStarPlus η t
  if tMinus = ∅ ∧ tPlus = ∅ then h₀
  else if historySup tMinus < historySup tPlus then 1
  else 0

/-- Unfolding formula for `openRelayHysteresis`. -/
theorem openRelayHysteresis_def (qStarMinus qStarPlus : ℝ) (η : ℝ → ℝ) (h₀ t : ℝ) :
    openRelayHysteresis qStarMinus qStarPlus η h₀ t =
      let tMinus := openLowerHistorySet qStarMinus η t
      let tPlus := openUpperHistorySet qStarPlus η t
      if tMinus = ∅ ∧ tPlus = ∅ then h₀
      else if historySup tMinus < historySup tPlus then 1
      else 0 := by rfl

/-- Left-continuous inputs on `(0, t]` cannot attain equal suprema on `openLowerHistorySet` and
`openUpperHistorySet` unless both sets are empty. -/
theorem historySup_openLowerHistorySet_ne_openUpperHistorySet
    {qStarMinus qStarPlus t : ℝ} {η : ℝ → ℝ}
    (hq : qStarMinus < qStarPlus)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s)
    (hne : (openLowerHistorySet qStarMinus η t).Nonempty ∨
      (openUpperHistorySet qStarPlus η t).Nonempty) :
    historySup (openLowerHistorySet qStarMinus η t) ≠
      historySup (openUpperHistorySet qStarPlus η t) :=
  historySup_ne_of_subset_le_ge hq
    (fun _ hs ↦ (mem_openLowerHistorySet_iff _ _ _ _).mp hs)
    (fun _ hs ↦ (mem_openUpperHistorySet_iff _ _ _ _).mp hs)
    hleft hne

/-- Supremum trichotomy for `openLowerHistorySet` and `openUpperHistorySet` under left-continuous
inputs on `(0, t]`. -/
theorem openRelayHysteresis_sup_trichotomy
    {qStarMinus qStarPlus t : ℝ} {η : ℝ → ℝ}
    (hq : qStarMinus < qStarPlus)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    (openLowerHistorySet qStarMinus η t = ∅ ∧ openUpperHistorySet qStarPlus η t = ∅) ∨
      historySup (openLowerHistorySet qStarMinus η t) <
        historySup (openUpperHistorySet qStarPlus η t) ∨
      historySup (openUpperHistorySet qStarPlus η t) <
        historySup (openLowerHistorySet qStarMinus η t) := by
  by_cases hempty : openLowerHistorySet qStarMinus η t = ∅ ∧ openUpperHistorySet qStarPlus η t = ∅
  · exact Or.inl hempty
  · right
    have hne : (openLowerHistorySet qStarMinus η t).Nonempty ∨
        (openUpperHistorySet qStarPlus η t).Nonempty := by
      rcases (openLowerHistorySet qStarMinus η t).eq_empty_or_nonempty with h₁ | h₁
      · exact Or.inr ((openUpperHistorySet qStarPlus η t).eq_empty_or_nonempty.resolve_left
          fun h₂ ↦ hempty ⟨h₁, h₂⟩)
      · exact Or.inl h₁
    exact lt_or_gt_of_ne (historySup_openLowerHistorySet_ne_openUpperHistorySet hq hleft hne)

/-- Exact lower-threshold switching for `openRelayHysteresis`: when `η t ≤ qStarMinus`, the output
at time `t ≥ 0` is `0`. -/
theorem openRelayHysteresis_eq_zero_of_le
    {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (ht : 0 ≤ t) (hle : η t ≤ qStarMinus) :
    openRelayHysteresis qStarMinus qStarPlus η h₀ t = 0 := by
  have ht_mem : t ∈ openLowerHistorySet qStarMinus η t :=
    (mem_openLowerHistorySet_iff _ _ _ _).mpr ⟨⟨ht, le_rfl⟩, hle⟩
  have hnot_lt : ¬ (historySup (openLowerHistorySet qStarMinus η t) <
      historySup (openUpperHistorySet qStarPlus η t)) :=
    not_lt_of_ge (historySup_le_of_mem
      (fun _ hs ↦ ((mem_openUpperHistorySet_iff _ _ _ _).mp hs).1.2) ht_mem)
  have hnot_emp : ¬ (openLowerHistorySet qStarMinus η t = ∅ ∧
      openUpperHistorySet qStarPlus η t = ∅) := fun ⟨h, _⟩ ↦ by rw [h] at ht_mem; exact ht_mem
  rw [openRelayHysteresis_def]; simp [hnot_emp, hnot_lt]

/-- Exact upper-threshold switching for `openRelayHysteresis`: when `qStarPlus ≤ η t`, the output
at time `t ≥ 0` is `1`. -/
theorem openRelayHysteresis_eq_one_of_ge
    {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (ht : 0 ≤ t) (hq : qStarMinus < qStarPlus)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s)
    (hge : qStarPlus ≤ η t) :
    openRelayHysteresis qStarMinus qStarPlus η h₀ t = 1 := by
  have ht_mem : t ∈ openUpperHistorySet qStarPlus η t :=
    (mem_openUpperHistorySet_iff _ _ _ _).mpr ⟨⟨ht, le_rfl⟩, hge⟩
  have hlt : historySup (openLowerHistorySet qStarMinus η t) <
      historySup (openUpperHistorySet qStarPlus η t) :=
    lt_of_le_of_ne (historySup_le_of_mem
      (fun _ hs ↦ ((mem_openLowerHistorySet_iff _ _ _ _).mp hs).1.2) ht_mem)
      (historySup_openLowerHistorySet_ne_openUpperHistorySet hq hleft (Or.inr ⟨t, ht_mem⟩))
  have hnot_emp : ¬ (openLowerHistorySet qStarMinus η t = ∅ ∧
      openUpperHistorySet qStarPlus η t = ∅) := fun ⟨_, h⟩ ↦ by rw [h] at ht_mem; exact ht_mem
  rw [openRelayHysteresis_def]; simp [hnot_emp, hlt]

/-- Admissibility `(η t, H°[η, h₀](t)) ∈ openRelayGraphSet` for nonnegative left-continuous inputs
on `[0, t]` starting in `openRelayGraphSet`. -/
theorem mem_openRelayGraphSet_openRelayHysteresis
    {qStarMinus qStarPlus h₀ t : ℝ} {η : ℝ → ℝ}
    (ht : 0 ≤ t) (hq : qStarMinus < qStarPlus)
    (hinit : (η 0, h₀) ∈ openRelayGraphSet qStarMinus qStarPlus)
    (hnonneg : ∀ s ∈ Icc 0 t, 0 ≤ η s)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    (η t, openRelayHysteresis qStarMinus qStarPlus η h₀ t) ∈
      openRelayGraphSet qStarMinus qStarPlus := by
  have h0 : 0 ≤ η t := hnonneg t ⟨ht, le_rfl⟩
  by_cases hle : η t ≤ qStarMinus
  · rw [openRelayHysteresis_eq_zero_of_le ht hle]
    exact (mem_openRelayGraphSet_iff _ _ _).mpr (Or.inl ⟨⟨h0, lt_of_le_of_lt hle hq⟩, rfl⟩)
  · by_cases hge : qStarPlus ≤ η t
    · rw [openRelayHysteresis_eq_one_of_ge ht hq hleft hge]
      exact (mem_openRelayGraphSet_iff _ _ _).mpr (Or.inr ⟨lt_of_lt_of_le hq hge, rfl⟩)
    · push Not at hle hge
      rw [openRelayHysteresis_def]; dsimp only
      split_ifs with hemp hlt
      · rcases (mem_openRelayGraphSet_iff _ _ _).mp hinit with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact (mem_openRelayGraphSet_iff _ _ _).mpr (Or.inl ⟨⟨h0, hge⟩, rfl⟩)
        · exact (mem_openRelayGraphSet_iff _ _ _).mpr (Or.inr ⟨hle, rfl⟩)
      · exact (mem_openRelayGraphSet_iff _ _ _).mpr (Or.inr ⟨hle, rfl⟩)
      · exact (mem_openRelayGraphSet_iff _ _ _).mpr (Or.inl ⟨⟨h0, hge⟩, rfl⟩)

/-- Rate-independence of `openRelayHysteresis` under any strictly increasing bijection `φ` of
`[0, +∞)`. -/
theorem openRelayHysteresis_comp_timeRescaling
    {qStarMinus qStarPlus h₀ t : ℝ} {η φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0)) (ht : 0 ≤ t) :
    openRelayHysteresis qStarMinus qStarPlus (η ∘ φ) h₀ t =
      openRelayHysteresis qStarMinus qStarPlus η h₀ (φ t) := by
  have him := (strictMonoOn_bijOn_Ici_zero_and_image_Icc hbij hmono ht).2
  have himM : φ '' openLowerHistorySet qStarMinus (η ∘ φ) t =
      openLowerHistorySet qStarMinus η (φ t) := by
    ext u; simp only [mem_image, mem_openLowerHistorySet_iff, Function.comp_apply]
    constructor
    · rintro ⟨s, ⟨hs, h⟩, rfl⟩; exact ⟨him ▸ ⟨s, hs, rfl⟩, h⟩
    · rintro ⟨hu, h⟩; rw [← him] at hu; rcases hu with ⟨s, hs, rfl⟩; exact ⟨s, ⟨hs, h⟩, rfl⟩
  have himP : φ '' openUpperHistorySet qStarPlus (η ∘ φ) t =
      openUpperHistorySet qStarPlus η (φ t) := by
    ext u; simp only [mem_image, mem_openUpperHistorySet_iff, Function.comp_apply]
    constructor
    · rintro ⟨s, ⟨hs, h⟩, rfl⟩; exact ⟨him ▸ ⟨s, hs, rfl⟩, h⟩
    · rintro ⟨hu, h⟩; rw [← him] at hu; rcases hu with ⟨s, hs, rfl⟩; exact ⟨s, ⟨hs, h⟩, rfl⟩
  rw [openRelayHysteresis_def, openRelayHysteresis_def, ← himM, ← himP]
  simp only [image_eq_empty, historySup_image_lt_iff (hmono.mono Icc_subset_Ici_self) him
    (fun _ hs ↦ ((mem_openLowerHistorySet_iff _ _ _ _).mp hs).1)
    (fun _ hs ↦ ((mem_openUpperHistorySet_iff _ _ _ _).mp hs).1)]

/-- Evolutionary semigroup property of `openRelayHysteresis` on `[0, t]` for left-continuous inputs
on `(0, t]`. -/
theorem openRelayHysteresis_semigroup
    {qStarMinus qStarPlus h₀ τ t : ℝ} {η : ℝ → ℝ}
    (hq : qStarMinus < qStarPlus) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hleft : ∀ s ∈ Ioc 0 t, ContinuousWithinAt η (Iic s) s) :
    openRelayHysteresis qStarMinus qStarPlus η h₀ t =
      openRelayHysteresis qStarMinus qStarPlus (fun r ↦ η (r + τ))
        (openRelayHysteresis qStarMinus qStarPlus η h₀ τ) (t - τ) := by
  simpa only [openRelayHysteresis_def, openLowerHistorySet_def, openUpperHistorySet_def] using
    relayFormula_semigroup (h₀ := h₀) hq hτ0 hτt
      (PMinus := fun x ↦ x ≤ qStarMinus) (PPlus := fun x ↦ qStarPlus ≤ x)
      (fun _ hx ↦ hx) (fun _ hx ↦ hx) hleft

end Papers.arxiv_2610_18242

end
