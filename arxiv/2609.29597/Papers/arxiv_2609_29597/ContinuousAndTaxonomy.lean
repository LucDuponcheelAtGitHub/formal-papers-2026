module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, Christine Solnon, "KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle
   Routing Problem with Time Windows - Extended Version", arXiv:2609.29597,
   https://arxiv.org/abs/2609.29597. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29597.CompositionClosure
public import Papers.arxiv_2609_29597.DurationMin
public import Papers.arxiv_2609_29597.EventMergeCorrectness

/-!
# Continuous Literature Recovery, Taxonomy Properties, and Toy Route Witness

Formalization under standard Lean axioms of the continuous literature recovery proposition
(`prop:continuous`), the full travel-time function taxonomy properties and breakpoint bounds
(`subsec:taxonomy`, `app:taxonomy`), and the concrete two-customer toy-route and stepwise/non-metric
witnesses (`fig:toy-route`) for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine
Solnon, *KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing Problem with
Time Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- **Recovery of the continuous literature**: `continuous_recovery_event_merge`,
  `continuous_recovery_canonicalChain`, `IsVisserSpliet`, `meetsDomainHyp_iff_of_isVisserSpliet`,
  `meetsDomainHyp_of_isVisserSpliet_nonneg`, `isVisserSpliet_comp_of_meetsDomainHyp`,
  `IsBlauthATF`, `restrictBlauthATF`, `extendToBlauthATF`, `restrictBlauthATF_mem_anchored_ndcpwlf`,
  `isBlauthATF_extendToBlauthATF`, `extendToBlauthATF_restrictBlauthATF`,
  `restrictBlauthATF_extendToBlauthATF`, `restrictBlauthATF_comp`,
  `comp_eq_extendToBlauthATF_and_isBlauthATF`, `extendToBlauthATF_comp`.
- **Taxonomy properties and breakpoint bounds**: `neg_one_le_slope_of_fifo_on_Ioo`,
  `RoutingInstance.neg_one_le_slope_ttf`, `RoutingInstance.vertexRTFChain`,
  `RoutingInstance.representsChain_and_hasNoVerticalRun_vertexRTFChain`,
  `RoutingInstance.length_vertexRTFChain_cust_eq`,
  `RoutingInstance.length_vertexRTFChain_cust_bounds`,
  `RoutingInstance.length_vertexRTFChain_dest_le`, `RoutingInstance.length_vertexRTFChain_orig_le`,
  `RoutingInstance.representsChain_composeChain_arcRTF_and_length_le`,
  `RoutingInstance.isLCPWL_and_nonneg_routeRDF`, `RoutingInstance.evalTotal_routeRTF_mem_Icc_dest`,
  `RoutingInstance.routeMinDuration_and_dispatchTime_of_representsChain`.
- **Taxonomy counterexample and toy-route witnesses**:
  `exists_wellPosed_nonTriangle_and_stepwise_arcATF`, `toyRouteInstance`, `toyRouteInstance_spec`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `prop:continuous` (`app:taxonomy-proofs`): Section 1 declarations above.
  - `subsec:taxonomy`, `app:taxonomy`: Section 2 declarations and
    `exists_wellPosed_nonTriangle_and_stepwise_arcATF`.
  - `fig:toy-route` (`subsec:taxonomy`): `toyRouteInstance`, `toyRouteInstance_spec`.

## Formalization Notes

None.
-/

public section

open Filter Set

namespace Papers.arxiv_2609_29597

private lemma dom_res_eq_set (f : ℝ → ℝ) (S : Set ℝ) : (PFun.res f S).Dom = S :=
  PFun.dom_restrict S.subset_univ

private lemma res_eq_res_of_eq {f g : ℝ → ℝ} {S T : Set ℝ} (hS : S = T)
    (hfg : ∀ t ∈ T, f t = g t) : PFun.res f S = PFun.res g T := by
  subst hS
  refine ext_dom_evalTotal.2 ⟨by rw [dom_res_eq_set, dom_res_eq_set], fun t ht ↦ ?_⟩
  have ht' : t ∈ S := by rwa [dom_res_eq_set] at ht
  rw [evalTotal_res ht', evalTotal_res ht', hfg t ht']

/-! ### 1. Recovery of the Continuous Literature -/

/-- Jump-free continuous specialization of partial-function composition and value-axis event merge:
for continuous non-decreasing piecewise-linear functions `f` and `g` satisfying `MeetsDomainHyp f g`
and jump-free chains `βf` and `βg` representing them, `f.comp g` belongs to `IsNDCPWLF`, every
sweep event gathers a single outer ordinate (`e.ys.length = 1`, `e.ys.tail = []`), and
`composeChain βf βg` is a jump-free chain representing `f.comp g` within the linear breakpoint and
event bounds. -/
theorem continuous_recovery_event_merge {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hf : IsNDCPWLF f) (hg : IsNDCPWLF g) (hH : MeetsDomainHyp f g)
    (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g)
    (hnvf : HasNoVerticalRun βf) (hnvg : HasNoVerticalRun βg) :
    IsNDCPWLF (f.comp g) ∧ RepresentsChain (composeChain βf βg) (f.comp g) ∧
      HasNoVerticalRun (composeChain βf βg) ∧
      (∀ e ∈ composeEvents βf βg, e.ys.length = 1 ∧ e.ys.tail = []) ∧
      (composeChain βf βg).length ≤ βf.length + βg.length ∧
      composeEventCount βf βg ≤ βf.length + βg.length := by
  obtain ⟨hrep, hnv, hev⟩ := representsChain_and_hasNoVerticalRun_composeChain hH hβf hβg hnvf hnvg
  exact ⟨isNDCPWLF_comp_of_meetsDomainHyp hf hg hH, hrep, hnv, hev,
    length_composeChain_le βf βg, composeEventCount_le βf βg⟩

/-- Canonical-chain specialization of the continuous event merge: for `IsNDCPWLF f` and
`IsNDCPWLF g` satisfying `MeetsDomainHyp f g`, composing `canonicalChain f` and `canonicalChain g`
produces a jump-free chain representing `f.comp g`. -/
theorem continuous_recovery_canonicalChain {f g : ℝ →. ℝ}
    (hf : IsNDCPWLF f) (hg : IsNDCPWLF g) (hH : MeetsDomainHyp f g) :
    IsNDCPWLF (f.comp g) ∧
      RepresentsChain (composeChain (canonicalChain f) (canonicalChain g)) (f.comp g) ∧
      HasNoVerticalRun (composeChain (canonicalChain f) (canonicalChain g)) ∧
      ∀ e ∈ composeEvents (canonicalChain f) (canonicalChain g),
        e.ys.length = 1 ∧ e.ys.tail = [] := by
  have h := continuous_recovery_event_merge hf hg hH
    (representsChain_canonicalChain hf.isNDLCF) (representsChain_canonicalChain hg.isNDLCF)
    (hasNoVerticalRun_canonicalChain_of_isNDCPWLF hf)
    (hasNoVerticalRun_canonicalChain_of_isNDCPWLF hg)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Class $\mathcal{F}_{\mathrm{ND}}^{\mathrm{c}} \cap \{a_f = 0\}$ of continuous non-decreasing
piecewise-linear partial functions anchored at `0` when non-empty (with `emptyPFun` adjoined). -/
def IsVisserSpliet (f : ℝ →. ℝ) : Prop :=
  IsNDCPWLF f ∧ (f.Dom.Nonempty → domLower f = 0)

theorem isVisserSpliet_def (f : ℝ →. ℝ) :
    IsVisserSpliet f = (IsNDCPWLF f ∧ (f.Dom.Nonempty → domLower f = 0)) := by rfl

@[simp, grind =]
theorem isVisserSpliet_iff {f : ℝ →. ℝ} :
    IsVisserSpliet f ↔ IsNDCPWLF f ∧ (f.Dom.Nonempty → domLower f = 0) := by rfl

@[grind .]
theorem isVisserSpliet_emptyPFun : IsVisserSpliet emptyPFun :=
  ⟨isNDCPWLF_emptyPFun, fun h ↦ False.elim (by simp at h)⟩

/-- On the `0`-anchored continuous class `IsVisserSpliet`, the domain hypothesis
`MeetsDomainHyp f g` is equivalent to `0 ≤ evalTotal g 0` whenever both `f` and `g` are non-empty.
-/
theorem meetsDomainHyp_iff_of_isVisserSpliet {f g : ℝ →. ℝ}
    (hf : IsVisserSpliet f) (hg : IsVisserSpliet g) :
    MeetsDomainHyp f g ↔ (f.Dom.Nonempty → g.Dom.Nonempty → 0 ≤ evalTotal g 0) := by
  rw [meetsDomainHyp_iff]
  refine ⟨fun h hne_f hne_g ↦ ?_, fun h hne_f hne_g ↦ ?_⟩
  · have hle := h hne_f hne_g; rwa [hf.2 hne_f, hg.2 hne_g] at hle
  · rw [hf.2 hne_f, hg.2 hne_g]; exact h hne_f hne_g

/-- Every pair of `IsVisserSpliet` maps whose inner map takes non-negative values automatically
satisfies `MeetsDomainHyp f g`. -/
theorem meetsDomainHyp_of_isVisserSpliet_nonneg {f g : ℝ →. ℝ}
    (hf : IsVisserSpliet f) (hg : IsVisserSpliet g)
    (hnonneg : ∀ t ∈ g.Dom, 0 ≤ evalTotal g t) :
    MeetsDomainHyp f g := by
  rw [meetsDomainHyp_iff_of_isVisserSpliet hf hg]
  intro _ hne_g
  obtain ⟨hg_dom, hg_le⟩ := hg.1.isNDLCF.isLCPWL.dom_eq_Icc_of_nonempty hne_g
  exact hnonneg 0 (by rw [hg_dom, hg.2 hne_g]; exact ⟨le_rfl, hg.2 hne_g ▸ hg_le⟩)

/-- Closure of `IsVisserSpliet` under composition and jump-free event merge whenever
`MeetsDomainHyp f g` holds. -/
theorem isVisserSpliet_comp_of_meetsDomainHyp {f g : ℝ →. ℝ} {βf βg : List (ℝ × ℝ)}
    (hf : IsVisserSpliet f) (hg : IsVisserSpliet g) (hH : MeetsDomainHyp f g)
    (hβf : RepresentsChain βf f) (hβg : RepresentsChain βg g)
    (hnvf : HasNoVerticalRun βf) (hnvg : HasNoVerticalRun βg) :
    IsVisserSpliet (f.comp g) ∧ RepresentsChain (composeChain βf βg) (f.comp g) ∧
      HasNoVerticalRun (composeChain βf βg) ∧
      (composeChain βf βg).length ≤ βf.length + βg.length := by
  obtain ⟨hc, hrep, hnv, _, hlen, _⟩ :=
    continuous_recovery_event_merge hf.1 hg.1 hH hβf hβg hnvf hnvg
  refine ⟨⟨hc, fun hne_comp ↦ ?_⟩, hrep, hnv, hlen⟩
  rw [domLower_comp_of_meetsDomainHyp hf.1.isNDLCF hg.1.isNDLCF hH hne_comp]
  obtain ⟨t, ht⟩ := hne_comp
  exact hg.2 ⟨t, (dom_comp_eq _ _ ▸ ht).1⟩

/-- Lower-unbounded initially-constant continuous arrival-time function on `(-∞, tMax]` with
constancy threshold `tMin ≤ tMax`: defined on `Set.Iic tMax`, continuous and non-decreasing on
`Set.Iic tMax`, piecewise affine on a strict subdivision of `[tMin, tMax]`, satisfying
`t ≤ evalTotal a t` for all `t ≤ tMax`, and constant on `(-∞, tMin]`. -/
def IsBlauthATF (tMin tMax : ℝ) (a : ℝ →. ℝ) : Prop :=
  tMin ≤ tMax ∧ a.Dom = Set.Iic tMax ∧ ContinuousOn (evalTotal a) (Set.Iic tMax) ∧
    MonotoneOn (evalTotal a) (Set.Iic tMax) ∧
    (∃ (m : ℕ) (s : Fin (m + 1) → ℝ), Order.IsStrictIntervalSubdivision s tMin tMax ∧
      ∀ k : Fin m, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
        evalTotal a t = c * t + d) ∧
    (∀ t ≤ tMax, t ≤ evalTotal a t) ∧ ∀ t ≤ tMin, evalTotal a t = evalTotal a tMin

theorem isBlauthATF_def (tMin tMax : ℝ) (a : ℝ →. ℝ) :
    IsBlauthATF tMin tMax a = (tMin ≤ tMax ∧ a.Dom = Set.Iic tMax ∧
      ContinuousOn (evalTotal a) (Set.Iic tMax) ∧ MonotoneOn (evalTotal a) (Set.Iic tMax) ∧
      (∃ (m : ℕ) (s : Fin (m + 1) → ℝ), Order.IsStrictIntervalSubdivision s tMin tMax ∧
        ∀ k : Fin m, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
          evalTotal a t = c * t + d) ∧
      (∀ t ≤ tMax, t ≤ evalTotal a t) ∧ ∀ t ≤ tMin, evalTotal a t = evalTotal a tMin) := by rfl

@[simp, grind =]
theorem isBlauthATF_iff {tMin tMax : ℝ} {a : ℝ →. ℝ} :
    IsBlauthATF tMin tMax a ↔ tMin ≤ tMax ∧ a.Dom = Set.Iic tMax ∧
      ContinuousOn (evalTotal a) (Set.Iic tMax) ∧ MonotoneOn (evalTotal a) (Set.Iic tMax) ∧
      (∃ (m : ℕ) (s : Fin (m + 1) → ℝ), Order.IsStrictIntervalSubdivision s tMin tMax ∧
        ∀ k : Fin m, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
          evalTotal a t = c * t + d) ∧
      (∀ t ≤ tMax, t ≤ evalTotal a t) ∧ ∀ t ≤ tMin, evalTotal a t = evalTotal a tMin := by rfl

/-- Restriction of a partial function `a` to `a.Dom ∩ Set.Icc tMin tMax`, mapping a lower-unbounded
ATF on `(-∞, u]` (`u ≤ tMax`) to the compact interval `[tMin, u]`. -/
noncomputable def restrictBlauthATF (tMin tMax : ℝ) (a : ℝ →. ℝ) : ℝ →. ℝ :=
  PFun.res (evalTotal a) (a.Dom ∩ Set.Icc tMin tMax)

theorem restrictBlauthATF_def (tMin tMax : ℝ) (a : ℝ →. ℝ) :
    restrictBlauthATF tMin tMax a = PFun.res (evalTotal a) (a.Dom ∩ Set.Icc tMin tMax) := by rfl

@[simp, grind =]
theorem dom_restrictBlauthATF (tMin tMax : ℝ) (a : ℝ →. ℝ) :
    (restrictBlauthATF tMin tMax a).Dom = a.Dom ∩ Set.Icc tMin tMax := dom_res_eq_set _ _

/-- Pointwise evaluation of `restrictBlauthATF tMin tMax a` on `a.Dom ∩ Set.Icc tMin tMax`. -/
theorem evalTotal_restrictBlauthATF {tMin tMax : ℝ} {a : ℝ →. ℝ} {t : ℝ}
    (ht : t ∈ a.Dom ∩ Set.Icc tMin tMax) :
    evalTotal (restrictBlauthATF tMin tMax a) t = evalTotal a t := evalTotal_res ht

/-- Constant left-extension of a compact-domain partial function `f` from `[tMin, tMax]` to
`Set.Iic tMax` via `t ↦ evalTotal f (max t tMin)`. -/
noncomputable def extendToBlauthATF (tMin tMax : ℝ) (f : ℝ →. ℝ) : ℝ →. ℝ :=
  PFun.res (fun t ↦ evalTotal f (max t tMin)) (Set.Iic tMax)

theorem extendToBlauthATF_def (tMin tMax : ℝ) (f : ℝ →. ℝ) :
    extendToBlauthATF tMin tMax f =
      PFun.res (fun t ↦ evalTotal f (max t tMin)) (Set.Iic tMax) := by rfl

@[simp, grind =]
theorem dom_extendToBlauthATF (tMin tMax : ℝ) (f : ℝ →. ℝ) :
    (extendToBlauthATF tMin tMax f).Dom = Set.Iic tMax := dom_res_eq_set _ _

/-- Pointwise evaluation of `extendToBlauthATF tMin tMax f` on `Set.Iic tMax`. -/
theorem evalTotal_extendToBlauthATF {tMin tMax : ℝ} {f : ℝ →. ℝ} {t : ℝ}
    (ht : t ∈ Set.Iic tMax) :
    evalTotal (extendToBlauthATF tMin tMax f) t = evalTotal f (max t tMin) := evalTotal_res ht

/-- Restricting any `IsBlauthATF tMin tMax a` produces a non-empty continuous anchored temporal map
in `IsNDCPWLF` and `IsAnchoredTemporal tMin` with domain `Set.Icc tMin tMax`, lower endpoint `tMin`,
and upper endpoint `tMax`. -/
theorem restrictBlauthATF_mem_anchored_ndcpwlf {tMin tMax : ℝ} {a : ℝ →. ℝ}
    (ha : IsBlauthATF tMin tMax a) :
    IsNDCPWLF (restrictBlauthATF tMin tMax a) ∧
      IsAnchoredTemporal tMin (restrictBlauthATF tMin tMax a) ∧
      (restrictBlauthATF tMin tMax a).Dom = Set.Icc tMin tMax ∧
      domLower (restrictBlauthATF tMin tMax a) = tMin ∧
      domUpper (restrictBlauthATF tMin tMax a) = tMax := by
  obtain ⟨hle, hdom_a, hcont_a, hmono_a, ⟨m, s, hs, hpieces⟩, hge_id, _⟩ := ha
  set f := restrictBlauthATF tMin tMax a
  have hf_dom : f.Dom = Set.Icc tMin tMax := by
    rw [dom_restrictBlauthATF, hdom_a]
    exact Set.inter_eq_right.2 fun _ ht ↦ ht.2
  have hf_eval : ∀ t ∈ Set.Icc tMin tMax, evalTotal f t = evalTotal a t := fun t ht ↦
    evalTotal_restrictBlauthATF ⟨hdom_a ▸ ht.2, ht⟩
  have hleft : ∀ t ∈ Set.Ioc tMin tMax, ContinuousWithinAt (evalTotal f) (Set.Iio t) t := by
    intro t ht
    have ht_Iic : t ∈ Set.Iic tMax := ht.2
    have ha_left : ContinuousWithinAt (evalTotal a) (Set.Iio t) t :=
      (hcont_a t ht_Iic).mono fun x hx ↦ hx.le.trans ht.2
    have heq : evalTotal f =ᶠ[nhdsWithin t (Set.Iio t)] evalTotal a := by
      filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
      exact hf_eval x ⟨hx.1.le, hx.2.le.trans ht.2⟩
    exact ha_left.congr_of_eventuallyEq heq (hf_eval t ⟨ht.1.le, ht.2⟩)
  have hlcpwl : IsLCPWL f := by
    rw [isLCPWL_iff]
    refine Or.inr ⟨tMin, tMax, hle, hf_dom, hleft, m, s, hs, fun k ↦ ?_⟩
    obtain ⟨c, d, hcd⟩ := hpieces k
    refine ⟨c, d, fun t ht ↦ ?_⟩
    have ht_Icc : t ∈ Set.Icc tMin tMax :=
      ⟨(hs.isIntervalSubdivision.mem_Icc k.castSucc).1.trans ht.1.le,
        ht.2.le.trans (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩
    rw [hf_eval t ht_Icc, hcd t ht]
  have hmono : MonotoneOn (evalTotal f) f.Dom := by
    rw [hf_dom]
    intro x hx y hy hxy
    rw [hf_eval x hx, hf_eval y hy]
    exact hmono_a hx.2 hy.2 hxy
  have hcont : ContinuousOn (evalTotal f) f.Dom := by
    rw [hf_dom]
    exact (hcont_a.mono Set.Icc_subset_Iic_self).congr fun x hx ↦ hf_eval x hx
  have hndc : IsNDCPWLF f := ⟨⟨hlcpwl, hmono⟩, hcont⟩
  have hlow : domLower f = tMin := domLower_of_dom_eq_Icc hle hf_dom
  have hup : domUpper f = tMax := domUpper_of_dom_eq_Icc hle hf_dom
  have hge_f : ∀ t ∈ f.Dom, t ≤ evalTotal f t := fun t ht ↦ by
    rw [hf_eval t (hf_dom ▸ ht)]; exact hge_id t (hf_dom ▸ ht).2
  have hanc : IsAnchoredTemporal tMin f :=
    ⟨⟨hndc.isNDLCF, fun _ ↦ hlow.le, hge_f⟩, ⟨hndc.isNDLCF, fun _ ↦ hlow.ge, hge_f⟩⟩
  exact ⟨hndc, hanc, hf_dom, hlow, hup⟩

/-- Extending any non-empty continuous anchored temporal map `f` (`IsNDCPWLF f` and
`IsAnchoredTemporal tMin f`) by the constant `evalTotal f tMin` below `tMin` yields a member of
`IsBlauthATF tMin (domUpper f)`. -/
theorem isBlauthATF_extendToBlauthATF {tMin : ℝ} {f : ℝ →. ℝ}
    (hf : IsNDCPWLF f) (hanc : IsAnchoredTemporal tMin f) (hne : f.Dom.Nonempty) :
    IsBlauthATF tMin (domUpper f) (extendToBlauthATF tMin (domUpper f) f) := by
  have hlow : domLower f = tMin := hanc.domLower_eq hne
  obtain ⟨hf_dom, hle_lu⟩ := hf.isNDLCF.isLCPWL.dom_eq_Icc_of_nonempty hne
  have hle : tMin ≤ domUpper f := hlow ▸ hle_lu
  have hf_dom' : f.Dom = Set.Icc tMin (domUpper f) := hlow ▸ hf_dom
  set a := extendToBlauthATF tMin (domUpper f) f
  have hmaps : Set.MapsTo (fun t : ℝ ↦ max t tMin) (Set.Iic (domUpper f)) f.Dom := fun t ht ↦ by
    rw [hf_dom']; exact ⟨le_max_right _ _, max_le ht hle⟩
  have hcont_a : ContinuousOn (evalTotal a) (Set.Iic (domUpper f)) :=
    (hf.continuousOn.comp (continuous_id.max continuous_const).continuousOn hmaps).congr
      fun _ ht ↦ evalTotal_extendToBlauthATF ht
  have hmono_a : MonotoneOn (evalTotal a) (Set.Iic (domUpper f)) := fun x hx y hy hxy ↦ by
    rw [evalTotal_extendToBlauthATF hx, evalTotal_extendToBlauthATF hy]
    exact hf.isNDLCF.monotoneOn (hmaps hx) (hmaps hy) (max_le_max_right tMin hxy)
  have hsub : ∃ (m : ℕ) (s : Fin (m + 1) → ℝ),
      Order.IsStrictIntervalSubdivision s tMin (domUpper f) ∧
      ∀ k : Fin m, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
        evalTotal a t = c * t + d := by
    obtain ⟨m, s, hs, hcells⟩ := hf.isNDLCF.isLCPWL.exists_subdivision_Ioc hne
    rw [hlow] at hs
    refine ⟨m, s, hs, fun k ↦ ?_⟩
    obtain ⟨c, d, hIoc, _, _⟩ := hcells k
    refine ⟨c, d, fun t ht ↦ ?_⟩
    have ht_Icc : t ∈ Set.Icc tMin (domUpper f) :=
      ⟨(hs.isIntervalSubdivision.mem_Icc k.castSucc).1.trans ht.1.le,
        ht.2.le.trans (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩
    rw [evalTotal_extendToBlauthATF ht_Icc.2, max_eq_left ht_Icc.1, hIoc t ⟨ht.1, ht.2.le⟩]
  refine ⟨hle, dom_extendToBlauthATF _ _ _, hcont_a, hmono_a, hsub, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [evalTotal_extendToBlauthATF ht]
    exact (le_max_left t tMin).trans (hanc.1.2.2 _ (hmaps ht))
  · rw [evalTotal_extendToBlauthATF (ht.trans hle), evalTotal_extendToBlauthATF hle,
      max_eq_right ht, max_self]

/-- Left-extending the compact restriction of a Blauth ATF recovers the original Blauth ATF. -/
theorem extendToBlauthATF_restrictBlauthATF {tMin tMax : ℝ} {a : ℝ →. ℝ}
    (ha : IsBlauthATF tMin tMax a) :
    extendToBlauthATF tMin tMax (restrictBlauthATF tMin tMax a) = a := by
  obtain ⟨hle, hdom_a, _, _, _, _, hconst⟩ := ha
  refine ext_dom_evalTotal.2 ⟨by rw [dom_extendToBlauthATF, hdom_a], fun t ht ↦ ?_⟩
  have ht_Iic : t ∈ Set.Iic tMax := by rwa [dom_extendToBlauthATF] at ht
  rw [evalTotal_extendToBlauthATF ht_Iic]
  rcases le_or_gt t tMin with htle | htgt
  · rw [max_eq_right htle,
      evalTotal_restrictBlauthATF ⟨hdom_a ▸ hle, ⟨le_rfl, hle⟩⟩, (hconst t htle).symm]
  · rw [max_eq_left htgt.le, evalTotal_restrictBlauthATF ⟨hdom_a ▸ ht_Iic, ⟨htgt.le, ht_Iic⟩⟩]

/-- Restricting the left-extension of a non-empty continuous anchored temporal map `f` recovers `f`.
-/
theorem restrictBlauthATF_extendToBlauthATF {tMin : ℝ} {f : ℝ →. ℝ}
    (hf : IsNDCPWLF f) (hanc : IsAnchoredTemporal tMin f) (hne : f.Dom.Nonempty) :
    restrictBlauthATF tMin (domUpper f) (extendToBlauthATF tMin (domUpper f) f) = f := by
  have hlow : domLower f = tMin := hanc.domLower_eq hne
  obtain ⟨hf_dom, _⟩ := hf.isNDLCF.isLCPWL.dom_eq_Icc_of_nonempty hne
  have hf_dom' : f.Dom = Set.Icc tMin (domUpper f) := hlow ▸ hf_dom
  have hdom_eq : (restrictBlauthATF tMin (domUpper f) (extendToBlauthATF tMin (domUpper f) f)).Dom =
      f.Dom := by
    rw [dom_restrictBlauthATF, dom_extendToBlauthATF, hf_dom']
    exact Set.inter_eq_right.2 fun _ ht ↦ ht.2
  refine ext_dom_evalTotal.2 ⟨hdom_eq, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc tMin (domUpper f) := hf_dom' ▸ hdom_eq ▸ ht
  rw [evalTotal_restrictBlauthATF ⟨ht_Icc.2, ht_Icc⟩, evalTotal_extendToBlauthATF ht_Icc.2,
    max_eq_left ht_Icc.1]

/-- Restricting Blauth ATFs to `[tMin, ·]` commutes unconditionally with partial-function
composition `PFun.comp` (both when the composed domain is empty and when its right endpoint shrinks
inside `[tMin, u₂]`). -/
theorem restrictBlauthATF_comp {tMin u₁ u₂ : ℝ} {a₁ a₂ : ℝ →. ℝ}
    (ha₁ : IsBlauthATF tMin u₁ a₁) (ha₂ : IsBlauthATF tMin u₂ a₂) :
    restrictBlauthATF tMin u₂ (a₁.comp a₂) =
      (restrictBlauthATF tMin u₁ a₁).comp (restrictBlauthATF tMin u₂ a₂) := by
  obtain ⟨hle₁, hdom₁, _, _, _, hge₁, _⟩ := ha₁
  obtain ⟨hle₂, hdom₂, _, _, _, hge₂, _⟩ := ha₂
  have hdom : (restrictBlauthATF tMin u₂ (a₁.comp a₂)).Dom =
      ((restrictBlauthATF tMin u₁ a₁).comp (restrictBlauthATF tMin u₂ a₂)).Dom := by
    ext t
    rw [dom_restrictBlauthATF, dom_comp_eq, dom_comp_eq, dom_restrictBlauthATF,
      dom_restrictBlauthATF]
    constructor
    · rintro ⟨⟨ht_a₂, ha₂_a₁⟩, ht_min, ht_u₂⟩
      have ht_mem : t ∈ a₂.Dom ∩ Set.Icc tMin u₂ := ⟨ht_a₂, ht_min, ht_u₂⟩
      refine ⟨ht_mem, ?_⟩
      rw [evalTotal_restrictBlauthATF ht_mem]
      exact ⟨ha₂_a₁, ht_min.trans (hge₂ t ht_u₂), (hdom₁ ▸ ha₂_a₁ : evalTotal a₂ t ∈ Set.Iic u₁)⟩
    · rintro ⟨⟨ht_a₂, ht_min, ht_u₂⟩, ha₂_mem⟩
      have ht_mem : t ∈ a₂.Dom ∩ Set.Icc tMin u₂ := ⟨ht_a₂, ht_min, ht_u₂⟩
      rw [evalTotal_restrictBlauthATF ht_mem] at ha₂_mem
      exact ⟨⟨ht_a₂, ha₂_mem.1⟩, ht_min, ht_u₂⟩
  refine ext_dom_evalTotal.2 ⟨hdom, fun t ht ↦ ?_⟩
  have ht_comp_r : t ∈ ((restrictBlauthATF tMin u₁ a₁).comp (restrictBlauthATF tMin u₂ a₂)).Dom :=
    hdom ▸ ht
  rw [dom_restrictBlauthATF] at ht
  have ht_mem₂ : t ∈ a₂.Dom ∩ Set.Icc tMin u₂ := ⟨(dom_comp_eq _ _ ▸ ht.1).1, ht.2⟩
  have hy_mem₁ : evalTotal a₂ t ∈ a₁.Dom ∩ Set.Icc tMin u₁ := by
    have hcr₂ := (dom_comp_eq _ _ ▸ ht_comp_r).2
    rwa [dom_restrictBlauthATF, evalTotal_restrictBlauthATF ht_mem₂] at hcr₂
  rw [evalTotal_restrictBlauthATF ht, evalTotal_comp ht.1, evalTotal_comp ht_comp_r,
    evalTotal_restrictBlauthATF ht_mem₂, evalTotal_restrictBlauthATF hy_mem₁]

/-- Composing two Blauth ATFs `a₁` and `a₂` yields `emptyPFun` when `u₁ < evalTotal a₂ tMin`, and
otherwise belongs to `IsBlauthATF tMin (domUpper (f₁.comp f₂))` and coincides with the constant
left-extension of `f₁.comp f₂`, where `f₁` and `f₂` are their compact restrictions. -/
theorem comp_eq_extendToBlauthATF_and_isBlauthATF {tMin u₁ u₂ : ℝ} {a₁ a₂ : ℝ →. ℝ}
    (ha₁ : IsBlauthATF tMin u₁ a₁) (ha₂ : IsBlauthATF tMin u₂ a₂) :
    let f₁ := restrictBlauthATF tMin u₁ a₁
    let f₂ := restrictBlauthATF tMin u₂ a₂
    ((f₁.comp f₂).Dom = ∅ → a₁.comp a₂ = emptyPFun) ∧
      ((f₁.comp f₂).Dom.Nonempty →
        a₁.comp a₂ = extendToBlauthATF tMin (domUpper (f₁.comp f₂)) (f₁.comp f₂) ∧
          IsBlauthATF tMin (domUpper (f₁.comp f₂)) (a₁.comp a₂)) := by
  dsimp only
  set f₁ := restrictBlauthATF tMin u₁ a₁
  set f₂ := restrictBlauthATF tMin u₂ a₂
  obtain ⟨hf₁_c, hf₁_anc, hf₁_dom, hf₁_low, hf₁_up⟩ := restrictBlauthATF_mem_anchored_ndcpwlf ha₁
  obtain ⟨hf₂_c, hf₂_anc, hf₂_dom, hf₂_low, _⟩ := restrictBlauthATF_mem_anchored_ndcpwlf ha₂
  have hH : MeetsDomainHyp f₁ f₂ :=
    meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hf₁_anc.1 hf₂_anc.2
  have hne₁ : f₁.Dom.Nonempty := ⟨tMin, hf₁_dom ▸ ⟨le_rfl, ha₁.1⟩⟩
  have hne₂ : f₂.Dom.Nonempty := ⟨tMin, hf₂_dom ▸ ⟨le_rfl, ha₂.1⟩⟩
  refine ⟨fun hemp ↦ ?_, fun hne_comp ↦ ?_⟩
  · have hgt : u₁ < evalTotal a₂ tMin := by
      have h1 := (comp_eq_emptyPFun_iff_of_meetsDomainHyp hf₁_c.isNDLCF hf₂_c.isNDLCF hH
        hne₁ hne₂).1 (eq_emptyPFun_iff_dom_eq_empty.2 hemp)
      rwa [hf₁_up, hf₂_low, evalTotal_restrictBlauthATF ⟨ha₂.2.1 ▸ ha₂.1, le_rfl, ha₂.1⟩] at h1
    rw [eq_emptyPFun_iff_dom_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro t ht
    rw [dom_comp_eq, ha₁.2.1, ha₂.2.1] at ht
    have ht2 : evalTotal a₂ t ≤ u₁ := ht.2
    rcases le_or_gt t tMin with htle | htgt
    · linarith [ha₂.2.2.2.2.2.2 t htle]
    · linarith [ha₂.2.2.2.1 ha₂.1 ht.1 htgt.le]
  · have hfc_c : IsNDCPWLF (f₁.comp f₂) := isNDCPWLF_comp_of_meetsDomainHyp hf₁_c hf₂_c hH
    have hfc_anc : IsAnchoredTemporal tMin (f₁.comp f₂) := isAnchoredTemporal_comp hf₁_anc hf₂_anc
    obtain ⟨hfc_dom, hfc_great⟩ :=
      dom_comp_eq_Icc_and_isGreatest_domUpper_of_meetsDomainHyp hf₁_c.isNDLCF hf₂_c.isNDLCF hH
        hne_comp
    rw [hf₂_low] at hfc_dom
    have hu'_Icc : domUpper (f₁.comp f₂) ∈ Set.Icc tMin u₂ := hf₂_dom ▸ hfc_great.1.1
    have hle_tMin : evalTotal a₂ tMin ≤ u₁ := by
      have htMin_mem : tMin ∈ (f₁.comp f₂).Dom := hfc_dom ▸ ⟨le_rfl, hu'_Icc.1⟩
      have h := (dom_comp_eq _ _ ▸ htMin_mem).2
      rw [hf₁_dom, evalTotal_restrictBlauthATF ⟨ha₂.2.1 ▸ ha₂.1, le_rfl, ha₂.1⟩] at h
      exact h.2
    have hdom_eq : (a₁.comp a₂).Dom = Set.Iic (domUpper (f₁.comp f₂)) := by
      ext t
      rw [dom_comp_eq, ha₁.2.1, ha₂.2.1]
      simp only [Set.mem_Iic]
      constructor
      · rintro ⟨ht_u₂, ha₂_le⟩
        rcases le_or_gt t tMin with htle | htgt
        · exact htle.trans hu'_Icc.1
        · refine hfc_great.2 ⟨hf₂_dom ▸ ⟨htgt.le, ht_u₂⟩, ?_⟩
          rwa [hf₁_up, evalTotal_restrictBlauthATF ⟨ha₂.2.1 ▸ ht_u₂, htgt.le, ht_u₂⟩]
      · intro ht_le
        rcases le_or_gt t tMin with htle | htgt
        · exact ⟨htle.trans ha₂.1, (ha₂.2.2.2.2.2.2 t htle).trans_le hle_tMin⟩
        · have ht_fc : t ∈ (f₁.comp f₂).Dom := hfc_dom ▸ ⟨htgt.le, ht_le⟩
          have ht_f₂ : t ∈ Set.Icc tMin u₂ := ⟨htgt.le, ht_le.trans hu'_Icc.2⟩
          have h := (dom_comp_eq _ _ ▸ ht_fc).2
          rw [hf₁_dom, evalTotal_restrictBlauthATF ⟨ha₂.2.1 ▸ ht_f₂.2, ht_f₂⟩] at h
          exact ⟨ht_f₂.2, h.2⟩
    have heq : a₁.comp a₂ = extendToBlauthATF tMin (domUpper (f₁.comp f₂)) (f₁.comp f₂) := by
      refine ext_dom_evalTotal.2 ⟨hdom_eq.trans (dom_extendToBlauthATF _ _ _).symm, fun t ht ↦ ?_⟩
      have ht_Iic : t ∈ Set.Iic (domUpper (f₁.comp f₂)) := hdom_eq ▸ ht
      rw [evalTotal_comp ht, evalTotal_extendToBlauthATF ht_Iic]
      have hm_fc : max t tMin ∈ (f₁.comp f₂).Dom :=
        hfc_dom ▸ ⟨le_max_right _ _, max_le ht_Iic hu'_Icc.1⟩
      have hm_Icc : max t tMin ∈ Set.Icc tMin u₂ :=
        ⟨le_max_right _ _, max_le (ht_Iic.trans hu'_Icc.2) ha₂.1⟩
      rw [evalTotal_comp hm_fc]
      have ha₂_eq : evalTotal a₂ t = evalTotal f₂ (max t tMin) := by
        rw [evalTotal_restrictBlauthATF ⟨ha₂.2.1 ▸ hm_Icc.2, hm_Icc⟩]
        rcases le_or_gt t tMin with htle | htgt
        · rw [max_eq_right htle, ha₂.2.2.2.2.2.2 t htle]
        · rw [max_eq_left htgt.le]
      have hy_Icc : evalTotal f₂ (max t tMin) ∈ Set.Icc tMin u₁ :=
        hf₁_dom ▸ (dom_comp_eq _ _ ▸ hm_fc).2
      have hy_a₁ : evalTotal f₂ (max t tMin) ∈ a₁.Dom := ha₁.2.1.symm ▸ hy_Icc.2
      rw [ha₂_eq, evalTotal_restrictBlauthATF ⟨hy_a₁, hy_Icc⟩]
    exact ⟨heq, heq ▸ isBlauthATF_extendToBlauthATF hfc_c hfc_anc hne_comp⟩

/-- Left-extension commutes with partial-function composition on non-empty continuous anchored
temporal maps. -/
theorem extendToBlauthATF_comp {tMin : ℝ} {f₁ f₂ : ℝ →. ℝ}
    (hf₁ : IsNDCPWLF f₁) (hanc₁ : IsAnchoredTemporal tMin f₁) (hne₁ : f₁.Dom.Nonempty)
    (hf₂ : IsNDCPWLF f₂) (hanc₂ : IsAnchoredTemporal tMin f₂) (hne₂ : f₂.Dom.Nonempty)
    (hne_comp : (f₁.comp f₂).Dom.Nonempty) :
    (extendToBlauthATF tMin (domUpper f₁) f₁).comp (extendToBlauthATF tMin (domUpper f₂) f₂) =
      extendToBlauthATF tMin (domUpper (f₁.comp f₂)) (f₁.comp f₂) := by
  have ha₁ := isBlauthATF_extendToBlauthATF hf₁ hanc₁ hne₁
  have ha₂ := isBlauthATF_extendToBlauthATF hf₂ hanc₂ hne₂
  have hr₁ := restrictBlauthATF_extendToBlauthATF hf₁ hanc₁ hne₁
  have hr₂ := restrictBlauthATF_extendToBlauthATF hf₂ hanc₂ hne₂
  have h := (comp_eq_extendToBlauthATF_and_isBlauthATF ha₁ ha₂).2 (by rwa [hr₁, hr₂])
  simpa only [hr₁, hr₂] using h.1

/-! ### 2. Taxonomy Properties and Breakpoint Bounds -/

/-- FIFO `-1` slope lower bound: if `t ↦ t + evalTotal τ t` is non-decreasing on `S` and
`evalTotal τ` is affine with slope `c` (`c * t + d`) on a non-empty open interval
`Set.Ioo t₁ t₂ ⊆ S`, then `-1 ≤ c`. -/
theorem neg_one_le_slope_of_fifo_on_Ioo {τ : ℝ →. ℝ} {S : Set ℝ} {t₁ t₂ c d : ℝ}
    (hfifo : MonotoneOn (fun t ↦ t + evalTotal τ t) S)
    (hlt : t₁ < t₂) (hsub : Set.Ioo t₁ t₂ ⊆ S)
    (haff : ∀ t ∈ Set.Ioo t₁ t₂, evalTotal τ t = c * t + d) : -1 ≤ c := by
  let x₁ := (2 * t₁ + t₂) / 3; let x₂ := (t₁ + 2 * t₂) / 3
  have hx₁ : x₁ ∈ Set.Ioo t₁ t₂ := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Set.Ioo t₁ t₂ := ⟨by dsimp only [x₂]; linarith, by dsimp only [x₂]; linarith⟩
  have hx₁₂ : x₁ < x₂ := by dsimp only [x₁, x₂]; linarith
  have hmono := hfifo (hsub hx₁) (hsub hx₂) hx₁₂.le
  dsimp only at hmono; rw [haff x₁ hx₁, haff x₂ hx₂] at hmono
  linarith [nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (c + 1) * (x₂ - x₁)) (sub_pos.2 hx₁₂)]

private lemma representsChain_singleton_const (a y : ℝ) :
    RepresentsChain [(a, y)] (PFun.res (fun _ ↦ y) (Set.Icc a a)) := by
  have hchain : IsBreakpointChain [(a, y)] := isBreakpointChain_singleton (a, y)
  refine ⟨hchain, ext_dom_evalTotal.2 ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [dom_selectedFun_of_ne_nil (by simp), dom_res_eq_set]; rfl
  · have ht_Icc : t ∈ Set.Icc a a := by rwa [dom_selectedFun_of_ne_nil (by simp)] at ht
    have hta : t = a := le_antisymm ht_Icc.2 ht_Icc.1; subst hta
    rw [evalTotal_res ht_Icc]; exact evalTotal_selectedFun_head hchain (by simp)

private lemma representsChain_pair_linearInterp {x₀ x₁ y₀ y₁ : ℝ}
    (hlt : x₀ < x₁) (hle : y₀ ≤ y₁) :
    RepresentsChain [(x₀, y₀), (x₁, y₁)]
      (PFun.res (linearInterp (x₀, y₀) (x₁, y₁)) (Set.Icc x₀ x₁)) := by
  have hchain : IsBreakpointChain [(x₀, y₀), (x₁, y₁)] := isBreakpointChain_iff.2
    (List.isChain_pair.2 ⟨hlt.le, hle, fun h ↦ hlt.ne (congrArg Prod.fst h)⟩)
  refine ⟨hchain, ext_dom_evalTotal.2 ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [dom_selectedFun_of_ne_nil (by simp), dom_res_eq_set]; rfl
  · have ht_Icc : t ∈ Set.Icc x₀ x₁ := by rwa [dom_selectedFun_of_ne_nil (by simp)] at ht
    rw [evalTotal_res ht_Icc]
    rcases eq_or_lt_of_le ht_Icc.1 with rfl | htx₀
    · rw [linearInterp_self_left]; exact evalTotal_selectedFun_head hchain (by simp)
    · rcases eq_or_lt_of_le ht_Icc.2 with rfl | htx₁
      · rw [evalTotal_selectedFun_at_first hchain (β₁ := [(x₀, y₀)]) (β₂ := []) rfl
          (by simp [htx₀]), linearInterp_self_right hlt.ne]
      · exact evalTotal_selectedFun_between hchain (β₁ := []) (β₂ := []) rfl ⟨htx₀, htx₁⟩

private lemma representsChain_triple_flat_sloped {x₁ x₂ y₀ y₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) (hy : y₀ ≤ y₂) :
    RepresentsChain [(0, y₀), (x₁, y₀), (x₂, y₂)]
      (PFun.res (fun t ↦ if t ≤ x₁ then y₀ else linearInterp (x₁, y₀) (x₂, y₂) t)
        (Set.Icc 0 x₂)) := by
  have h02 : (0 : ℝ) < x₂ := hx₁.trans hx₁₂
  have hchain : IsBreakpointChain [(0, y₀), (x₁, y₀), (x₂, y₂)] := by
    rw [isBreakpointChain_iff]
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨⟨hx₁.le, le_rfl, fun h ↦ hx₁.ne (congrArg Prod.fst h)⟩,
      ⟨hx₁₂.le, hy, fun h ↦ hx₁₂.ne (congrArg Prod.fst h)⟩⟩
  refine ⟨hchain, ext_dom_evalTotal.2 ⟨?_, fun t ht ↦ ?_⟩⟩
  · rw [dom_selectedFun_of_ne_nil (by simp), dom_res_eq_set]; rfl
  · have ht_Icc : t ∈ Set.Icc 0 x₂ := by rwa [dom_selectedFun_of_ne_nil (by simp)] at ht
    rw [evalTotal_res ht_Icc]
    rcases eq_or_lt_of_le ht_Icc.1 with rfl | ht0
    · simpa [hx₁.le] using evalTotal_selectedFun_head hchain (by simp)
    · rcases lt_trichotomy t x₁ with htx₁ | rfl | hx₁t
      · rw [evalTotal_selectedFun_between hchain (β₁ := []) (β₂ := [(x₂, y₂)]) rfl ⟨ht0, htx₁⟩,
          linearInterp_def]
        simp only [htx₁.le, ↓reduceIte]; ring
      · rw [evalTotal_selectedFun_at_first hchain (β₁ := [(0, y₀)]) (β₂ := [(x₂, y₂)]) rfl
          (by simp [hx₁])]
        simp only [le_refl, ↓reduceIte]
      · simp only [hx₁t.not_ge, ↓reduceIte]
        rcases eq_or_lt_of_le ht_Icc.2 with rfl | htx₂
        · rw [evalTotal_selectedFun_at_first hchain (β₁ := [(0, y₀), (x₁, y₀)]) (β₂ := []) rfl
            (by simp [h02, hx₁₂]), linearInterp_self_right hx₁₂.ne]
        · exact evalTotal_selectedFun_between hchain (β₁ := [(0, y₀)]) (β₂ := []) rfl ⟨hx₁t, htx₂⟩

private lemma representsChain_triple_clamp {e l s : ℝ} (he : 0 < e) (hel : e < l) :
    RepresentsChain [(0, e + s), (e, e + s), (l, l + s)]
      (PFun.res (fun t ↦ max t e + s) (Set.Icc 0 l)) := by
  have h := representsChain_triple_flat_sloped he hel (add_le_add_left hel.le s)
  refine ⟨h.1, h.2.trans (res_eq_res_of_eq rfl fun t _ ↦ ?_)⟩
  split_ifs with hte
  · rw [max_eq_right hte]
  · rw [max_eq_left (not_le.1 hte).le, linearInterp_def]
    dsimp only; have hne : l - e ≠ 0 := sub_ne_zero.2 hel.ne'; field_simp; ring

namespace RoutingInstance

variable {C : Type*}

/-- On every valid arc `(u, v) ∈ I.arcs` of a well-posed instance `I`, any affine piece of
`I.ttf u v` on a non-empty open subinterval of `I.arcDomain` has slope bounded below by `-1`. -/
theorem neg_one_le_slope_ttf (I : RoutingInstance C) (hI : I.IsWellPosed) {u v : Vertex C}
    (huv : (u, v) ∈ I.arcs) {t₁ t₂ c d : ℝ} (hlt : t₁ < t₂)
    (hsub : Set.Ioo t₁ t₂ ⊆ I.arcDomain)
    (haff : ∀ t ∈ Set.Ioo t₁ t₂, evalTotal (I.ttf u v) t = c * t + d) : -1 ≤ c := by
  have harc := (I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (u, v) huv
  have hfifo : MonotoneOn (fun t ↦ t + evalTotal (I.ttf u v) t) I.arcDomain :=
    fun x hx y hy hxy ↦ by
      have hle := harc.2.2.2.1 hx hy hxy
      rwa [I.evalTotal_arcATF u v (harc.1 ▸ hx), I.evalTotal_arcATF u v (harc.1 ▸ hy)] at hle
  exact neg_one_le_slope_of_fifo_on_Ioo hfifo hlt hsub haff

/-- Explicit jump-free breakpoint chain representing `I.vertexRTF v`: 1, 2, or 3 breakpoints for a
customer vertex according to whether `e = l = 0`, `e = 0 < l`, `0 < e = l`, or `0 < e < l`, and at
most 2 breakpoints for the origin and destination depot identities. -/
noncomputable def vertexRTFChain (I : RoutingInstance C) : Vertex C → List (ℝ × ℝ)
  | .orig => by
    classical
    let a₀ := max (I.earliest .orig) I.arcLower; let u₀ := min (I.latest .orig) I.arcUpper
    exact if u₀ < a₀ then [] else if a₀ = u₀ then [(a₀, a₀)] else [(a₀, a₀), (u₀, u₀)]
  | .dest => by
    classical
    exact if I.latest .dest = 0 then [(0, 0)] else [(0, 0), (I.latest .dest, I.latest .dest)]
  | .cust c => by
    classical
    let e := I.earliest (.cust c); let l := I.latest (.cust c); let s := I.service (.cust c)
    exact if e = 0 ∧ l = 0 then [(0, s)] else if e = 0 then [(0, s), (l, l + s)]
      else if e = l then [(0, e + s), (e, e + s)] else [(0, e + s), (e, e + s), (l, l + s)]

theorem vertexRTFChain_orig (I : RoutingInstance C) :
    I.vertexRTFChain .orig =
      let a₀ := max (I.earliest .orig) I.arcLower; let u₀ := min (I.latest .orig) I.arcUpper
      @ite _ (u₀ < a₀) (Classical.propDecidable _) []
        (@ite _ (a₀ = u₀) (Classical.propDecidable _) [(a₀, a₀)] [(a₀, a₀), (u₀, u₀)]) := by
  classical simp only [vertexRTFChain]

theorem vertexRTFChain_dest (I : RoutingInstance C) :
    I.vertexRTFChain .dest =
      @ite _ (I.latest .dest = 0) (Classical.propDecidable _) [(0, 0)]
        [(0, 0), (I.latest .dest, I.latest .dest)] := by
  classical simp only [vertexRTFChain]

theorem vertexRTFChain_cust (I : RoutingInstance C) (c : C) :
    I.vertexRTFChain (.cust c) =
      let e := I.earliest (.cust c); let l := I.latest (.cust c); let s := I.service (.cust c)
      @ite _ (e = 0 ∧ l = 0) (Classical.propDecidable _) [(0, s)]
        (@ite _ (e = 0) (Classical.propDecidable _) [(0, s), (l, l + s)]
          (@ite _ (e = l) (Classical.propDecidable _) [(0, e + s), (e, e + s)]
            [(0, e + s), (e, e + s), (l, l + s)])) := by
  classical simp only [vertexRTFChain]; congr

/-- Exact 4-case breakpoint-count formula for `I.vertexRTFChain (.cust c)`. -/
theorem length_vertexRTFChain_cust_eq (I : RoutingInstance C) (c : C) :
    (I.vertexRTFChain (.cust c)).length =
      if I.earliest (.cust c) = 0 ∧ I.latest (.cust c) = 0 then 1
      else if I.earliest (.cust c) = 0 then 2
      else if I.earliest (.cust c) = I.latest (.cust c) then 2
      else 3 := by
  classical rw [vertexRTFChain_cust]; dsimp only; split_ifs <;> rfl

/-- Every customer vertex RTF chain has between `1` and `3` breakpoints. -/
theorem length_vertexRTFChain_cust_bounds (I : RoutingInstance C) (c : C) :
    1 ≤ (I.vertexRTFChain (.cust c)).length ∧ (I.vertexRTFChain (.cust c)).length ≤ 3 := by
  classical rw [length_vertexRTFChain_cust_eq]; split_ifs <;> omega

/-- The destination depot vertex RTF chain has `1` or `2` breakpoints. -/
theorem length_vertexRTFChain_dest_le (I : RoutingInstance C) :
    1 ≤ (I.vertexRTFChain .dest).length ∧ (I.vertexRTFChain .dest).length ≤ 2 := by
  classical rw [vertexRTFChain_dest]; split_ifs <;> simp

/-- The origin depot vertex RTF chain has at most `2` breakpoints (`0` when the feasible departure
window is empty). -/
theorem length_vertexRTFChain_orig_le (I : RoutingInstance C) :
    (I.vertexRTFChain .orig).length ≤ 2 := by
  classical rw [vertexRTFChain_orig]; dsimp only; split_ifs <;> simp

/-- Every vertex RTF chain has at most `3` breakpoints. -/
theorem length_vertexRTFChain_le_three (I : RoutingInstance C) (v : Vertex C) :
    (I.vertexRTFChain v).length ≤ 3 := by
  cases v with
  | orig => exact (I.length_vertexRTFChain_orig_le).trans (by omega)
  | dest => exact (I.length_vertexRTFChain_dest_le).2.trans (by omega)
  | cust c => exact (I.length_vertexRTFChain_cust_bounds c).2

/-- In any well-posed instance `I`, `I.vertexRTFChain v` is a jump-free breakpoint chain
representing `I.vertexRTF v` for every vertex `v : Vertex C`. -/
theorem representsChain_and_hasNoVerticalRun_vertexRTFChain (I : RoutingInstance C)
    (hI : I.IsWellPosed) (v : Vertex C) :
    RepresentsChain (I.vertexRTFChain v) (I.vertexRTF v) ∧
      HasNoVerticalRun (I.vertexRTFChain v) := by
  classical
  have htw := (I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases v with
  | orig =>
    rw [vertexRTFChain_orig, vertexRTF_orig, arcDomain_def, Set.Icc_inter_Icc]; dsimp only
    set a₀ := max (I.earliest .orig) I.arcLower; set u₀ := min (I.latest .orig) I.arcUpper
    split_ifs with hlt heq
    · rw [Set.Icc_eq_empty_of_lt hlt, idOn_empty]; exact ⟨by simp, hasNoVerticalRun_nil⟩
    · rw [← heq, idOn_def, res_eq_res_of_eq (f := id) (T := Set.Icc a₀ a₀) (g := fun _ ↦ a₀) rfl
        (fun t ht ↦ le_antisymm ht.2 ht.1)]
      exact ⟨representsChain_singleton_const a₀ a₀, hasNoVerticalRun_singleton _⟩
    · have hlt' : a₀ < u₀ := lt_of_le_of_ne (not_lt.1 hlt) heq
      exact ⟨selectedFun_pair_id hlt', by rw [hasNoVerticalRun_iff]; simp [hlt']⟩
  | dest =>
    rw [vertexRTFChain_dest, vertexRTF_dest]
    have hld : 0 ≤ I.latest .dest := (htw .dest).1.trans (htw .dest).2.1
    split_ifs with h0
    · rw [h0, idOn_def, res_eq_res_of_eq (f := id) (T := Set.Icc (0 : ℝ) 0) (g := fun _ ↦ 0) rfl
        (fun t ht ↦ le_antisymm ht.2 ht.1)]
      exact ⟨representsChain_singleton_const 0 0, hasNoVerticalRun_singleton _⟩
    · have hpos : 0 < I.latest .dest := lt_of_le_of_ne hld (Ne.symm h0)
      exact ⟨selectedFun_pair_id hpos, by rw [hasNoVerticalRun_iff]; simp [hpos]⟩
  | cust c =>
    rw [vertexRTFChain_cust, vertexRTF_cust]; dsimp only
    obtain ⟨he0, hel, _⟩ := htw (.cust c)
    set e := I.earliest (.cust c); set l := I.latest (.cust c); set s := I.service (.cust c)
    split_ifs with h00 he_zero he_eq_l
    · obtain ⟨he_eq, hl_eq⟩ := h00
      rw [he_eq, hl_eq, res_eq_res_of_eq (T := Set.Icc (0 : ℝ) 0) (g := fun _ ↦ s) rfl
        (fun t ht ↦ by rw [le_antisymm ht.2 ht.1, max_self, zero_add])]
      exact ⟨representsChain_singleton_const 0 s, hasNoVerticalRun_singleton _⟩
    · have hl_pos : 0 < l := lt_of_le_of_ne (he0.trans hel) (Ne.symm fun hl0 ↦ h00 ⟨he_zero, hl0⟩)
      have hne : l - 0 ≠ 0 := sub_ne_zero.2 hl_pos.ne'
      rw [res_eq_res_of_eq (T := Set.Icc 0 l) (g := linearInterp (0, s) (l, l + s)) rfl (fun t ht ↦
        by rw [he_zero, max_eq_left ht.1, linearInterp_def]; dsimp only; field_simp; ring)]
      exact ⟨representsChain_pair_linearInterp hl_pos (by linarith),
        by rw [hasNoVerticalRun_iff]; simp [hl_pos]⟩
    · have he_pos : 0 < e := lt_of_le_of_ne he0 (Ne.symm he_zero)
      rw [← he_eq_l, res_eq_res_of_eq (T := Set.Icc 0 e) (g := linearInterp (0, e + s) (e, e + s))
        rfl (fun t ht ↦ by rw [max_eq_right ht.2, linearInterp_def]; dsimp only; ring)]
      exact ⟨representsChain_pair_linearInterp he_pos le_rfl,
        by rw [hasNoVerticalRun_iff]; simp [he_pos]⟩
    · have he_pos : 0 < e := lt_of_le_of_ne he0 (Ne.symm he_zero)
      have hel_lt : e < l := lt_of_le_of_ne hel he_eq_l
      exact ⟨representsChain_triple_clamp he_pos hel_lt,
        by rw [hasNoVerticalRun_iff]; simp [he_pos, hel_lt, he_pos.trans hel_lt]⟩

/-- For every valid arc `(u, v) ∈ I.arcs` of a well-posed instance `I` and any chain `βα`
representing `I.arcATF u v` with `βα.length ≤ I.bpBound`, composing `I.vertexRTFChain v` onto `βα`
via `composeChain` satisfies `MeetsDomainHyp`, represents `I.arcRTF u v`, and has at most
`I.bpBound + 3` breakpoints in at most `I.bpBound + 3` sweep events. -/
theorem representsChain_composeChain_arcRTF_and_length_le (I : RoutingInstance C)
    (hI : I.IsWellPosed) {u v : Vertex C} (huv : (u, v) ∈ I.arcs) {βα : List (ℝ × ℝ)}
    (hβα : RepresentsChain βα (I.arcATF u v)) (hlen : βα.length ≤ I.bpBound) :
    MeetsDomainHyp (I.vertexRTF v) (I.arcATF u v) ∧
      RepresentsChain (composeChain (I.vertexRTFChain v) βα) (I.arcRTF u v) ∧
      (composeChain (I.vertexRTFChain v) βα).length ≤ I.bpBound + 3 ∧
      composeEventCount (I.vertexRTFChain v) βα ≤ I.bpBound + 3 := by
  have hv_ne_orig : v ≠ .orig := ((I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ huv).2.2
  have hv_outer : IsOuterTemporal I.arcLower (I.vertexRTF v) := by
    cases v with
    | orig => exact False.elim (hv_ne_orig rfl)
    | dest => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_dest I hI).2
    | cust c => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_cust I hI c).2
  have hatf_anc := (isNDLCF_and_isAnchoredTemporal_arcATF I hI huv).2
  have hH := meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hv_outer hatf_anc.2
  have hv_rep := (I.representsChain_and_hasNoVerticalRun_vertexRTFChain hI v).1
  have hv_len := I.length_vertexRTFChain_le_three v
  rw [I.arcRTF_def]
  exact ⟨hH, representsChain_composeChain hH hv_rep hβα,
    (length_composeChain_le _ _).trans (by omega), (composeEventCount_le _ _).trans (by omega)⟩

/-- Along any route `rC` whose vertex sequence traverses arcs in `I.arcs` in a well-posed instance
`I`, the route duration function `I.routeRDF rC` belongs to `IsLCPWL` and takes non-negative values
throughout its domain. -/
theorem isLCPWL_and_nonneg_routeRDF (I : RoutingInstance C) (hI : I.IsWellPosed) {rC : List C}
    (hchain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs)) :
    IsLCPWL (I.routeRDF rC) ∧ ∀ t ∈ (I.routeRDF rC).Dom, 0 ≤ evalTotal (I.routeRDF rC) t := by
  have hrt := (isInnerTemporal_routeRTF_and_routeLeaves I hI hchain).1
  refine ⟨by rw [I.routeRDF_def]; exact isLCPWL_durationFun hrt.1.isLCPWL, fun t ht ↦ ?_⟩
  have ht' : t ∈ (I.routeRTF rC).Dom := by rwa [I.dom_routeRDF] at ht
  rw [I.routeRDF_def, evalTotal_durationFun ht', sub_nonneg]; exact hrt.2.2 t ht'

/-- Every defined value of `I.routeRTF rC` lies in `Set.Icc 0 (I.latest .dest)`. -/
theorem evalTotal_routeRTF_mem_Icc_dest (I : RoutingInstance C) (rC : List C) {t : ℝ}
    (ht : t ∈ (I.routeRTF rC).Dom) :
    evalTotal (I.routeRTF rC) t ∈ Set.Icc 0 (I.latest .dest) := by
  have hp_ne : (.orig :: rC.map Vertex.cust) ≠ [] := List.cons_ne_nil _ _
  have hrv : RouteVertices rC = (.orig :: rC.map Vertex.cust) ++ [.dest] := by
    rw [routeVertices_def]
  rw [I.routeRTF_def, hrv, I.pathRTF_append_singleton hp_ne .dest, I.vertexRTF_dest] at ht ⊢
  have hy_mem : evalTotal ((I.arcATF ((.orig :: rC.map Vertex.cust).getLast hp_ne) .dest).comp
      (I.pathRTF (.orig :: rC.map Vertex.cust))) t ∈ Set.Icc 0 (I.latest .dest) := by
    have h := (dom_comp_eq _ _ ▸ ht).2; rwa [dom_idOn] at h
  rw [evalTotal_comp ht, evalTotal_idOn hy_mem]; exact hy_mem

/-- Chain-invariant route duration and dispatch reading: for any breakpoint chain `β` representing
`I.routeRTF rC`, `I.routeMinDuration rC = chainMinDuration β` and
`I.routeDispatchTime rC = chainDispatchTime β`; moreover, when `I.IsFeasibleRoute rC` holds in a
well-posed instance `I`, `β` is non-empty, `I.routeDispatchTime rC ∈ (I.routeRTF rC).Dom`, and
`evalTotal (I.routeRDF rC) (I.routeDispatchTime rC) = I.routeMinDuration rC ≥ 0`. -/
theorem routeMinDuration_and_dispatchTime_of_representsChain (I : RoutingInstance C) {rC : List C}
    {β : List (ℝ × ℝ)} (hrep : RepresentsChain β (I.routeRTF rC)) :
    I.routeMinDuration rC = chainMinDuration β ∧ I.routeDispatchTime rC = chainDispatchTime β ∧
      (I.IsWellPosed → I.IsFeasibleRoute rC → β ≠ [] ∧
        I.routeDispatchTime rC ∈ (I.routeRTF rC).Dom ∧
        evalTotal (I.routeRDF rC) (I.routeDispatchTime rC) = I.routeMinDuration rC ∧
        0 ≤ I.routeMinDuration rC) := by
  have hmin_eq : I.routeMinDuration rC = minDurationPFun (I.routeRTF rC) := by
    rw [I.routeMinDuration_def, I.routeRDF_def, minDurationPFun_def]
  have hdisp_eq : I.routeDispatchTime rC = dispatchTimePFun (I.routeRTF rC) := by
    rw [I.routeDispatchTime_def, I.routeRDF_def, dispatchTimePFun_def]
  refine ⟨hmin_eq.trans (minDurationPFun_eq_chainMinDuration hrep),
    hdisp_eq.trans (dispatchTimePFun_eq_chainDispatchTime hrep), fun hI hfeas ↦ ?_⟩
  obtain ⟨_, hchain, _, _, hne⟩ := I.isFeasiblePath_iff.1 (I.isFeasibleRoute_iff.1 hfeas).2
  have hne_rt : (I.routeRTF rC).Dom.Nonempty := by rwa [I.routeRTF_def]
  have hβ_ne : β ≠ [] := fun hnil ↦
    hne_rt.ne_empty ((representsChain_nil_iff.1 (hnil ▸ hrep)) ▸ dom_emptyPFun)
  have hnd : IsNDLCF (I.routeRTF rC) :=
    (isInnerTemporal_routeRTF_and_routeLeaves I hI hchain).1.1
  obtain ⟨hmem_dom, hatt⟩ := hnd.attains_minDuration_at_dispatchTime hne_rt
  rw [← hdisp_eq] at hmem_dom
  rw [← hdisp_eq, ← I.routeRDF_def, ← hmin_eq] at hatt
  have hnonneg := (I.isLCPWL_and_nonneg_routeRDF hI hchain).2 (I.routeDispatchTime rC)
    (I.dom_routeRDF rC ▸ hmem_dom)
  exact ⟨hβ_ne, hmem_dom, hatt, hatt ▸ hnonneg⟩

end RoutingInstance

/-! ### 3. Stepwise/Non-Triangle Witness and Two-Customer Toy Route Witness -/

private lemma res_comp_res (f₂ f₁ : ℝ → ℝ) (S₂ S₁ : Set ℝ) :
    (PFun.res f₂ S₂).comp (PFun.res f₁ S₁) =
      PFun.res (fun t ↦ f₂ (f₁ t)) {t ∈ S₁ | f₁ t ∈ S₂} := by
  refine ext_dom_evalTotal.2 ⟨?_, fun t ht ↦ ?_⟩
  · rw [dom_comp_eq, dom_res_eq_set, dom_res_eq_set, dom_res_eq_set]
    ext x; simp only [Set.mem_sep_iff]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, by rwa [evalTotal_res hx] at hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, by rwa [evalTotal_res hx]⟩⟩
  · obtain ⟨ht₁_dom, ht₂_dom⟩ := Set.mem_sep_iff.1 (dom_comp_eq _ _ ▸ ht)
    have ht₁ : t ∈ S₁ := dom_res_eq_set f₁ S₁ ▸ ht₁_dom
    have ht₂ : f₁ t ∈ S₂ := by
      have h : evalTotal (PFun.res f₁ S₁) t ∈ S₂ := dom_res_eq_set f₂ S₂ ▸ ht₂_dom
      rwa [evalTotal_res ht₁] at h
    have ht₁₂ : t ∈ {x ∈ S₁ | f₁ x ∈ S₂} := ⟨ht₁, ht₂⟩
    rw [evalTotal_comp ht, evalTotal_res ht₁, evalTotal_res ht₂, evalTotal_res ht₁₂]

private lemma arcConditions_of_chain {C : Type*} (I : RoutingInstance C) {u v : Vertex C}
    {β : List (ℝ × ℝ)} (hlu : I.arcLower ≤ I.arcUpper) (hβ : IsBreakpointChain β) (hne : β ≠ [])
    (hhead : (β.head hne).1 = I.arcLower) (hlast : (β.getLast hne).1 = I.arcUpper)
    (hge : ∀ p ∈ β, p.1 ≤ p.2) (hlen : β.length ≤ I.bpBound)
    (httf : I.ttf u v = durationFun (selectedFun β)) :
    I.arcATF u v = selectedFun β ∧
      ((I.ttf u v).Dom = I.arcDomain ∧ IsLCPWL (I.ttf u v) ∧
        (∀ t ∈ I.arcDomain, 0 ≤ evalTotal (I.ttf u v) t) ∧
        MonotoneOn (evalTotal (I.arcATF u v)) I.arcDomain ∧
        ∃ γ, RepresentsChain γ (I.arcATF u v) ∧ γ.length ≤ I.bpBound) := by
  have hnd : IsNDLCF (selectedFun β) := isNDLCF_selectedFun hβ
  have hdom_sel : (selectedFun β).Dom = I.arcDomain := by
    rw [dom_selectedFun_of_ne_nil hne, hhead, hlast, I.arcDomain_def]
  have hdom_τ : (durationFun (selectedFun β)).Dom = I.arcDomain := by rw [dom_durationFun, hdom_sel]
  have hmin_ge : 0 ≤ chainMinDuration β := by
    cases β with
    | nil => exact False.elim (hne rfl)
    | cons p₀ ps =>
      have hall : ∀ q ∈ p₀ :: ps, 0 ≤ q.2 - q.1 := fun q hq ↦ sub_nonneg.2 (hge q hq)
      rw [chainMinDuration_def]
      suffices ∀ (xs : List (ℝ × ℝ)) (init : ℝ), 0 ≤ init → (∀ q ∈ xs, 0 ≤ q.2 - q.1) →
          0 ≤ xs.foldl (fun acc q ↦ min acc (q.2 - q.1)) init from
        this ps (p₀.2 - p₀.1) (hall p₀ List.mem_cons_self)
          (fun q hq ↦ hall q (List.mem_cons_of_mem _ hq))
      intro xs
      induction xs with
      | nil => exact fun _ hi _ ↦ hi
      | cons x rest ih =>
        intro init hi hxs
        exact ih (min init (x.2 - x.1)) (le_min hi (hxs x List.mem_cons_self))
          (fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq))
  have hbdd : BddBelow (evalTotal (durationFun (selectedFun β)) '' (selectedFun β).Dom) :=
    ⟨evalTotal (selectedFun β) I.arcLower - I.arcUpper, by
      rintro _ ⟨s, hs, rfl⟩
      have hs' : s ∈ Set.Icc I.arcLower I.arcUpper := I.arcDomain_def ▸ hdom_sel ▸ hs
      rw [evalTotal_durationFun hs]
      linarith [hnd.monotoneOn (hdom_sel ▸ I.arcDomain_def ▸ ⟨le_rfl, hlu⟩) hs hs'.1, hs'.2]⟩
  have hnonneg : ∀ t ∈ I.arcDomain, 0 ≤ evalTotal (durationFun (selectedFun β)) t := fun t ht ↦ by
    have ht_sel : t ∈ (selectedFun β).Dom := hdom_sel ▸ ht
    have hmin_eq := minDurationPFun_eq_chainMinDuration (h := selectedFun β) ⟨hβ, rfl⟩
    refine hmin_ge.trans (hmin_eq ▸ ?_)
    rw [minDurationPFun_def]; exact csInf_le hbdd (Set.mem_image_of_mem _ ht_sel)
  have hatf : I.arcATF u v = selectedFun β := by
    rw [I.arcATF_def, httf]
    refine ext_dom_evalTotal.2 ⟨by rw [dom_res_eq_set, hdom_τ, hdom_sel], fun t ht ↦ ?_⟩
    have ht_sel : t ∈ (selectedFun β).Dom := by rwa [dom_res_eq_set, hdom_τ, ← hdom_sel] at ht
    have ht_τ : t ∈ (durationFun (selectedFun β)).Dom := by rwa [dom_res_eq_set] at ht
    rw [evalTotal_res ht_τ, evalTotal_durationFun ht_sel, add_sub_cancel]
  rw [httf, hatf]
  exact ⟨rfl, hdom_τ, isLCPWL_durationFun hnd.isLCPWL, hnonneg, hdom_sel ▸ hnd.monotoneOn,
    β, ⟨hβ, rfl⟩, hlen⟩

/-- Existence of a well-posed two-customer DM-TDVRPTW instance `I : RoutingInstance (Fin 2)` that
simultaneously exhibits:
(a) strict failure of the arrival-time triangle inequality on valid arcs, and
(b) a genuinely discontinuous stepwise arc arrival-time function (`¬ IsNDCPWLF`). -/
theorem exists_wellPosed_nonTriangle_and_stepwise_arcATF :
    ∃ I : RoutingInstance (Fin 2), I.IsWellPosed ∧
      (∃ (u v w : Vertex (Fin 2)) (t : ℝ),
        (u, v) ∈ I.arcs ∧ (v, w) ∈ I.arcs ∧ (u, w) ∈ I.arcs ∧
        t ∈ I.arcDomain ∧ t ∈ ((I.arcATF v w).comp (I.arcATF u v)).Dom ∧
        evalTotal ((I.arcATF v w).comp (I.arcATF u v)) t < evalTotal (I.arcATF u w) t) ∧
      ∃ u v : Vertex (Fin 2), (u, v) ∈ I.arcs ∧ ¬ IsNDCPWLF (I.arcATF u v) := by
  let β_step : List (ℝ × ℝ) := [(0, 1), (2, 3), (2, 4), (4, 6)]
  let β_fast : List (ℝ × ℝ) := [(0, 1), (4, 5)]
  let β_slow : List (ℝ × ℝ) := [(0, 3), (4, 7)]
  have hβ_step : IsBreakpointChain β_step := by
    rw [isBreakpointChain_iff]
    simp only [β_step, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hβ_fast : IsBreakpointChain β_fast :=
    isBreakpointChain_iff.2 (List.isChain_pair.2 ⟨by norm_num, by norm_num, by norm_num⟩)
  have hβ_slow : IsBreakpointChain β_slow :=
    isBreakpointChain_iff.2 (List.isChain_pair.2 ⟨by norm_num, by norm_num, by norm_num⟩)
  let I : RoutingInstance (Fin 2) := {
    horizon := 8, arcLower := 0, arcUpper := 4, fleetBound := 2, capacity := 10, bpBound := 4,
    fleetCost := 0, demand := fun | .cust _ => 1 | _ => 0, service := fun _ ↦ 0,
    earliest := fun _ ↦ 0, latest := fun _ ↦ 8,
    arcs := {(.orig, .cust 0), (.cust 0, .cust 1), (.orig, .cust 1), (.cust 1, .dest)},
    ttf := fun i j ↦
      if i = .cust 1 ∧ j = .dest then durationFun (selectedFun β_step)
      else if i = .orig ∧ j = .cust 1 then durationFun (selectedFun β_slow)
      else durationFun (selectedFun β_fast) }
  have hc_step := arcConditions_of_chain I (u := .cust 1) (v := .dest) (by norm_num [I]) hβ_step
    (by simp [β_step]) rfl rfl (by
      intro p hp; simp only [β_step, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num) (by simp [I, β_step]) (by simp [I])
  have hc_slow := arcConditions_of_chain I (u := .orig) (v := .cust 1) (by norm_num [I]) hβ_slow
    (by simp [β_slow]) rfl rfl (by
      intro p hp; simp only [β_slow, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num) (by simp [I, β_slow]) (by simp [I])
  have hc_fast : ∀ i j, ¬ (i = .cust 1 ∧ j = .dest) → ¬ (i = .orig ∧ j = .cust 1) →
      I.arcATF i j = selectedFun β_fast ∧ ((I.ttf i j).Dom = I.arcDomain ∧ IsLCPWL (I.ttf i j) ∧
        (∀ t ∈ I.arcDomain, 0 ≤ evalTotal (I.ttf i j) t) ∧
        MonotoneOn (evalTotal (I.arcATF i j)) I.arcDomain ∧
        ∃ γ, RepresentsChain γ (I.arcATF i j) ∧ γ.length ≤ I.bpBound) := fun i j h1 h2 ↦
    arcConditions_of_chain I (by norm_num [I]) hβ_fast (by simp [β_fast]) rfl rfl (by
      intro p hp; simp only [β_fast, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num) (by simp [I, β_fast]) (by simp [I, h1, h2])
  refine ⟨I, ?_, ?_, .cust 1, .dest, by simp [I], ?_⟩
  · rw [I.isWellPosed_iff]
    refine ⟨⟨0⟩, by norm_num [I], by norm_num [I], by norm_num [I], by decide, by norm_num [I],
      by decide, by norm_num [I], fun v ↦ ⟨by cases v <;> norm_num [I], le_rfl⟩,
      rfl, rfl, rfl, rfl, fun _ ↦ ⟨le_rfl, by norm_num [I], le_rfl⟩, ?_, ?_⟩
    · intro e he; simp only [I, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro e he; simp only [I, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact (hc_fast _ _ (by decide) (by decide)).2
      · exact (hc_fast _ _ (by decide) (by decide)).2
      · exact hc_slow.2
      · exact hc_step.2
  · have hf1 := (hc_fast .orig (.cust 0) (by decide) (by decide)).1
    have hf2 := (hc_fast (.cust 0) (.cust 1) (by decide) (by decide)).1
    have hdom_f : (selectedFun β_fast).Dom = Set.Icc 0 4 := by
      rw [dom_selectedFun_of_ne_nil (by simp [β_fast])]; rfl
    have hv0 : evalTotal (selectedFun β_fast) 0 = 1 :=
      evalTotal_selectedFun_head hβ_fast (by simp [β_fast])
    have hv1 : evalTotal (selectedFun β_fast) 1 = 2 := by
      rw [evalTotal_selectedFun_between hβ_fast (β₁ := []) (β₂ := []) rfl (by norm_num),
        linearInterp_def]; norm_num [β_fast]
    have hvs0 : evalTotal (selectedFun β_slow) 0 = 3 :=
      evalTotal_selectedFun_head hβ_slow (by simp [β_slow])
    have hmem_comp : (0 : ℝ) ∈ ((selectedFun β_fast).comp (selectedFun β_fast)).Dom := by
      rw [dom_comp_eq, hdom_f]; exact Set.mem_sep_iff.2 ⟨by norm_num, by rw [hv0]; norm_num⟩
    refine ⟨.orig, .cust 0, .cust 1, 0, by simp [I], by simp [I], by simp [I],
      by norm_num [I, RoutingInstance.arcDomain_def], by rwa [hf1, hf2], ?_⟩
    rw [hf1, hf2, hc_slow.1, evalTotal_comp hmem_comp, hv0, hv1, hvs0]; norm_num
  · intro hcont_step
    rw [hc_step.1] at hcont_step
    have hdom_s : (selectedFun β_step).Dom = Set.Icc 0 4 := by
      rw [dom_selectedFun_of_ne_nil (by simp [β_step])]; rfl
    have hne_s : (selectedFun β_step).Dom.Nonempty := ⟨2, hdom_s ▸ by norm_num⟩
    have hup_s : domUpper (selectedFun β_step) = 4 := domUpper_of_dom_eq_Icc (by norm_num) hdom_s
    have h2_mem : (selectedFun β_step).Dom ∈ nhdsWithin (2 : ℝ) (Set.Ioi 2) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (2 : ℝ) < 4)] with x hx
      exact hdom_s ▸ ⟨by linarith [hx.1], hx.2.le⟩
    have htend : Tendsto (evalTotal (selectedFun β_step)) (nhdsWithin 2 (Set.Ioi 2))
        (nhds (evalTotal (selectedFun β_step) 2)) :=
      (hcont_step.continuousOn 2 (hdom_s ▸ by norm_num)).tendsto.mono_left
        (nhdsWithin_le_iff.2 h2_mem)
    have hrlim1 := rightLim_eq_of_tendsto hne_s (hup_s ▸ by norm_num) htend
    have hev2 := evalTotal_selectedFun_at_first hβ_step (β₁ := [(0, 1)]) (β₂ := [(2, 4), (4, 6)])
      rfl (by norm_num)
    have hrlim2 := rightLim_selectedFun_at_last hβ_step (β₁ := [(0, 1), (2, 3)]) (β₂ := []) rfl
      (by norm_num)
    linarith

private def rushHourChain : List (ℝ × ℝ) := [(0, 2), (2, 4), (4, 10), (8, 11), (12, 14)]

private def constTwoChain : List (ℝ × ℝ) := [(0, 2), (12, 14)]

/-- Concrete two-customer DM-TDVRPTW instance over the horizon `[0, 12]` with zero service times,
time windows `[4, 9]` at customer `0` and `[6, 9]` at customer `1`, depot windows `[0, 12]`, a
rush-hour bump on the origin-to-first-customer travel time, and constant travel times `2` elsewhere.
-/
noncomputable def toyRouteInstance : RoutingInstance (Fin 2) where
  horizon := 12; arcLower := 0; arcUpper := 12; fleetBound := 1; capacity := 10; bpBound := 5
  fleetCost := 0; demand := fun | .cust _ => 1 | _ => 0; service := fun _ ↦ 0
  earliest := fun | .cust 0 => 4 | .cust 1 => 6 | _ => 0
  latest := fun | .cust 0 => 9 | .cust 1 => 9 | _ => 12
  arcs := {(.orig, .cust 0), (.cust 0, .cust 1), (.cust 1, .dest)}
  ttf := fun i j ↦
    if i = .orig ∧ j = .cust 0 then durationFun (selectedFun rushHourChain)
    else durationFun (selectedFun constTwoChain)

private lemma isBreakpointChain_rushHourChain : IsBreakpointChain rushHourChain := by
  rw [isBreakpointChain_iff]
  simp only [rushHourChain, List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩

private lemma isBreakpointChain_constTwoChain : IsBreakpointChain constTwoChain :=
  isBreakpointChain_iff.2 (List.isChain_pair.2 ⟨by norm_num, by norm_num, by norm_num⟩)

private lemma evalTotal_rushHourChain_pieces :
    (∀ t ∈ Set.Icc (0 : ℝ) 2, evalTotal (selectedFun rushHourChain) t = t + 2) ∧
      (∀ t ∈ Set.Icc (2 : ℝ) 4, evalTotal (selectedFun rushHourChain) t = 3 * t - 2) ∧
      ∀ t ∈ Set.Ioc (3 : ℝ) 12, 7 < evalTotal (selectedFun rushHourChain) t := by
  have hβ := isBreakpointChain_rushHourChain
  have hnd := isNDLCF_selectedFun hβ
  have hdom : (selectedFun rushHourChain).Dom = Set.Icc 0 12 := by
    rw [dom_selectedFun_of_ne_nil (by simp [rushHourChain])]; rfl
  have hp1 : ∀ t ∈ Set.Icc (0 : ℝ) 2, evalTotal (selectedFun rushHourChain) t = t + 2 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [rushHourChain] using evalTotal_selectedFun_head hβ (by simp [rushHourChain])
    · rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · rw [evalTotal_selectedFun_at_first hβ (β₁ := [(0, 2)])
          (β₂ := [(4, 10), (8, 11), (12, 14)]) rfl (by norm_num)]; norm_num
      · rw [evalTotal_selectedFun_between hβ (β₁ := [])
          (β₂ := [(4, 10), (8, 11), (12, 14)]) rfl ⟨ht0, ht2⟩, linearInterp_def]
        dsimp only; ring
  have hp2 : ∀ t ∈ Set.Icc (2 : ℝ) 4, evalTotal (selectedFun rushHourChain) t = 3 * t - 2 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht2
    · rw [hp1 2 (by norm_num)]; norm_num
    · rcases eq_or_lt_of_le ht.2 with rfl | ht4
      · rw [evalTotal_selectedFun_at_first hβ (β₁ := [(0, 2), (2, 4)])
          (β₂ := [(8, 11), (12, 14)]) rfl (by norm_num)]; norm_num
      · rw [evalTotal_selectedFun_between hβ (β₁ := [(0, 2)])
          (β₂ := [(8, 11), (12, 14)]) rfl ⟨ht2, ht4⟩, linearInterp_def]
        dsimp only; ring
  refine ⟨hp1, hp2, fun t ht ↦ ?_⟩
  rcases le_or_gt t 4 with ht4 | ht4
  · rw [hp2 t ⟨by linarith [ht.1], ht4⟩]; linarith [ht.1]
  · have h4 : evalTotal (selectedFun rushHourChain) 4 = 10 := hp2 4 (by norm_num) ▸ by norm_num
    have hmono := hnd.monotoneOn (hdom ▸ by norm_num : (4 : ℝ) ∈ _)
      (hdom ▸ ⟨by linarith [ht.1], ht.2⟩) ht4.le
    linarith

private lemma selectedFun_constTwoChain_eq_res :
    selectedFun constTwoChain = PFun.res (fun t ↦ t + 2) (Set.Icc 0 12) :=
  (representsChain_pair_linearInterp (x₀ := 0) (x₁ := 12) (y₀ := 2) (y₁ := 14)
    (by norm_num) (by norm_num)).2.trans (res_eq_res_of_eq rfl fun t _ ↦ by
      rw [linearInterp_def]; dsimp only; ring)

/-- Complete taxonomy verification on `toyRouteInstance` for route `[0, 1]`: `toyRouteInstance` is
well-posed, `[0, 1]` is a feasible route with `[(0, 8), (2, 8), (3, 11)]` representing its route
ready-time function, `(toyRouteInstance.routeRTF [0, 1]).Dom = Set.Icc 0 3`, its route duration
function is non-monotone on `[0, 3]` (decreasing at rate `-1` on `[0, 2]` and increasing on
`[2, 3]`), its minimum duration is `6`, and its earliest optimal dispatch time is `2`. -/
theorem toyRouteInstance_spec :
    toyRouteInstance.IsWellPosed ∧ toyRouteInstance.IsFeasibleRoute [0, 1] ∧
      RepresentsChain [(0, 8), (2, 8), (3, 11)] (toyRouteInstance.routeRTF [0, 1]) ∧
      (toyRouteInstance.routeRTF [0, 1]).Dom = Set.Icc 0 3 ∧
      ¬ MonotoneOn (evalTotal (toyRouteInstance.routeRDF [0, 1])) (Set.Icc 0 3) ∧
      toyRouteInstance.routeMinDuration [0, 1] = 6 ∧
      toyRouteInstance.routeDispatchTime [0, 1] = 2 := by
  have hc_o0 := arcConditions_of_chain toyRouteInstance (u := .orig) (v := .cust 0)
    (by norm_num [toyRouteInstance]) isBreakpointChain_rushHourChain (by simp [rushHourChain]) rfl
    rfl (by intro p hp; simp only [rushHourChain, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by simp [toyRouteInstance, rushHourChain]) (by simp [toyRouteInstance])
  have hc_c2 : ∀ i j, ¬ (i = .orig ∧ j = .cust 0) →
      toyRouteInstance.arcATF i j = selectedFun constTwoChain ∧
        ((toyRouteInstance.ttf i j).Dom = toyRouteInstance.arcDomain ∧
          IsLCPWL (toyRouteInstance.ttf i j) ∧
          (∀ t ∈ toyRouteInstance.arcDomain, 0 ≤ evalTotal (toyRouteInstance.ttf i j) t) ∧
          MonotoneOn (evalTotal (toyRouteInstance.arcATF i j)) toyRouteInstance.arcDomain ∧
          ∃ γ, RepresentsChain γ (toyRouteInstance.arcATF i j) ∧
            γ.length ≤ toyRouteInstance.bpBound) := fun i j hne ↦
    arcConditions_of_chain toyRouteInstance (by norm_num [toyRouteInstance])
      isBreakpointChain_constTwoChain (by simp [constTwoChain]) rfl rfl (by
        intro p hp; simp only [constTwoChain, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> norm_num)
      (by simp [toyRouteInstance, constTwoChain]) (by simp [toyRouteInstance, hne])
  have hwp : toyRouteInstance.IsWellPosed := by
    rw [RoutingInstance.isWellPosed_iff]
    refine ⟨⟨0⟩, by norm_num [toyRouteInstance], by norm_num [toyRouteInstance],
      by norm_num [toyRouteInstance], by decide, by norm_num [toyRouteInstance], by decide,
      by norm_num [toyRouteInstance],
      fun v ↦ ⟨by cases v <;> norm_num [toyRouteInstance], le_rfl⟩,
      rfl, rfl, rfl, rfl, fun v ↦ ?_, ?_, ?_⟩
    · cases v with
      | orig => norm_num [toyRouteInstance]
      | dest => norm_num [toyRouteInstance]
      | cust c => fin_cases c <;> norm_num [toyRouteInstance]
    · intro e he; simp only [toyRouteInstance, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> decide
    · intro e he; simp only [toyRouteInstance, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hc_o0.2
      · exact (hc_c2 _ _ (by decide)).2
      · exact (hc_c2 _ _ (by decide)).2
  obtain ⟨hrush1, hrush2, hrush_gt⟩ := evalTotal_rushHourChain_pieces
  have hdom_rush : (selectedFun rushHourChain).Dom = Set.Icc 0 12 := by
    rw [dom_selectedFun_of_ne_nil (by simp [rushHourChain])]; rfl
  have hrush_res : selectedFun rushHourChain =
      PFun.res (evalTotal (selectedFun rushHourChain)) (Set.Icc 0 12) :=
    ext_dom_evalTotal.2 ⟨hdom_rush.trans (dom_res_eq_set _ _).symm, fun t ht ↦
      (evalTotal_res (hdom_rush ▸ ht)).symm⟩
  have hrt_res : toyRouteInstance.routeRTF [0, 1] =
      PFun.res (fun t ↦ max (3 * t + 2) 8) (Set.Icc 0 3) := by
    have hbase : toyRouteInstance.pathBaseDom .orig = Set.Icc 0 12 := by
      rw [RoutingInstance.pathBaseDom_orig, RoutingInstance.arcDomain_def]; simp [toyRouteInstance]
    have hrv : RouteVertices ([0, 1] : List (Fin 2)) =
        ((([.orig] ++ [.cust 0]) ++ [.cust 1]) ++ [.dest]) := rfl
    rw [RoutingInstance.routeRTF_def, hrv,
      RoutingInstance.pathRTF_append_singleton _ (by simp) .dest,
      RoutingInstance.pathRTF_append_singleton _ (by simp) (.cust 1),
      RoutingInstance.pathRTF_append_singleton _ (by simp) (.cust 0),
      RoutingInstance.pathRTF_singleton]
    dsimp only [List.cons_append, List.nil_append, List.getLast]
    rw [hbase, hc_o0.1, (hc_c2 (.cust 0) (.cust 1) (by decide)).1,
      (hc_c2 (.cust 1) .dest (by decide)).1, RoutingInstance.vertexRTF_cust,
      RoutingInstance.vertexRTF_cust, RoutingInstance.vertexRTF_dest, idOn_def, hrush_res,
      selectedFun_constTwoChain_eq_res]
    change (PFun.res id (Set.Icc 0 12)).comp ((PFun.res (fun t ↦ t + 2) (Set.Icc 0 12)).comp
      ((PFun.res (fun t ↦ max t 6 + 0) (Set.Icc 0 9)).comp
        ((PFun.res (fun t ↦ t + 2) (Set.Icc 0 12)).comp
          ((PFun.res (fun t ↦ max t 4 + 0) (Set.Icc 0 9)).comp
            ((PFun.res (evalTotal (selectedFun rushHourChain)) (Set.Icc 0 12)).comp
              (PFun.res id (Set.Icc 0 12))))))) = _
    repeat rw [res_comp_res]
    refine res_eq_res_of_eq ?_ fun t ht ↦ ?_
    · ext t
      simp only [Set.mem_sep_iff, Set.mem_Icc, id_eq, add_zero]
      constructor
      · rintro ⟨⟨⟨⟨⟨⟨⟨ht0, ht12⟩, _⟩, _⟩, _⟩, _, hy1_9⟩, _⟩, _⟩
        refine ⟨ht0, ?_⟩
        by_contra hgt3
        linarith [hrush_gt t ⟨not_le.1 hgt3, ht12⟩,
          le_max_left (evalTotal (selectedFun rushHourChain) t) 4]
      · rintro ⟨ht0, ht3⟩
        have hr_b : evalTotal (selectedFun rushHourChain) t ∈ Set.Icc (2 : ℝ) 7 := by
          rcases le_or_gt t 2 with ht2 | ht2
          · rw [hrush1 t ⟨ht0, ht2⟩]; exact ⟨by linarith, by linarith⟩
          · rw [hrush2 t ⟨ht2.le, by linarith⟩]; exact ⟨by linarith, by linarith⟩
        obtain ⟨hr1, hr2⟩ := hr_b
        have hm1 : 4 ≤ max (evalTotal (selectedFun rushHourChain) t) 4 := le_max_right _ _
        have hm2 : max (evalTotal (selectedFun rushHourChain) t) 4 ≤ 7 := max_le hr2 (by norm_num)
        have hm2_1 : 6 ≤ max (max (evalTotal (selectedFun rushHourChain) t) 4 + 2) 6 :=
          le_max_right _ _
        have hm2_2 : max (max (evalTotal (selectedFun rushHourChain) t) 4 + 2) 6 ≤ 9 :=
          max_le (by linarith) (by norm_num)
        exact ⟨⟨⟨⟨⟨⟨⟨ht0, by linarith⟩, ht0, by linarith⟩,
          by linarith, by linarith⟩, by linarith, by linarith⟩,
          by linarith, by linarith⟩, by linarith, by linarith⟩,
          by linarith, by linarith⟩
    · simp only [id_eq, add_zero]
      rcases le_or_gt t 2 with ht2 | ht2
      · have hr := hrush1 t ⟨ht.1, ht2⟩
        have hm1 : max (t + 2) 4 = 4 := max_eq_right (by linarith)
        have hm3 : max (3 * t + 2) 8 = 8 := max_eq_right (by linarith [ht.1, ht2])
        rw [hr, hm1, hm3]; norm_num
      · have hr := hrush2 t ⟨ht2.le, by linarith [ht.2]⟩
        have hm1 : max (3 * t - 2) 4 = 3 * t - 2 := max_eq_left (by linarith)
        have hm2 : max (3 * t - 2 + 2) 6 = 3 * t - 2 + 2 := max_eq_left (by linarith)
        have hm3 : max (3 * t + 2) 8 = 3 * t + 2 := max_eq_left (by linarith)
        rw [hr, hm1, hm2, hm3]; ring
  have hdom_rt : (toyRouteInstance.routeRTF [0, 1]).Dom = Set.Icc 0 3 := by
    rw [hrt_res, dom_res_eq_set]
  have hrep : RepresentsChain [(0, 8), (2, 8), (3, 11)] (toyRouteInstance.routeRTF [0, 1]) := by
    have htr := representsChain_triple_flat_sloped (x₁ := 2) (x₂ := 3) (y₀ := 8) (y₂ := 11)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨htr.1, htr.2.trans ?_⟩
    rw [hrt_res]
    refine res_eq_res_of_eq rfl fun t ht ↦ ?_
    split_ifs with ht2
    · exact (max_eq_right (by linarith)).symm
    · have ht2' : 2 < t := not_le.1 ht2
      rw [linearInterp_def, max_eq_left (by linarith)]
      dsimp only; ring
  have hfeas : toyRouteInstance.IsFeasibleRoute [0, 1] := by
    rw [RoutingInstance.isFeasibleRoute_iff, RoutingInstance.isFeasiblePath_iff, routeVertices_def]
    refine ⟨by simp, by simp, by simp [toyRouteInstance], by decide,
      by norm_num [toyRouteInstance], ⟨0, ?_⟩⟩
    rw [← routeVertices_def, ← RoutingInstance.routeRTF_def, hdom_rt]; norm_num
  have hnot_mono : ¬ MonotoneOn (evalTotal (toyRouteInstance.routeRDF [0, 1])) (Set.Icc 0 3) := by
    intro hmono
    have h0_rt : (0 : ℝ) ∈ (toyRouteInstance.routeRTF [0, 1]).Dom := hdom_rt ▸ by norm_num
    have h2_rt : (2 : ℝ) ∈ (toyRouteInstance.routeRTF [0, 1]).Dom := hdom_rt ▸ by norm_num
    have hle := hmono (by norm_num : (0 : ℝ) ∈ Set.Icc 0 3) (by norm_num : (2 : ℝ) ∈ Set.Icc 0 3)
      (by norm_num)
    rw [RoutingInstance.routeRDF_def, evalTotal_durationFun h0_rt, evalTotal_durationFun h2_rt,
      hrt_res, evalTotal_res (by norm_num : (0 : ℝ) ∈ Set.Icc 0 3),
      evalTotal_res (by norm_num : (2 : ℝ) ∈ Set.Icc 0 3)] at hle
    norm_num at hle
  obtain ⟨hmin_eq, hdisp_eq, _⟩ :=
    toyRouteInstance.routeMinDuration_and_dispatchTime_of_representsChain hrep
  have hmin6 : chainMinDuration [(0, 8), (2, 8), (3, 11)] = 6 := by
    rw [chainMinDuration_def]; norm_num
  have hdisp2 : chainDispatchTime [(0, 8), (2, 8), (3, 11)] = 2 := by
    rw [chainDispatchTime_def, hmin6]
    norm_num [List.filter]
  exact ⟨hwp, hfeas, hrep, hdom_rt, hnot_mono, hmin_eq.trans hmin6, hdisp_eq.trans hdisp2⟩

end Papers.arxiv_2609_29597
