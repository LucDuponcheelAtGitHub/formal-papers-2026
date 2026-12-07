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

public import Papers.arxiv_2609_29597.CanonicalChains
public import Papers.arxiv_2609_29597.RoutingDefs

/-!
# Composition Closure Under Hypothesis `(H)` and Temporal Taxonomy

Proofs of partial-function composition closure under domain hypothesis `(H)` (Theorem 3.1,
`theorem:closure`), preservation of outer/inner/anchored temporal map subclasses under composition
(Proposition 3.3 part 1, `prop:temporal`), and temporal membership of every DM-TDVRPTW vertex, arc,
path, route, and leaf function along with sequential checker fold validity (Proposition 3.4,
`prop:taxonomy`), for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon,
*KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing Problem with Time
Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- **Closure under `(H)` (Theorem 3.1)**:
  `isNDLCF_comp_of_meetsDomainHyp`, `isNDCPWLF_comp_of_meetsDomainHyp`,
  `comp_eq_emptyPFun_iff_of_meetsDomainHyp`, `domLower_comp_of_meetsDomainHyp`,
  `dom_comp_eq_Icc_and_isGreatest_domUpper_of_meetsDomainHyp`, `meetsDomainHyp_comp_left_iff`.
- **Temporal map subclasses (Proposition 3.3)**:
  `meetsDomainHyp_of_isOuterTemporal_isInnerTemporal`, `isInnerTemporal_comp_of_isOuterTemporal`,
  `isAnchoredTemporal_comp_of_isOuterTemporal`, `isAnchoredTemporal_comp`.
- **DM-TDVRPTW function taxonomy (Proposition 3.4)**:
  `isNDCPWLF_and_isOuterTemporal_vertexRTF_cust`, `isNDCPWLF_and_isOuterTemporal_vertexRTF_dest`,
  `isNDCPWLF_and_isInnerTemporal_vertexRTF_orig`, `isNDLCF_and_isAnchoredTemporal_arcATF`,
  `isNDLCF_and_isAnchoredTemporal_arcRTF`, `isInnerTemporal_pathRTF`,
  `isInnerTemporal_routeRTF_and_routeLeaves`, `meetsDomainHyp_checker_fold_step`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `theorem:closure` (`subsec:taxonomy`, proof in `app:taxonomy-proofs`):
    `isNDLCF_comp_of_meetsDomainHyp`, `isNDCPWLF_comp_of_meetsDomainHyp`,
    `comp_eq_emptyPFun_iff_of_meetsDomainHyp`, `domLower_comp_of_meetsDomainHyp`,
    `dom_comp_eq_Icc_and_isGreatest_domUpper_of_meetsDomainHyp`, `meetsDomainHyp_comp_left_iff`.
  - `prop:temporal` (`subsec:taxonomy`, proof in `app:taxonomy-proofs`):
    `meetsDomainHyp_of_isOuterTemporal_isInnerTemporal`, `isInnerTemporal_comp_of_isOuterTemporal`,
    `isAnchoredTemporal_comp_of_isOuterTemporal`, `isAnchoredTemporal_comp`.
  - `prop:taxonomy` (`subsec:taxonomy`, proof in `app:taxonomy-proofs`):
    `isNDCPWLF_and_isOuterTemporal_vertexRTF_cust`, `isNDCPWLF_and_isOuterTemporal_vertexRTF_dest`,
    `isNDCPWLF_and_isInnerTemporal_vertexRTF_orig`, `isNDLCF_and_isAnchoredTemporal_arcATF`,
    `isNDLCF_and_isAnchoredTemporal_arcRTF`, `isInnerTemporal_pathRTF`,
    `isInnerTemporal_routeRTF_and_routeLeaves`, `meetsDomainHyp_checker_fold_step`.

## Formalization Notes

None.
-/

public section

open Filter Set

namespace Papers.arxiv_2609_29597

private lemma IsLCPWL.left_continuous {h : ℝ →. ℝ} (hh : IsLCPWL h) (hne : h.Dom.Nonempty)
    {t : ℝ} (ht : t ∈ Set.Ioc (domLower h) (domUpper h)) :
    ContinuousWithinAt (evalTotal h) (Set.Iio t) t := by
  rcases hh with hdom | ⟨a, u, hau, hdom, hleft, _⟩
  · exact False.elim (hne.ne_empty hdom)
  · rw [domLower_of_dom_eq_Icc hau hdom, domUpper_of_dom_eq_Icc hau hdom] at ht
    exact hleft t ht

private lemma comp_dom_eq_Icc_of_meetsDomainHyp {f g : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hH : MeetsDomainHyp f g)
    (hne_f : f.Dom.Nonempty) (hne_g : g.Dom.Nonempty) :
    (f.comp g).Dom = ∅ ∨
      ∃ u' ∈ Set.Icc (domLower g) (domUpper g),
        (f.comp g).Dom = Set.Icc (domLower g) u' := by
  obtain ⟨hf_dom, _⟩ := hf.isLCPWL.dom_eq_Icc_of_nonempty hne_f
  obtain ⟨hg_dom, hg_au⟩ := hg.isLCPWL.dom_eq_Icc_of_nonempty hne_g
  have hmem_dom : ∀ t, t ∈ (f.comp g).Dom ↔
      t ∈ Set.Icc (domLower g) (domUpper g) ∧ evalTotal g t ≤ domUpper f := by
    intro t; rw [dom_comp_eq, hg_dom, hf_dom]
    exact ⟨fun ⟨ht, hgt⟩ ↦ ⟨ht, hgt.2⟩, fun ⟨ht, hle⟩ ↦ ⟨ht,
      ⟨(hH hne_f hne_g).trans (hg.monotoneOn (hg_dom ▸ ⟨le_rfl, hg_au⟩) (hg_dom ▸ ht) ht.1), hle⟩⟩⟩
  by_cases hne_comp : (f.comp g).Dom.Nonempty
  · right
    obtain ⟨t₀, ht₀⟩ := hne_comp; have hle₀ := (hmem_dom t₀).1 ht₀
    have hlower_mem : domLower g ∈ (f.comp g).Dom :=
      (hmem_dom _).2 ⟨⟨le_rfl, hg_au⟩,
        (hg.monotoneOn (hg_dom ▸ ⟨le_rfl, hg_au⟩) (hg_dom ▸ hle₀.1) hle₀.1.1).trans hle₀.2⟩
    let S := (f.comp g).Dom
    have hS_bdd : BddAbove S := ⟨domUpper g, fun t ht ↦ ((hmem_dom t).1 ht).1.2⟩
    let u' := sSup S
    have hu'_le : u' ≤ domUpper g := csSup_le ⟨t₀, ht₀⟩ fun t ht ↦ ((hmem_dom t).1 ht).1.2
    have hu'_ge : domLower g ≤ u' := le_csSup hS_bdd hlower_mem
    have hu'_Icc : u' ∈ Set.Icc (domLower g) (domUpper g) := ⟨hu'_ge, hu'_le⟩
    have hu'_mem : u' ∈ S := by
      by_cases hmem : u' ∈ S
      · exact hmem
      · refine (hmem_dom u').2 ⟨hu'_Icc, ?_⟩
        rcases eq_or_lt_of_le hu'_ge with h_eq | hlt_low
        · exact False.elim (hmem (h_eq ▸ hlower_mem))
        · have hg_left := hg.isLCPWL.left_continuous hne_g ⟨hlt_low, hu'_le⟩
          refine le_of_tendsto hg_left ?_
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Ioo_mem_nhds hlt_low (lt_add_one u')] with t ht hlt_u
          obtain ⟨t₂, ht₂S, ht₂_gt⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ hlt_u
          have ht_Icc : t ∈ Set.Icc (domLower g) (domUpper g) := ⟨ht.1.le, hlt_u.le.trans hu'_le⟩
          exact (hg.monotoneOn (hg_dom ▸ ht_Icc) (hg_dom ▸ ((hmem_dom t₂).1 ht₂S).1)
            ht₂_gt.le).trans ((hmem_dom t₂).1 ht₂S).2
    refine ⟨u', hu'_Icc, ?_⟩
    ext t; constructor
    · intro ht; exact ⟨((hmem_dom t).1 ht).1.1, le_csSup hS_bdd ht⟩
    · intro ht
      exact (hmem_dom t).2 ⟨⟨ht.1, ht.2.trans hu'_le⟩,
        (hg.monotoneOn (hg_dom ▸ ⟨ht.1, ht.2.trans hu'_le⟩) (hg_dom ▸ hu'_Icc) ht.2).trans
          ((hmem_dom u').1 hu'_mem).2⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 hne_comp)

private lemma affine_piecewise_comp_subdivision {f g : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hne_f : f.Dom.Nonempty) (hne_g : g.Dom.Nonempty)
    {u' : ℝ} (hu'_Icc : u' ∈ Set.Icc (domLower g) (domUpper g))
    (hdom_comp : (f.comp g).Dom = Set.Icc (domLower g) u')
    (hlt : domLower g < u') :
    ∃ (M : ℕ) (r : Fin (M + 1) → ℝ), Order.IsStrictIntervalSubdivision r (domLower g) u' ∧
      ∀ j : Fin M, ∃ c d : ℝ, ∀ t ∈ Set.Ioo (r j.castSucc) (r j.succ),
        evalTotal (f.comp g) t = c * t + d := by
  classical
  obtain ⟨Nf, sf, hsf, hcf⟩ := hf.isLCPWL.exists_subdivision_Ioc hne_f
  obtain ⟨Ng, sg, hsg, hcg⟩ := hg.isLCPWL.exists_subdivision_Ioc hne_g
  let Pts : Finset ℝ :=
    ({domLower g, u'} ∪
      (Finset.univ.image sg) ∪
      Finset.biUnion (Finset.univ : Finset (Fin Ng)) (fun k ↦
        let c := (hcg k).choose
        let d := (hcg k).choose_spec.choose
        if c = 0 then ∅
        else Finset.univ.image (fun j : Fin (Nf + 1) ↦ (sf j - d) / c))).filter
      (fun t ↦ domLower g ≤ t ∧ t ≤ u')
  have hlow_mem : domLower g ∈ Pts := by simp [Pts, hlt.le]
  have hu'_mem : u' ∈ Pts := by simp [Pts, hlt.le]
  have hcard_ge : 2 ≤ Pts.card :=
    Finset.one_lt_card.2 ⟨domLower g, hlow_mem, u', hu'_mem, hlt.ne⟩
  let M : ℕ := Pts.card - 1
  have hcard : Pts.card = M + 1 := by omega
  let r : Fin (M + 1) → ℝ := Pts.orderEmbOfFin hcard
  have hr_mono : StrictMono r := (Pts.orderEmbOfFin hcard).strictMono
  have hr_mem : ∀ i, r i ∈ Pts := fun i ↦ Pts.orderEmbOfFin_mem hcard i
  have hr_bounds : ∀ i, domLower g ≤ r i ∧ r i ≤ u' := fun i ↦ (Finset.mem_filter.1 (hr_mem i)).2
  have hr0 : r 0 = domLower g := by
    refine le_antisymm ?_ (hr_bounds 0).1
    obtain ⟨i, hi⟩ := (Pts.range_orderEmbOfFin hcard ▸ hlow_mem : domLower g ∈ Set.range r)
    exact hi ▸ hr_mono.monotone (Fin.zero_le i)
  have hrlast : r (Fin.last M) = u' := by
    refine le_antisymm (hr_bounds (Fin.last M)).2 ?_
    obtain ⟨i, hi⟩ := (Pts.range_orderEmbOfFin hcard ▸ hu'_mem : u' ∈ Set.range r)
    exact hi ▸ hr_mono.monotone (Fin.le_last i)
  have hr_sub : Order.IsStrictIntervalSubdivision r (domLower g) u' :=
    Order.isStrictIntervalSubdivision_iff.2 ⟨hr_mono, hr0, hrlast⟩
  refine ⟨M, r, hr_sub, fun m ↦ ?_⟩
  let mid := (r m.castSucc + r m.succ) / 2
  have hrm_lt : r m.castSucc < r m.succ := hr_sub.apply_castSucc_lt_succ m
  have hmid_lo : r m.castSucc < mid := by dsimp only [mid]; linarith
  have hmid_hi : mid < r m.succ := by dsimp only [mid]; linarith
  have hmid_Ioc : mid ∈ Set.Ioc (domLower g) (domUpper g) :=
    ⟨(hr_bounds m.castSucc).1.trans_lt hmid_lo,
      hmid_hi.le.trans ((hr_bounds m.succ).2.trans hu'_Icc.2)⟩
  obtain ⟨k, hmid_k, _⟩ := hsg.isIntervalSubdivision.existsUnique_mem_Ioc hmid_Ioc
  have hcell_sub : Set.Ioo (r m.castSucc) (r m.succ) ⊆ Set.Ioc (sg k.castSucc) (sg k.succ) := by
    have hlo : sg k.castSucc ≤ r m.castSucc := by
      by_contra hlt_k; have hgt : r m.castSucc < sg k.castSucc := not_le.1 hlt_k
      have hsg_mem : sg k.castSucc ∈ Pts := Finset.mem_filter.2 ⟨Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        ⟨(hr_bounds m.castSucc).1.trans hgt.le,
          hmid_k.1.le.trans (hmid_hi.le.trans (hr_bounds m.succ).2)⟩⟩
      obtain ⟨i, hi⟩ := (Pts.range_orderEmbOfFin hcard ▸ hsg_mem : sg k.castSucc ∈ Set.range r)
      have hi' : r i = sg k.castSucc := hi
      have hi_le : m.succ ≤ i := hr_mono.lt_iff_lt.1 (hi' ▸ hgt)
      have hle_succ : r m.succ ≤ sg k.castSucc := hi' ▸ hr_mono.monotone hi_le
      linarith [hmid_k.1]
    have hhi : r m.succ ≤ sg k.succ := by
      by_contra hlt_k; have hgt : sg k.succ < r m.succ := not_le.1 hlt_k
      have hsg_mem : sg k.succ ∈ Pts := Finset.mem_filter.2 ⟨Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        ⟨(hr_bounds m.castSucc).1.trans (hmid_lo.le.trans hmid_k.2),
          hgt.le.trans (hr_bounds m.succ).2⟩⟩
      obtain ⟨i, hi⟩ := (Pts.range_orderEmbOfFin hcard ▸ hsg_mem : sg k.succ ∈ Set.range r)
      have hi' : r i = sg k.succ := hi
      have hi_le : i ≤ m.castSucc := Fin.le_castSucc_iff.2 (hr_mono.lt_iff_lt.1 (hi' ▸ hgt))
      have hle_cast : sg k.succ ≤ r m.castSucc := hi' ▸ hr_mono.monotone hi_le
      linarith [hmid_k.2]
    exact fun x hx ↦ ⟨hlo.trans_lt hx.1, hx.2.le.trans hhi⟩
  let ck := (hcg k).choose; let dk := (hcg k).choose_spec.choose
  have hgk_eq : ∀ t ∈ Set.Ioc (sg k.castSucc) (sg k.succ), evalTotal g t = ck * t + dk :=
    (hcg k).choose_spec.choose_spec.1
  by_cases hck : ck = 0
  · refine ⟨0, evalTotal f dk, fun t ht ↦ ?_⟩
    have ht_dom : t ∈ (f.comp g).Dom :=
      hdom_comp ▸ ⟨(hr_bounds m.castSucc).1.trans ht.1.le, ht.2.le.trans (hr_bounds m.succ).2⟩
    rw [evalTotal_comp ht_dom, hgk_eq t (hcell_sub ht), hck]; simp
  · have hck_pos : 0 < ck := by
      refine lt_of_le_of_ne ?_ (Ne.symm hck)
      have hx₁ : (sg k.castSucc + sg k.succ) / 2 ∈ Set.Ioc (sg k.castSucc) (sg k.succ) :=
        ⟨by linarith [hsg.apply_castSucc_lt_succ k], by linarith [hsg.apply_castSucc_lt_succ k]⟩
      have hx₂ : sg k.succ ∈ Set.Ioc (sg k.castSucc) (sg k.succ) :=
        ⟨hsg.apply_castSucc_lt_succ k, le_rfl⟩
      have hm_le := hg.monotoneOn
        ((hg.isLCPWL.dom_eq_Icc_of_nonempty hne_g).1 ▸
          ⟨(hsg.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hx₁.1.le,
            hx₁.2.trans (hsg.isIntervalSubdivision.mem_Icc k.succ).2⟩)
        ((hg.isLCPWL.dom_eq_Icc_of_nonempty hne_g).1 ▸ hsg.isIntervalSubdivision.mem_Icc k.succ)
        hx₁.2
      rw [hgk_eq _ hx₁, hgk_eq _ hx₂] at hm_le
      exact nonneg_of_mul_nonneg_left (by linarith)
        (by linarith [hsg.apply_castSucc_lt_succ k] :
          0 < sg k.succ - (sg k.castSucc + sg k.succ) / 2)
    have hmid_dom : mid ∈ (f.comp g).Dom :=
      hdom_comp ▸ ⟨(hr_bounds m.castSucc).1.trans hmid_lo.le, hmid_hi.le.trans (hr_bounds m.succ).2⟩
    have hmid_Icc := (hf.isLCPWL.dom_eq_Icc_of_nonempty hne_f).1 ▸ (dom_comp_eq _ _ ▸ hmid_dom).2
    rcases eq_or_lt_of_le hmid_Icc.1 with heq_low | hlt_low
    · exfalso
      have hpre_Ioo : (r m.castSucc + mid) / 2 ∈ Set.Ioo (r m.castSucc) (r m.succ) :=
        ⟨by linarith, by linarith⟩
      have hpre_dom : (r m.castSucc + mid) / 2 ∈ (f.comp g).Dom :=
        hdom_comp ▸ ⟨(hr_bounds m.castSucc).1.trans hpre_Ioo.1.le,
          hpre_Ioo.2.le.trans (hr_bounds m.succ).2⟩
      have hpre_f : domLower f ≤ evalTotal g ((r m.castSucc + mid) / 2) :=
        ((hf.isLCPWL.dom_eq_Icc_of_nonempty hne_f).1 ▸ (dom_comp_eq _ _ ▸ hpre_dom).2).1
      have h1 := hgk_eq _ (hcell_sub hpre_Ioo)
      have h2 := hgk_eq mid hmid_k
      nlinarith
    · obtain ⟨l, hl, _⟩ := hsf.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hlt_low, hmid_Icc.2⟩
      have hpre_lo : (sf l.castSucc - dk) / ck ≤ r m.castSucc := by
        by_contra hlt_lo; have hgt_lo : r m.castSucc < (sf l.castSucc - dk) / ck := not_le.1 hlt_lo
        have hlt_mid : (sf l.castSucc - dk) / ck < mid := by
          have := hl.1; rw [hgk_eq mid hmid_k] at this; exact (div_lt_iff₀ hck_pos).2 (by linarith)
        have hpre_mem : (sf l.castSucc - dk) / ck ∈ Pts := by
          refine Finset.mem_filter.2 ⟨Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, ?_⟩), ?_⟩
          · dsimp only; rw [ite_eq_right_iff.2 fun hc ↦ absurd hc hck]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ l.castSucc)
          · exact ⟨(hr_bounds m.castSucc).1.trans hgt_lo.le,
              hlt_mid.le.trans (hmid_hi.le.trans (hr_bounds m.succ).2)⟩
        obtain ⟨i, hi⟩ := (Pts.range_orderEmbOfFin hcard ▸ hpre_mem :
          (sf l.castSucc - dk) / ck ∈ Set.range r)
        have hi' : r i = (sf l.castSucc - dk) / ck := hi
        have hi_le : m.succ ≤ i := hr_mono.lt_iff_lt.1 (hi' ▸ hgt_lo)
        have hle_succ : r m.succ ≤ (sf l.castSucc - dk) / ck := hi' ▸ hr_mono.monotone hi_le
        linarith
      have hpre_hi : r m.succ ≤ (sf l.succ - dk) / ck := by
        by_contra hlt_hi; have hgt_hi : (sf l.succ - dk) / ck < r m.succ := not_le.1 hlt_hi
        have hgt_mid : mid < (sf l.succ - dk) / ck := by
          have hmid_lt_sf : ck * mid + dk < sf l.succ := by
            have := hl.2; rw [hgk_eq mid hmid_k] at this
            by_contra hge
            have heq : ck * mid + dk = sf l.succ := le_antisymm this (not_lt.1 hge)
            have heq' : (sf l.succ - dk) / ck = mid := by field_simp [hck]; linarith
            have hmem_sf : mid ∈ Pts := Finset.mem_filter.2
              ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, by
                dsimp only; rw [ite_eq_right_iff.2 fun hc ↦ absurd hc hck, ← heq']
                exact Finset.mem_image_of_mem _ (Finset.mem_univ l.succ)⟩),
                ⟨(hr_bounds m.castSucc).1.trans hmid_lo.le,
                  hmid_hi.le.trans (hr_bounds m.succ).2⟩⟩
            obtain ⟨i, hi⟩ := (Pts.range_orderEmbOfFin hcard ▸ hmem_sf : mid ∈ Set.range r)
            have hi' : r i = mid := hi
            have hi_gt : m.castSucc < i := hr_mono.lt_iff_lt.1 (hi' ▸ hmid_lo)
            have hi_lt : i < m.succ := hr_mono.lt_iff_lt.1 (hi' ▸ hmid_hi)
            have : m.succ ≤ i := hi_gt
            omega
          exact (lt_div_iff₀ hck_pos).2 (by linarith)
        have hpre_mem : (sf l.succ - dk) / ck ∈ Pts := by
          refine Finset.mem_filter.2 ⟨Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, ?_⟩), ?_⟩
          · dsimp only; rw [ite_eq_right_iff.2 fun hc ↦ absurd hc hck]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ l.succ)
          · exact ⟨(hr_bounds m.castSucc).1.trans (hmid_lo.le.trans hgt_mid.le),
              hgt_hi.le.trans (hr_bounds m.succ).2⟩
        obtain ⟨i, hi⟩ := (Pts.range_orderEmbOfFin hcard ▸ hpre_mem :
          (sf l.succ - dk) / ck ∈ Set.range r)
        have hi' : r i = (sf l.succ - dk) / ck := hi
        have hi_le : i ≤ m.castSucc := Fin.le_castSucc_iff.2 (hr_mono.lt_iff_lt.1 (hi' ▸ hgt_hi))
        have hle_cast : (sf l.succ - dk) / ck ≤ r m.castSucc := hi' ▸ hr_mono.monotone hi_le
        linarith
      obtain ⟨cf, df, hcf_eq, _, _⟩ := hcf l
      refine ⟨cf * ck, cf * dk + df, fun t ht ↦ ?_⟩
      have ht_dom : t ∈ (f.comp g).Dom :=
        hdom_comp ▸ ⟨(hr_bounds m.castSucc).1.trans ht.1.le, ht.2.le.trans (hr_bounds m.succ).2⟩
      have hgt_Ioc : evalTotal g t ∈ Set.Ioc (sf l.castSucc) (sf l.succ) := by
        rw [hgk_eq t (hcell_sub ht)]
        have h1 : sf l.castSucc < ck * t + dk := by
          have := (div_lt_iff₀ hck_pos).1 (hpre_lo.trans_lt ht.1); linarith
        have h2 : ck * t + dk ≤ sf l.succ := by
          have := (le_div_iff₀ hck_pos).1 (ht.2.le.trans hpre_hi); linarith
        exact ⟨h1, h2⟩
      rw [evalTotal_comp ht_dom, hcf_eq _ hgt_Ioc, hgk_eq t (hcell_sub ht)]; ring

private lemma isNDLCF_comp_of_nonempty {f g : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hH : MeetsDomainHyp f g)
    (hne_f : f.Dom.Nonempty) (hne_g : g.Dom.Nonempty)
    (hne_comp : (f.comp g).Dom.Nonempty) :
    IsNDLCF (f.comp g) := by
  obtain h_empty | ⟨u', hu'_Icc, hdom_comp⟩ :=
    comp_dom_eq_Icc_of_meetsDomainHyp hf hg hH hne_f hne_g
  · exact False.elim (hne_comp.ne_empty h_empty)
  obtain ⟨hf_dom, _⟩ := hf.isLCPWL.dom_eq_Icc_of_nonempty hne_f
  obtain ⟨hg_dom, _⟩ := hg.isLCPWL.dom_eq_Icc_of_nonempty hne_g
  have hmono : MonotoneOn (evalTotal (f.comp g)) (f.comp g).Dom := by
    intro x hx y hy hxy
    rw [evalTotal_comp hx, evalTotal_comp hy]
    exact hf.monotoneOn (dom_comp_eq _ _ ▸ hx).2 (dom_comp_eq _ _ ▸ hy).2
      (hg.monotoneOn (dom_comp_eq _ _ ▸ hx).1 (dom_comp_eq _ _ ▸ hy).1 hxy)
  have hleft : ∀ t ∈ Set.Ioc (domLower g) u',
      ContinuousWithinAt (evalTotal (f.comp g)) (Set.Iio t) t := by
    intro t ht
    have ht_dom : t ∈ (f.comp g).Dom := hdom_comp ▸ ⟨ht.1.le, ht.2⟩
    have ht_g_Ioc : t ∈ Set.Ioc (domLower g) (domUpper g) := ⟨ht.1, ht.2.trans hu'_Icc.2⟩
    have hg_left := hg.isLCPWL.left_continuous hne_g ht_g_Ioc
    have hgt_Icc : evalTotal g t ∈ Set.Icc (domLower f) (domUpper f) :=
      hf_dom ▸ (dom_comp_eq _ _ ▸ ht_dom).2
    have hev : evalTotal (f.comp g) =ᶠ[nhdsWithin t (Set.Iio t)]
        (fun x ↦ evalTotal f (evalTotal g x)) := by
      filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
      exact evalTotal_comp (hdom_comp ▸ ⟨hx.1.le, hx.2.le.trans ht.2⟩)
    rw [ContinuousWithinAt, evalTotal_comp ht_dom]
    refine (tendsto_congr' hev).2 ?_
    rcases eq_or_lt_of_le hgt_Icc.1 with heq | hlt
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
      have hx_dom : x ∈ (f.comp g).Dom := hdom_comp ▸ ⟨hx.1.le, hx.2.le.trans ht.2⟩
      have hgx_ge : domLower f ≤ evalTotal g x :=
        (hf_dom ▸ (dom_comp_eq _ _ ▸ hx_dom).2).1
      have hgx_le : evalTotal g x ≤ domLower f := by
        rw [heq]
        exact hg.monotoneOn (hg_dom ▸ ⟨hx.1.le, hx.2.le.trans ht_g_Ioc.2⟩)
          (hg_dom ▸ Set.Ioc_subset_Icc_self ht_g_Ioc) hx.2.le
      rw [le_antisymm hgx_le hgx_ge, heq]
    · have hf_left : ContinuousWithinAt (evalTotal f) (Set.Iic (evalTotal g t)) (evalTotal g t) :=
        continuousWithinAt_Iio_iff_Iic.1 (hf.isLCPWL.left_continuous hne_f ⟨hlt, hgt_Icc.2⟩)
      refine hf_left.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hg_left, ?_⟩)
      filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
      exact hg.monotoneOn (hg_dom ▸ ⟨hx.1.le, hx.2.le.trans ht_g_Ioc.2⟩)
        (hg_dom ▸ Set.Ioc_subset_Icc_self ht_g_Ioc) hx.2.le
  refine ⟨Or.inr ⟨domLower g, u', hu'_Icc.1, hdom_comp, hleft, ?_⟩, hmono⟩
  rcases eq_or_lt_of_le hu'_Icc.1 with h_eq | hlt
  · rw [← h_eq]
    refine ⟨0, fun _ ↦ domLower g,
      Order.isStrictIntervalSubdivision_iff.2 ⟨fun i j hij ↦ False.elim (by omega), rfl, rfl⟩,
      fun j ↦ Fin.elim0 j⟩
  · obtain ⟨M, r, hr_sub, hcr⟩ :=
      affine_piecewise_comp_subdivision hf hg hne_f hne_g hu'_Icc hdom_comp hlt
    exact ⟨M, r, hr_sub, hcr⟩

/-- Under domain hypothesis `(H)` (`MeetsDomainHyp f g`), the composition `f.comp g` of two
`IsNDLCF` partial functions is again `IsNDLCF`. -/
theorem isNDLCF_comp_of_meetsDomainHyp {f g : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hH : MeetsDomainHyp f g) :
    IsNDLCF (f.comp g) := by
  by_cases hne_f : f.Dom.Nonempty
  · by_cases hne_g : g.Dom.Nonempty
    · by_cases hne_comp : (f.comp g).Dom.Nonempty
      · exact isNDLCF_comp_of_nonempty hf hg hH hne_f hne_g hne_comp
      · exact (eq_emptyPFun_iff_dom_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne_comp)) ▸
          isNDLCF_emptyPFun
    · have hg_e : g = emptyPFun :=
        eq_emptyPFun_iff_dom_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne_g)
      subst hg_e; simp
  · have hf_e : f = emptyPFun :=
      eq_emptyPFun_iff_dom_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne_f)
    subst hf_e; simp

/-- Under domain hypothesis `(H)` (`MeetsDomainHyp f g`), the composition `f.comp g` of two
continuous `IsNDCPWLF` partial functions is again `IsNDCPWLF`. -/
theorem isNDCPWLF_comp_of_meetsDomainHyp {f g : ℝ →. ℝ}
    (hf : IsNDCPWLF f) (hg : IsNDCPWLF g) (hH : MeetsDomainHyp f g) :
    IsNDCPWLF (f.comp g) := by
  refine ⟨isNDLCF_comp_of_meetsDomainHyp hf.isNDLCF hg.isNDLCF hH, fun t ht ↦ ?_⟩
  have heq : Set.EqOn (evalTotal (f.comp g)) (fun x ↦ evalTotal f (evalTotal g x))
      (f.comp g).Dom := fun x hx ↦ evalTotal_comp hx
  refine ContinuousWithinAt.congr ?_ heq (evalTotal_comp ht)
  exact (hf.continuousOn _ (dom_comp_eq _ _ ▸ ht).2).comp
    ((hg.continuousOn _ (dom_comp_eq _ _ ▸ ht).1).mono
      (fun x hx ↦ (dom_comp_eq _ _ ▸ hx).1))
    (fun x hx ↦ (dom_comp_eq _ _ ▸ hx).2)

/-- Under domain hypothesis `(H)` (`MeetsDomainHyp f g`) for non-empty `f, g`, `f.comp g` is empty
if and only if `domUpper f < evalTotal g (domLower g)`. -/
theorem comp_eq_emptyPFun_iff_of_meetsDomainHyp {f g : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hH : MeetsDomainHyp f g)
    (hne_f : f.Dom.Nonempty) (hne_g : g.Dom.Nonempty) :
    f.comp g = emptyPFun ↔ domUpper f < evalTotal g (domLower g) := by
  obtain ⟨hf_dom, _⟩ := hf.isLCPWL.dom_eq_Icc_of_nonempty hne_f
  obtain ⟨hg_dom, hg_au⟩ := hg.isLCPWL.dom_eq_Icc_of_nonempty hne_g
  rw [eq_emptyPFun_iff_dom_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  constructor
  · intro hne_not; by_contra hle
    exact hne_not ⟨domLower g, dom_comp_eq _ _ ▸ ⟨hg_dom ▸ ⟨le_rfl, hg_au⟩,
      hf_dom ▸ ⟨hH hne_f hne_g, not_lt.1 hle⟩⟩⟩
  · rintro hlt ⟨t, ht⟩
    rw [dom_comp_eq, hg_dom, hf_dom] at ht
    have hle := hg.monotoneOn (hg_dom ▸ ⟨le_rfl, hg_au⟩) (hg_dom ▸ ht.1) ht.1.1
    linarith [ht.2.2]

/-- Under domain hypothesis `(H)` (`MeetsDomainHyp f g`), whenever `f.comp g ≠ emptyPFun`,
`domLower (f.comp g) = domLower g`. -/
theorem domLower_comp_of_meetsDomainHyp {f g : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hH : MeetsDomainHyp f g)
    (hne_comp : (f.comp g).Dom.Nonempty) :
    domLower (f.comp g) = domLower g := by
  have hne_f : f.Dom.Nonempty := by
    obtain ⟨t, ht⟩ := hne_comp; exact ⟨evalTotal g t, (dom_comp_eq _ _ ▸ ht).2⟩
  have hne_g : g.Dom.Nonempty := by
    obtain ⟨t, ht⟩ := hne_comp; exact ⟨t, (dom_comp_eq _ _ ▸ ht).1⟩
  obtain h_empty | ⟨u', _, hdom_comp⟩ :=
    comp_dom_eq_Icc_of_meetsDomainHyp hf hg hH hne_f hne_g
  · exact False.elim (hne_comp.ne_empty h_empty)
  · obtain ⟨t, ht⟩ := hne_comp; rw [hdom_comp] at ht
    rw [domLower_def, hdom_comp, csInf_Icc (ht.1.trans ht.2)]

/-! ### 4. Preservation of Temporal Subclasses Under Composition -/

/-- Every pair `(f, g)` with `IsOuterTemporal a f` and `IsInnerTemporal a g` satisfies domain
hypothesis `MeetsDomainHyp f g`. -/
theorem meetsDomainHyp_of_isOuterTemporal_isInnerTemporal {a : ℝ} {f g : ℝ →. ℝ}
    (hf : IsOuterTemporal a f) (hg : IsInnerTemporal a g) :
    MeetsDomainHyp f g := by
  intro hne_f hne_g
  obtain ⟨hdom, hau⟩ := hg.1.isLCPWL.dom_eq_Icc_of_nonempty hne_g
  exact (hf.2.1 hne_f).trans
    ((hg.2.1 hne_g).trans (hg.2.2 (domLower g) (hdom ▸ ⟨le_rfl, hau⟩)))

/-- If `f` is `IsOuterTemporal a f` and `g` is `IsInnerTemporal a g`, then `f.comp g` satisfies
`IsInnerTemporal a (f.comp g)`. -/
theorem isInnerTemporal_comp_of_isOuterTemporal {a : ℝ} {f g : ℝ →. ℝ}
    (hf : IsOuterTemporal a f) (hg : IsInnerTemporal a g) :
    IsInnerTemporal a (f.comp g) := by
  have hH := meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hf hg
  refine ⟨isNDLCF_comp_of_meetsDomainHyp hf.1 hg.1 hH, fun hne_comp ↦ ?_, fun t ht ↦ ?_⟩
  · rw [domLower_comp_of_meetsDomainHyp hf.1 hg.1 hH hne_comp]
    obtain ⟨t, ht⟩ := hne_comp
    exact hg.2.1 ⟨t, (dom_comp_eq _ _ ▸ ht).1⟩
  · rw [evalTotal_comp ht]
    exact (hg.2.2 t (dom_comp_eq _ _ ▸ ht).1).trans (hf.2.2 _ (dom_comp_eq _ _ ▸ ht).2)

/-- If `f` is `IsOuterTemporal a f` and `g` is `IsAnchoredTemporal a g`, then `f.comp g`
satisfies `IsAnchoredTemporal a (f.comp g)`. -/
theorem isAnchoredTemporal_comp_of_isOuterTemporal {a : ℝ} {f g : ℝ →. ℝ}
    (hf : IsOuterTemporal a f) (hg : IsAnchoredTemporal a g) :
    IsAnchoredTemporal a (f.comp g) := by
  have hH := meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hf hg.2
  have hind := isInnerTemporal_comp_of_isOuterTemporal hf hg.2
  refine ⟨⟨hind.1, fun hne_comp ↦ ?_, hind.2.2⟩, hind⟩
  rw [domLower_comp_of_meetsDomainHyp hf.1 hg.2.1 hH hne_comp]
  obtain ⟨t, ht⟩ := hne_comp
  exact hg.1.2.1 ⟨t, (dom_comp_eq _ _ ▸ ht).1⟩

/-- If `f` is `IsAnchoredTemporal a f` and `g` is `IsAnchoredTemporal a g`, then `f.comp g`
satisfies `IsAnchoredTemporal a (f.comp g)`. -/
theorem isAnchoredTemporal_comp {a : ℝ} {f g : ℝ →. ℝ}
    (hf : IsAnchoredTemporal a f) (hg : IsAnchoredTemporal a g) :
    IsAnchoredTemporal a (f.comp g) :=
  isAnchoredTemporal_comp_of_isOuterTemporal hf.1 hg

/-! ### 5. DM-TDVRPTW Function Taxonomy -/

/-- Every customer vertex ready-time function `I.vertexRTF (.cust c)` of a well-posed instance
belongs to `IsNDCPWLF` and `IsOuterTemporal I.arcLower`. -/
theorem isNDCPWLF_and_isOuterTemporal_vertexRTF_cust {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) (c : C) :
    IsNDCPWLF (I.vertexRTF (.cust c)) ∧ IsOuterTemporal I.arcLower (I.vertexRTF (.cust c)) := by
  have harc_nonneg : 0 ≤ I.arcLower := hI.2.1
  have hc := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.cust c)
  have hserv : 0 ≤ I.service (.cust c) := (hI.2.2.2.2.2.2.2.2.1 (.cust c)).2
  have hdom_v : (I.vertexRTF (.cust c)).Dom = Set.Icc 0 (I.latest (.cust c)) :=
    I.dom_vertexRTF_cust c
  have h0_le : 0 ≤ I.latest (.cust c) := hc.1.trans hc.2.1
  have hcont : Continuous (fun t ↦ max t (I.earliest (.cust c)) + I.service (.cust c)) :=
    (continuous_id.max continuous_const).add continuous_const
  have hmono : MonotoneOn (evalTotal (I.vertexRTF (.cust c))) (I.vertexRTF (.cust c)).Dom := by
    intro x hx y hy hxy
    rw [I.evalTotal_vertexRTF_cust c (hdom_v ▸ hx), I.evalTotal_vertexRTF_cust c (hdom_v ▸ hy)]
    exact add_le_add_left (max_le_max_right _ hxy) _
  have hsub : ∃ (n : ℕ) (s : Fin (n + 1) → ℝ),
      Order.IsStrictIntervalSubdivision s 0 (I.latest (.cust c)) ∧
      ∀ k : Fin n, ∃ a b : ℝ, ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ),
        evalTotal (I.vertexRTF (.cust c)) t = a * t + b := by
    by_cases h0_eq : 0 = I.latest (.cust c)
    · refine ⟨0, fun _ ↦ 0, Order.isStrictIntervalSubdivision_iff.2
        ⟨fun i j hij ↦ False.elim (by omega), rfl, h0_eq⟩, fun k ↦ Fin.elim0 k⟩
    · have h0_lt : 0 < I.latest (.cust c) := lt_of_le_of_ne h0_le h0_eq
      by_cases he : I.earliest (.cust c) = 0
      · refine ⟨1, ![0, I.latest (.cust c)], Order.isStrictIntervalSubdivision_iff.2
          ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl⟩,
          fun k ↦ ⟨1, I.service (.cust c), fun t ht ↦ ?_⟩⟩
        fin_cases k; change t ∈ Set.Ioo (0 : ℝ) (I.latest (.cust c)) at ht
        rw [I.evalTotal_vertexRTF_cust c ⟨ht.1.le, ht.2.le⟩, he, max_eq_left ht.1.le]; ring
      · by_cases hel : I.earliest (.cust c) = I.latest (.cust c)
        · refine ⟨1, ![0, I.latest (.cust c)], Order.isStrictIntervalSubdivision_iff.2
            ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl⟩,
            fun k ↦ ⟨0, I.earliest (.cust c) + I.service (.cust c), fun t ht ↦ ?_⟩⟩
          fin_cases k; change t ∈ Set.Ioo (0 : ℝ) (I.latest (.cust c)) at ht
          rw [I.evalTotal_vertexRTF_cust c ⟨ht.1.le, ht.2.le⟩,
            max_eq_right (hel ▸ ht.2.le), zero_mul, zero_add]
        · have he_pos : 0 < I.earliest (.cust c) := lt_of_le_of_ne hc.1 (Ne.symm he)
          have he_lt : I.earliest (.cust c) < I.latest (.cust c) := lt_of_le_of_ne hc.2.1 hel
          refine ⟨2, ![0, I.earliest (.cust c), I.latest (.cust c)],
            Order.isStrictIntervalSubdivision_iff.2
              ⟨fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl⟩,
            fun k ↦ ?_⟩
          fin_cases k
          · refine ⟨0, I.earliest (.cust c) + I.service (.cust c), fun t ht ↦ ?_⟩
            change t ∈ Set.Ioo (0 : ℝ) (I.earliest (.cust c)) at ht
            rw [I.evalTotal_vertexRTF_cust c ⟨ht.1.le, ht.2.le.trans hc.2.1⟩,
              max_eq_right ht.2.le, zero_mul, zero_add]
          · refine ⟨1, I.service (.cust c), fun t ht ↦ ?_⟩
            change t ∈ Set.Ioo (I.earliest (.cust c)) (I.latest (.cust c)) at ht
            rw [I.evalTotal_vertexRTF_cust c ⟨hc.1.trans ht.1.le, ht.2.le⟩,
              max_eq_left ht.1.le, one_mul]
  have hlcpwl : IsLCPWL (I.vertexRTF (.cust c)) :=
    Or.inr ⟨0, I.latest (.cust c), h0_le, hdom_v, fun t ht ↦ by
      rw [ContinuousWithinAt, I.evalTotal_vertexRTF_cust c (Set.Ioc_subset_Icc_self ht)]
      exact (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
        nhdsWithin t (Set.Iio t) ≤ nhds t)).congr' (by
        filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
        exact (I.evalTotal_vertexRTF_cust c ⟨hx.1.le, hx.2.le.trans ht.2⟩).symm), hsub⟩
  have hndcpwlf : IsNDCPWLF (I.vertexRTF (.cust c)) :=
    ⟨⟨hlcpwl, hmono⟩, hcont.continuousOn.congr fun t ht ↦
      I.evalTotal_vertexRTF_cust c (hdom_v ▸ ht)⟩
  refine ⟨hndcpwlf, ⟨hndcpwlf.isNDLCF, fun _ ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [domLower_of_dom_eq_Icc h0_le hdom_v]; exact harc_nonneg
  · rw [I.evalTotal_vertexRTF_cust c (hdom_v ▸ ht)]
    linarith [le_max_left t (I.earliest (.cust c)), hserv]

/-- The destination clamp `I.vertexRTF .dest` of a well-posed instance belongs to `IsNDCPWLF` and
`IsOuterTemporal I.arcLower`. -/
theorem isNDCPWLF_and_isOuterTemporal_vertexRTF_dest {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) :
    IsNDCPWLF (I.vertexRTF .dest) ∧ IsOuterTemporal I.arcLower (I.vertexRTF .dest) := by
  have hc := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1 .dest
  have h0_le : 0 ≤ I.latest .dest := hc.1.trans hc.2.1
  have hnd : IsNDCPWLF (I.vertexRTF .dest) := by
    rw [RoutingInstance.vertexRTF_dest]; exact isNDCPWLF_idOn_Icc _ _
  refine ⟨hnd, ⟨hnd.isNDLCF, fun _ ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [RoutingInstance.vertexRTF_dest, domLower_idOn_Icc h0_le]; exact hI.2.1
  · rw [RoutingInstance.vertexRTF_dest] at ht ⊢
    rw [evalTotal_idOn (by rwa [dom_idOn] at ht)]

/-- The origin identity `I.vertexRTF .orig` belongs to `IsNDCPWLF` and
`IsInnerTemporal I.arcLower`. -/
theorem isNDCPWLF_and_isInnerTemporal_vertexRTF_orig {C : Type*} (I : RoutingInstance C) :
    IsNDCPWLF (I.vertexRTF .orig) ∧ IsInnerTemporal I.arcLower (I.vertexRTF .orig) := by
  have hdom : (I.vertexRTF .orig).Dom =
      Set.Icc (max (I.earliest .orig) I.arcLower) (min (I.latest .orig) I.arcUpper) := by
    rw [RoutingInstance.vertexRTF_orig, dom_idOn, RoutingInstance.arcDomain_def, Set.Icc_inter_Icc]
  have hnd : IsNDCPWLF (I.vertexRTF .orig) := by
    rw [RoutingInstance.vertexRTF_orig, RoutingInstance.arcDomain_def, Set.Icc_inter_Icc]
    by_cases hle : max (I.earliest .orig) I.arcLower ≤ min (I.latest .orig) I.arcUpper
    · exact isNDCPWLF_idOn_Icc _ _
    · rw [Set.Icc_eq_empty hle, idOn_empty]; exact isNDCPWLF_emptyPFun
  refine ⟨hnd, ⟨hnd.isNDLCF, fun hne ↦ ?_, fun t ht ↦ ?_⟩⟩
  · rw [hdom] at hne; obtain ⟨t, ht⟩ := hne
    rw [domLower_of_dom_eq_Icc (ht.1.trans ht.2) hdom]; exact le_max_right _ _
  · rw [RoutingInstance.vertexRTF_orig] at ht ⊢
    rw [evalTotal_idOn (by rwa [dom_idOn] at ht)]

/-- Every well-posed arc arrival-time function `I.arcATF i j` for `(i, j) ∈ I.arcs` belongs to
`IsNDLCF` and `IsAnchoredTemporal I.arcLower`. -/
theorem isNDLCF_and_isAnchoredTemporal_arcATF {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {i j : Vertex C} (hij : (i, j) ∈ I.arcs) :
    IsNDLCF (I.arcATF i j) ∧ IsAnchoredTemporal I.arcLower (I.arcATF i j) := by
  obtain ⟨hdom_ttf, _, hnonneg, _, ⟨β, ⟨hβ, hβ_eq⟩, _⟩⟩ :=
    hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (i, j) hij
  have hnd : IsNDLCF (I.arcATF i j) := hβ_eq ▸ isNDLCF_selectedFun hβ
  have hdom_atf : (I.arcATF i j).Dom = Set.Icc I.arcLower I.arcUpper := by
    rw [I.dom_arcATF i j, hdom_ttf, RoutingInstance.arcDomain_def]
  have hdomLower : domLower (I.arcATF i j) = I.arcLower :=
    domLower_of_dom_eq_Icc hI.2.2.1 hdom_atf
  have hge_self : ∀ t ∈ (I.arcATF i j).Dom, t ≤ evalTotal (I.arcATF i j) t := by
    intro t ht
    have ht' : t ∈ (I.ttf i j).Dom := (I.dom_arcATF i j) ▸ ht
    rw [I.evalTotal_arcATF i j ht']
    exact le_add_of_nonneg_right (hnonneg t (hdom_ttf ▸ ht'))
  exact ⟨hnd, ⟨⟨hnd, fun _ ↦ hdomLower.le, hge_self⟩, ⟨hnd, fun _ ↦ hdomLower.ge, hge_self⟩⟩⟩

/-- Every well-posed arc ready-time function `I.arcRTF i j` for `(i, j) ∈ I.arcs` belongs to
`IsNDLCF` and `IsAnchoredTemporal I.arcLower`. -/
theorem isNDLCF_and_isAnchoredTemporal_arcRTF {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {i j : Vertex C} (hij : (i, j) ∈ I.arcs) :
    IsNDLCF (I.arcRTF i j) ∧ IsAnchoredTemporal I.arcLower (I.arcRTF i j) := by
  have hatf := (isNDLCF_and_isAnchoredTemporal_arcATF I hI hij).2
  have hj_ne_orig : j ≠ .orig := (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i, j) hij).2.2
  have hj_outer : IsOuterTemporal I.arcLower (I.vertexRTF j) := by
    cases j with
    | orig => exact False.elim (hj_ne_orig rfl)
    | dest => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_dest I hI).2
    | cust c => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_cust I hI c).2
  have hanc := isAnchoredTemporal_comp_of_isOuterTemporal hj_outer hatf
  exact ⟨hanc.1.1, hanc⟩

/-- Every `I.pathRTF p` along a valid arc-chain `p` belongs to `IsNDLCF` and
`IsInnerTemporal I.arcLower`. -/
theorem isInnerTemporal_pathRTF {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {p : List (Vertex C)} (hp : p.IsChain (fun u v ↦ (u, v) ∈ I.arcs)) :
    IsInnerTemporal I.arcLower (I.pathRTF p) := by
  induction p using List.reverseRecOn with
  | nil => rw [RoutingInstance.pathRTF_nil]; exact isInnerTemporal_emptyPFun _
  | append_singleton p' w ih =>
    cases p' with
    | nil =>
      rw [List.nil_append, RoutingInstance.pathRTF_singleton]
      cases w with
      | orig =>
        rw [RoutingInstance.pathBaseDom_orig, ← RoutingInstance.vertexRTF_orig]
        exact (isNDCPWLF_and_isInnerTemporal_vertexRTF_orig I).2
      | dest =>
        have hnd := isNDCPWLF_idOn_Icc I.arcLower I.arcUpper
        rw [RoutingInstance.pathBaseDom_dest, RoutingInstance.arcDomain_def]
        refine ⟨hnd.isNDLCF, fun _ ↦ ?_, fun t ht ↦ ?_⟩
        · rw [domLower_idOn_Icc hI.2.2.1]
        · rw [evalTotal_idOn (by rwa [dom_idOn] at ht)]
      | cust c =>
        have hnd := isNDCPWLF_idOn_Icc I.arcLower I.arcUpper
        rw [RoutingInstance.pathBaseDom_cust, RoutingInstance.arcDomain_def]
        refine ⟨hnd.isNDLCF, fun _ ↦ ?_, fun t ht ↦ ?_⟩
        · rw [domLower_idOn_Icc hI.2.2.1]
        · rw [evalTotal_idOn (by rwa [dom_idOn] at ht)]
    | cons v₀ vs =>
      have hp'_ne : v₀ :: vs ≠ [] := List.cons_ne_nil _ _
      have hp'_chain : (v₀ :: vs).IsChain (fun a b ↦ (a, b) ∈ I.arcs) := by
        rw [List.isChain_append] at hp; exact hp.1
      have hlast_arc : ((v₀ :: vs).getLast hp'_ne, w) ∈ I.arcs := by
        rw [List.isChain_append] at hp
        exact hp.2.2 _ (List.getLast?_eq_some_getLast hp'_ne) _ rfl
      have hacc := ih hp'_chain
      rw [I.pathRTF_append_singleton hp'_ne w]
      have hatf := (isNDLCF_and_isAnchoredTemporal_arcATF I hI hlast_arc).2
      have hw_ne_orig : w ≠ .orig := (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hlast_arc).2.2
      have hw_outer : IsOuterTemporal I.arcLower (I.vertexRTF w) := by
        cases w with
        | orig => exact False.elim (hw_ne_orig rfl)
        | dest => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_dest I hI).2
        | cust c => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_cust I hI c).2
      exact isInnerTemporal_comp_of_isOuterTemporal hw_outer
        (isInnerTemporal_comp_of_isOuterTemporal hatf.1 hacc)

/-- Every route ready-time function `I.routeRTF rC` of a valid route belongs to `IsNDLCF` and
`IsInnerTemporal I.arcLower`, and every leaf `I.routeLeaf rC k` (`1 ≤ k ≤ rC.length`) belongs to
`IsAnchoredTemporal I.arcLower` while `I.routeLeaf rC 0` belongs to `IsInnerTemporal I.arcLower`.
-/
theorem isInnerTemporal_routeRTF_and_routeLeaves {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {rC : List C}
    (hchain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs)) :
    IsInnerTemporal I.arcLower (I.routeRTF rC) ∧
      IsInnerTemporal I.arcLower (I.routeLeaf rC 0) ∧
      ∀ k, 1 ≤ k → k ≤ rC.length → IsAnchoredTemporal I.arcLower (I.routeLeaf rC k) := by
  refine ⟨by rw [RoutingInstance.routeRTF_def]; exact isInnerTemporal_pathRTF I hI hchain, ?_, ?_⟩
  · have hlt : 1 < (RouteVertices rC).length := by simp
    rw [RoutingInstance.routeLeaf_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlt)]; simp only [↓reduceIte]
    have h01 : ((RouteVertices rC)[0], (RouteVertices rC)[1]) ∈ I.arcs := by
      have := List.isChain_iff_getElem.1 hchain 0 (by simp)
      simpa using this
    have hatf := (isNDLCF_and_isAnchoredTemporal_arcATF I hI h01).2
    have h1_ne_orig : (RouteVertices rC)[1] ≠ .orig :=
      (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ h01).2.2
    have h1_outer : IsOuterTemporal I.arcLower (I.vertexRTF (RouteVertices rC)[1]) := by
      cases hv : (RouteVertices rC)[1] with
      | orig => exact False.elim (h1_ne_orig hv)
      | dest => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_dest I hI).2
      | cust c => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_cust I hI c).2
    have hbase : IsInnerTemporal I.arcLower (idOn (I.pathBaseDom .orig)) := by
      rw [RoutingInstance.pathBaseDom_orig, ← RoutingInstance.vertexRTF_orig]
      exact (isNDCPWLF_and_isInnerTemporal_vertexRTF_orig I).2
    exact isInnerTemporal_comp_of_isOuterTemporal h1_outer
      (isInnerTemporal_comp_of_isOuterTemporal hatf.1 hbase)
  · intro k hk1 hk_len
    have hlt : k + 1 < (RouteVertices rC).length := by simp; omega
    have hk_ne : k ≠ 0 := by omega
    rw [RoutingInstance.routeLeaf_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlt)]; simp only [hk_ne, ↓reduceIte]
    have hkk : ((RouteVertices rC)[k], (RouteVertices rC)[k + 1]) ∈ I.arcs :=
      List.isChain_iff_getElem.1 hchain k (by simp; omega)
    exact (isNDLCF_and_isAnchoredTemporal_arcRTF I hI hkk).2


/-- Under domain hypothesis `(H)` (`MeetsDomainHyp f g`) with non-empty `(f.comp g).Dom`, the
composed domain `(f.comp g).Dom` equals `[domLower g, domUpper (f.comp g)]` where
`domUpper (f.comp g) = max {t ∈ g.Dom | evalTotal g t ≤ domUpper f}`. -/
theorem dom_comp_eq_Icc_and_isGreatest_domUpper_of_meetsDomainHyp {f g : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hH : MeetsDomainHyp f g)
    (hne_comp : (f.comp g).Dom.Nonempty) :
    (f.comp g).Dom = Set.Icc (domLower g) (domUpper (f.comp g)) ∧
      IsGreatest { t ∈ g.Dom | evalTotal g t ≤ domUpper f } (domUpper (f.comp g)) := by
  have hne_f : f.Dom.Nonempty := by
    obtain ⟨t, ht⟩ := hne_comp; exact ⟨evalTotal g t, (dom_comp_eq _ _ ▸ ht).2⟩
  have hne_g : g.Dom.Nonempty := by
    obtain ⟨t, ht⟩ := hne_comp; exact ⟨t, (dom_comp_eq _ _ ▸ ht).1⟩
  obtain h_empty | ⟨u', hu'_Icc, hdom_comp⟩ :=
    comp_dom_eq_Icc_of_meetsDomainHyp hf hg hH hne_f hne_g
  · exact False.elim (hne_comp.ne_empty h_empty)
  have hu'_eq : domUpper (f.comp g) = u' := domUpper_of_dom_eq_Icc hu'_Icc.1 hdom_comp
  rw [hu'_eq]
  obtain ⟨hf_dom, _⟩ := hf.isLCPWL.dom_eq_Icc_of_nonempty hne_f
  obtain ⟨hg_dom, hg_au⟩ := hg.isLCPWL.dom_eq_Icc_of_nonempty hne_g
  have hset_eq : { t ∈ g.Dom | evalTotal g t ≤ domUpper f } = (f.comp g).Dom := by
    ext t; simp only [Set.mem_sep_iff, dom_comp_eq, hf_dom, Set.mem_Icc]
    exact ⟨fun ⟨ht, hle⟩ ↦ ⟨ht, ⟨(hH hne_f hne_g).trans
      (hg.monotoneOn (hg_dom ▸ ⟨le_rfl, hg_au⟩) ht (hg_dom ▸ ht).1), hle⟩⟩,
      fun ⟨ht, _, hle⟩ ↦ ⟨ht, hle⟩⟩
  rw [hset_eq, hdom_comp]
  exact ⟨rfl, ⟨⟨hu'_Icc.1, le_rfl⟩, fun _ ht ↦ ht.2⟩⟩

/-- Under domain hypothesis `(H)` (`MeetsDomainHyp f g`) with non-empty `(f.comp g).Dom`, domain
hypothesis `(H)` for `(f.comp g)` and any `g'` is equivalent to `(H)` for `g` and `g'`. -/
theorem meetsDomainHyp_comp_left_iff {f g g' : ℝ →. ℝ}
    (hf : IsNDLCF f) (hg : IsNDLCF g) (hH : MeetsDomainHyp f g)
    (hne_comp : (f.comp g).Dom.Nonempty) :
    MeetsDomainHyp (f.comp g) g' ↔ MeetsDomainHyp g g' := by
  have hne_g : g.Dom.Nonempty := by
    obtain ⟨t, ht⟩ := hne_comp; exact ⟨t, (dom_comp_eq _ _ ▸ ht).1⟩
  have hlow := domLower_comp_of_meetsDomainHyp hf hg hH hne_comp
  simp only [meetsDomainHyp_iff]
  exact ⟨fun h _ hg' ↦ hlow ▸ h hne_comp hg', fun h _ hg' ↦ hlow.symm ▸ h hne_g hg'⟩

/-- Every step of the sequential checker fold of a well-posed instance satisfies domain hypothesis
`(H)`: composing an outer vertex or destination map `I.vertexRTF w` (`w ≠ .orig`) or an anchored
arc map `I.arcATF u w` (`(u, w) ∈ I.arcs`) onto any inner accumulator `acc` satisfies
`MeetsDomainHyp` and preserves `IsInnerTemporal I.arcLower`. -/
theorem meetsDomainHyp_checker_fold_step {C : Type*} (I : RoutingInstance C) (hI : I.IsWellPosed)
    {u w : Vertex C} (huw : (u, w) ∈ I.arcs) {acc : ℝ →. ℝ}
    (hacc : IsInnerTemporal I.arcLower acc) :
    MeetsDomainHyp (I.arcATF u w) acc ∧
      MeetsDomainHyp (I.vertexRTF w) ((I.arcATF u w).comp acc) ∧
      IsInnerTemporal I.arcLower ((I.vertexRTF w).comp ((I.arcATF u w).comp acc)) := by
  have hatf := (isNDLCF_and_isAnchoredTemporal_arcATF I hI huw).2
  have hw_ne_orig : w ≠ .orig := (hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ huw).2.2
  have hw_outer : IsOuterTemporal I.arcLower (I.vertexRTF w) := by
    cases w with
    | orig => exact False.elim (hw_ne_orig rfl)
    | dest => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_dest I hI).2
    | cust c => exact (isNDCPWLF_and_isOuterTemporal_vertexRTF_cust I hI c).2
  have h1 := meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hatf.1 hacc
  have hacc1 := isInnerTemporal_comp_of_isOuterTemporal hatf.1 hacc
  have h2 := meetsDomainHyp_of_isOuterTemporal_isInnerTemporal hw_outer hacc1
  exact ⟨h1, h2, isInnerTemporal_comp_of_isOuterTemporal hw_outer hacc1⟩

end Papers.arxiv_2609_29597
