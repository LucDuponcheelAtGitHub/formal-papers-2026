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

public import Papers.arxiv_2609_29597.RoutingDefs
public import Papers.arxiv_2609_29597.DurationMin
public import Papers.arxiv_2609_29597.CompositionClosure

/-!
# Granular Proximity, Guarded Anytime Publication, LAHC, Fleet Descent, and Zero-Warp Squeeze

Formalization under standard Lean axioms of the granular proximity formula and screen soundness,
guarded anytime solution publication stream, Burke–Bykov late-acceptance hill climbing (LAHC),
singleton-donor fleet-credit equivalence, two-rung all-or-nothing fleet descent, and
penalty-tolerant zero-warp squeeze banking for Florian Rascoussier, Romain Billot, Lina Fahed,
and Christine Solnon, *KAYROS: An Anytime and Exact Solver for the Time-Dependent Vehicle Routing
Problem with Time Windows - Extended Version* (`arXiv:2609.29597v3`).

## Main declarations

- **Granular proximity and screen soundness**: `proxLo`, `proxHi`, `minWait`, `mindur`,
  `granularProximity`, `mindur_eq_sInf_breakpoints_and_attained`,
  `no_feasible_route_of_granular_screen`.
- **Guarded publication stream, LAHC, and fleet credit**: `obeysRouteCap`, `guardedPublishStep`,
  `guardedPublishStream`, `guardedPublishStream_sound`, `guardedPublishStream_pairwise_gt`,
  `guardedPublishStream_eq_nil_iff`, `LAHCState`, `lahcStep`, `lahcStep_late_entry_le`,
  `lahcStep_late_sum_le`, `lahcStep_accepts_strict_improvement`, `lahcFold_preserves_feasible`,
  `singleton_donor_fleet_credit_iff`.
- **All-or-nothing fleet descent and zero-warp squeeze**: `insertAt`, `ejectWindowAndInsert`,
  `RoutingInstance.fleetDescentAttempt`, `RoutingInstance.fleetDescentAttempt_all_or_nothing`,
  `RoutingInstance.routeTimeWarp`, `RoutingInstance.routeWarpDuration`,
  `RoutingInstance.penalizedRouteCost`, `RoutingInstance.routeTimeWarp_eq_zero_iff`,
  `RoutingInstance.routeWarpDuration_eq_evalTotal_of_zero_warp`,
  `RoutingInstance.IsWarpRelaxedRoute`, `RoutingInstance.IsWarpRelaxedSolution`,
  `RoutingInstance.solutionTimeWarp`, `RoutingInstance.solutionPenalizedCost`,
  `RoutingInstance.squeezePhase`, `RoutingInstance.squeezePhase_isFeasibleSolution`,
  `RoutingInstance.squeezePhase_eq_or_lt`.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`): `subsec:kayros-anytime`,
  `algo:ils`, `app:solver-anytime`, `subsec:kayros-fleet`, and `app:solver-fleet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2609_29597

/-! ### 1. Granular Proximity Formula and Screen Soundness -/

/-- Lower departure bound $\mathrm{lo}_{ij} = \max(e_i + s_i, a_{\mathrm{arc}})$ for arc `(i, j)`.
-/
def proxLo {C : Type*} (I : RoutingInstance C) (i _j : C) : ℝ :=
  max (I.earliest (.cust i) + I.service (.cust i)) I.arcLower

/-- Upper departure bound $\mathrm{hi}_{ij} = \min(l_i + s_i, T_{\mathrm{arc}})$ for arc `(i, j)`.
-/
def proxHi {C : Type*} (I : RoutingInstance C) (i _j : C) : ℝ :=
  min (I.latest (.cust i) + I.service (.cust i)) I.arcUpper

/-- Minimum waiting time $\mathrm{minwait}_{ij} = \max(0, e_j - \alpha_{ij}(\mathrm{hi}_{ij}))$
at the latest feasible departure $\mathrm{hi}_{ij}$. -/
noncomputable def minWait {C : Type*} (I : RoutingInstance C) (i j : C) : ℝ :=
  max 0 (I.earliest (.cust j) - evalTotal (I.arcATF (.cust i) (.cust j)) (proxHi I i j))

/-- Minimum travel duration $\mathrm{mindur}_{ij} = \inf_{t \in [\mathrm{lo}_{ij},
\mathrm{hi}_{ij}]} \tau_{ij}(t)$ across feasible departures from `i` to `j`. -/
noncomputable def mindur {C : Type*} (I : RoutingInstance C) (i j : C) : ℝ :=
  sInf (evalTotal (I.ttf (.cust i) (.cust j)) '' Set.Icc (proxLo I i j) (proxHi I i j))

/-- Granular arc proximity $\gamma_{ij} = \mathrm{mindur}_{ij} + \frac{1}{5}
\mathrm{minwait}_{ij}$. -/
noncomputable def granularProximity {C : Type*} (I : RoutingInstance C) (i j : C) : ℝ :=
  mindur I i j + (1 / 5 : ℝ) * minWait I i j

private lemma proxIcc_subset_arcDomain {C : Type*} (I : RoutingInstance C) (i j : C) :
    Set.Icc (proxLo I i j) (proxHi I i j) ⊆ I.arcDomain := by
  intro t ht
  rw [I.arcDomain_def]
  exact ⟨(le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩

private lemma exists_cell_of_mem_Ioc {N : ℕ} {s : Fin (N + 1) → ℝ} {a u t : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a u) (ht : t ∈ Set.Ioc a u) :
    ∃ k : Fin N, t ∈ Set.Ioc (s k.castSucc) (s k.succ) := by
  induction N generalizing u with
  | zero =>
    obtain ⟨_, h0, hl⟩ := Order.isStrictIntervalSubdivision_iff.1 hs
    rw [Fin.last_zero] at hl; linarith [ht.1, ht.2]
  | succ m ih =>
    obtain ⟨hmono, h0, hl⟩ := Order.isStrictIntervalSubdivision_iff.1 hs
    let s' : Fin (m + 1) → ℝ := fun idx ↦ s idx.castSucc
    have hs' : Order.IsStrictIntervalSubdivision s' a (s (Fin.last m).castSucc) :=
      Order.isStrictIntervalSubdivision_iff.2
        ⟨hmono.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.2 h, h0, rfl⟩
    by_cases hle : t ≤ s (Fin.last m).castSucc
    · obtain ⟨k, hk⟩ := ih hs' ⟨ht.1, hle⟩
      exact ⟨k.castSucc, hk⟩
    · refine ⟨Fin.last m, lt_of_not_ge hle, ?_⟩
      simpa [Fin.succ_last, hl] using ht.2

private lemma affine_seg_le_endpoints {p q : ℝ × ℝ} (hpq : p.1 ≠ q.1) {a b t : ℝ}
    (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    min (linearInterp p q a - a) (linearInterp p q b - b) ≤ linearInterp p q t - t := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hqp : q.1 - p.1 ≠ 0 := sub_ne_zero.2 hpq.symm
  have hθ0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.2 hat) (sub_nonneg.2 hab.le)
  have hθ1 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.2 htb) (sub_nonneg.2 hab.le)
  have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hba]
  have hid : linearInterp p q t - t =
      ((b - t) / (b - a)) * (linearInterp p q a - a) +
        ((t - a) / (b - a)) * (linearInterp p q b - b) := by
    simp only [linearInterp_def]; field_simp; ring
  let m := min (linearInterp p q a - a) (linearInterp p q b - b)
  have hm1 : m * ((b - t) / (b - a)) ≤ ((b - t) / (b - a)) * (linearInterp p q a - a) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hθ1
  have hm2 : m * ((t - a) / (b - a)) ≤ ((t - a) / (b - a)) * (linearInterp p q b - b) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0
  have hmsum : m * ((b - t) / (b - a)) + m * ((t - a) / (b - a)) = m := by
    rw [← mul_add, hsum, mul_one]
  linarith

/-- Exactness of endpoint-plus-interior-breakpoint evaluation for `mindur I i j`: under
`I.IsWellPosed` with `(.cust i, .cust j) ∈ I.arcs`, `RepresentsChain β (I.arcATF (.cust i)
(.cust j))`, and `proxLo I i j ≤ proxHi I i j`, `mindur I i j` is attained on and equals the
infimum over `({proxLo I i j, proxHi I i j} : Set ℝ) ∪ {p.1 | p ∈ β ∧ p.1 ∈ Set.Ioo (proxLo I i j)
(proxHi I i j)}`. -/
theorem mindur_eq_sInf_breakpoints_and_attained {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {i j : C} (hij : (.cust i, .cust j) ∈ I.arcs)
    {β : List (ℝ × ℝ)} (hrep : RepresentsChain β (I.arcATF (.cust i) (.cust j)))
    (hlo_hi : proxLo I i j ≤ proxHi I i j) :
    (∃ t₀, t₀ ∈ (({proxLo I i j, proxHi I i j} : Set ℝ) ∪
        {x : ℝ | ∃ p ∈ β, p.1 = x ∧ x ∈ Set.Ioo (proxLo I i j) (proxHi I i j)}) ∧
      evalTotal (I.ttf (.cust i) (.cust j)) t₀ = mindur I i j ∧
      ∀ t ∈ Set.Icc (proxLo I i j) (proxHi I i j),
        evalTotal (I.ttf (.cust i) (.cust j)) t₀ ≤ evalTotal (I.ttf (.cust i) (.cust j)) t) ∧
    mindur I i j = sInf (evalTotal (I.ttf (.cust i) (.cust j)) ''
      (({proxLo I i j, proxHi I i j} : Set ℝ) ∪
        {x : ℝ | ∃ p ∈ β, p.1 = x ∧ x ∈ Set.Ioo (proxLo I i j) (proxHi I i j)})) := by
  classical
  let cand : Set ℝ :=
    ({proxLo I i j, proxHi I i j} : Set ℝ) ∪
      {x : ℝ | ∃ p ∈ β, p.1 = x ∧ x ∈ Set.Ioo (proxLo I i j) (proxHi I i j)}
  let lo := proxLo I i j; let hi := proxHi I i j
  let τ : ℝ → ℝ := fun t ↦ evalTotal (I.ttf (.cust i) (.cust j)) t
  have hdom_ttf : (I.ttf (.cust i) (.cust j)).Dom = I.arcDomain :=
    ((I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hij).1
  have hsub_arc := proxIcc_subset_arcDomain I i j
  have hcand_sub : cand ⊆ Set.Icc lo hi := by
    intro x hx
    change x ∈ ({lo, hi} : Set ℝ) ∪ {x : ℝ | ∃ p ∈ β, p.1 = x ∧ x ∈ Set.Ioo lo hi} at hx
    rcases hx with hx | ⟨p, _, rfl, hx_oo⟩
    · rcases hx with rfl | rfl
      · exact ⟨le_rfl, hlo_hi⟩
      · exact ⟨hlo_hi, le_rfl⟩
    · exact ⟨hx_oo.1.le, hx_oo.2.le⟩
  have hcand_ne : cand.Nonempty := ⟨lo, Or.inl (Or.inl rfl)⟩
  let S_fin : Finset ℝ := insert lo (insert hi (β.map Prod.fst).toFinset)
  let candFin : Finset ℝ := S_fin.filter (· ∈ cand)
  have hcandFin_iff : ∀ x, x ∈ candFin ↔ x ∈ cand := fun x ↦ by
    simp only [candFin, Finset.mem_filter, and_iff_right_iff_imp]
    intro hx
    change x ∈ ({lo, hi} : Set ℝ) ∪ {x : ℝ | ∃ p ∈ β, p.1 = x ∧ x ∈ Set.Ioo lo hi} at hx
    rcases hx with hx | ⟨p, hp, rfl, _⟩
    · rcases hx with rfl | rfl <;> simp [S_fin]
    · simp only [S_fin, Finset.mem_insert, List.mem_toFinset, List.mem_map]
      right; right; exact ⟨p, hp, rfl⟩
  obtain ⟨t₀, ht₀_fin, ht₀_min'⟩ :=
    Finset.exists_min_image candFin τ ⟨lo, (hcandFin_iff lo).2 (Or.inl (Or.inl rfl))⟩
  have ht₀_cand : t₀ ∈ cand := (hcandFin_iff t₀).1 ht₀_fin
  have ht₀_min : ∀ x ∈ cand, τ t₀ ≤ τ x := fun x hx ↦ ht₀_min' x ((hcandFin_iff x).2 hx)
  have hτ_eq : ∀ t ∈ Set.Icc lo hi, τ t = evalTotal (selectedFun β) t - t := fun t ht ↦ by
    have ht_ttf : t ∈ (I.ttf (.cust i) (.cust j)).Dom := hdom_ttf ▸ hsub_arc ht
    rw [hrep.2, I.evalTotal_arcATF _ _ ht_ttf]; dsimp only [τ]; ring
  have hdom_sel : (selectedFun β).Dom = I.arcDomain := by
    rw [hrep.2, I.dom_arcATF, hdom_ttf]
  have hβ_ne : β ≠ [] := by
    intro hnil
    have hmem : lo ∈ (selectedFun β).Dom := hdom_sel ▸ hsub_arc ⟨le_rfl, hlo_hi⟩
    rw [hnil, selectedFun_nil, dom_emptyPFun] at hmem; exact hmem
  obtain ⟨N, s, hs, hrange, hcell⟩ := exists_abscissa_subdivision hrep.1 hβ_ne
  obtain ⟨_, hs0_eq, hslast_eq⟩ := Order.isStrictIntervalSubdivision_iff.1 hs
  have hs0_le : s 0 ≤ lo := by
    have hmem : lo ∈ Set.Icc (β.head hβ_ne).1 (β.getLast hβ_ne).1 := by
      rw [← dom_selectedFun_of_ne_nil hβ_ne, hdom_sel]; exact hsub_arc ⟨le_rfl, hlo_hi⟩
    rw [hs0_eq]; exact hmem.1
  have hle_slast : hi ≤ s (Fin.last N) := by
    have hmem : hi ∈ Set.Icc (β.head hβ_ne).1 (β.getLast hβ_ne).1 := by
      rw [← dom_selectedFun_of_ne_nil hβ_ne, hdom_sel]; exact hsub_arc ⟨hlo_hi, le_rfl⟩
    rw [hslast_eq]; exact hmem.2
  have hcand_le_all : ∀ t ∈ Set.Icc lo hi, τ t₀ ≤ τ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt_lo
    · exact ht₀_min lo (Or.inl (Or.inl rfl))
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt_hi
      · exact ht₀_min hi (Or.inl (Or.inr rfl))
      · have ht_Ioc : t ∈ Set.Ioc (s 0) (s (Fin.last N)) :=
          ⟨hs0_le.trans_lt hgt_lo, (hlt_hi.trans_le hle_slast).le⟩
        obtain ⟨k, hk_cell⟩ :=
          exists_cell_of_mem_Ioc (hs0_eq ▸ hslast_eq ▸ hs) ht_Ioc
        obtain ⟨β₁, β₂, p, q, hsplit, hp1, hq1, _, _, _, hcell_Ioc, _, _⟩ := hcell k
        have hlt_pq : p.1 < q.1 := by rw [hp1, hq1]; exact hs.apply_castSucc_lt_succ k
        let a' := max lo (s k.castSucc); let b' := min hi (s k.succ)
        have ha'_cand : a' ∈ cand := by
          dsimp only [a']
          rcases le_or_gt (s k.castSucc) lo with hle | hlt
          · rw [max_eq_left hle]; exact Or.inl (Or.inl rfl)
          · rw [max_eq_right hlt.le]
            obtain ⟨r, hr, hr1⟩ : s k.castSucc ∈ {x : ℝ | ∃ r ∈ β, r.1 = x} :=
              hrange ▸ ⟨k.castSucc, rfl⟩
            exact Or.inr ⟨r, hr, hr1, hlt, hk_cell.1.trans hlt_hi⟩
        have hb'_cand : b' ∈ cand := by
          dsimp only [b']
          rcases le_or_gt hi (s k.succ) with hle | hlt
          · rw [min_eq_left hle]; exact Or.inl (Or.inr rfl)
          · rw [min_eq_right hlt.le]
            obtain ⟨r, hr, hr1⟩ : s k.succ ∈ {x : ℝ | ∃ r ∈ β, r.1 = x} :=
              hrange ▸ ⟨k.succ, rfl⟩
            exact Or.inr ⟨r, hr, hr1, hgt_lo.trans_le hk_cell.2, hlt⟩
        have hab' : a' < b' := lt_min (max_lt (hgt_lo.trans hlt_hi) (hk_cell.1.trans hlt_hi))
          (max_lt (hgt_lo.trans_le hk_cell.2) (by rw [← hp1, ← hq1]; exact hlt_pq))
        have ha'_le_t : a' ≤ t := max_le hgt_lo.le hk_cell.1.le
        have ht_le_b' : t ≤ b' := le_min hlt_hi.le hk_cell.2
        have hb'_Ioc : b' ∈ Set.Ioc (s k.castSucc) (s k.succ) :=
          ⟨(le_max_right lo _).trans_lt hab', min_le_right hi _⟩
        have hb'_val : τ b' = linearInterp p q b' - b' := by
          rw [hτ_eq b' (hcand_sub hb'_cand), hcell_Ioc b' hb'_Ioc]
        have ha'_val : τ a' ≤ linearInterp p q a' - a' := by
          rw [hτ_eq a' (hcand_sub ha'_cand)]
          rcases eq_or_lt_of_le (le_max_right lo (s k.castSucc)) with heq_s | hgt_s
          · have ha'_p : a' = p.1 := heq_s.symm.trans hp1.symm
            rw [ha'_p, linearInterp_self_left]
            have hp_mem : p ∈ β := by rw [hsplit]; simp
            linarith [evalTotal_selectedFun_le_of_mem hrep.1 hp_mem]
          · rw [hcell_Ioc a' ⟨hgt_s, (hab'.trans_le (min_le_right hi _)).le⟩]
        have ht_val : τ t = linearInterp p q t - t := by
          rw [hτ_eq t ht, hcell_Ioc t hk_cell]
        have hseg := affine_seg_le_endpoints hlt_pq.ne hab' ha'_le_t ht_le_b'
        have hmin_ab : min (τ a') (τ b') ≤ τ t := by
          rw [ht_val, hb'_val]
          rcases le_total (linearInterp p q a' - a') (linearInterp p q b' - b') with h1 | h2
          · rw [min_eq_left h1] at hseg; exact (min_le_left _ _).trans (ha'_val.trans hseg)
          · rw [min_eq_right h2] at hseg; exact (min_le_right _ _).trans hseg
        rcases le_total (τ a') (τ b') with hle | hle
        · rw [min_eq_left hle] at hmin_ab; exact (ht₀_min a' ha'_cand).trans hmin_ab
        · rw [min_eq_right hle] at hmin_ab; exact (ht₀_min b' hb'_cand).trans hmin_ab
  have hmindur_eq : mindur I i j = τ t₀ := by
    refine le_antisymm (csInf_le ⟨τ t₀, ?_⟩ (Set.mem_image_of_mem τ (hcand_sub ht₀_cand)))
      (le_csInf ⟨τ t₀, Set.mem_image_of_mem τ (hcand_sub ht₀_cand)⟩ ?_)
    · rintro _ ⟨t, ht, rfl⟩; exact hcand_le_all t ht
    · rintro _ ⟨t, ht, rfl⟩; exact hcand_le_all t ht
  have hsInf_cand : sInf (τ '' cand) = τ t₀ := by
    refine le_antisymm (csInf_le ⟨τ t₀, ?_⟩ (Set.mem_image_of_mem τ ht₀_cand))
      (le_csInf ⟨τ t₀, Set.mem_image_of_mem τ ht₀_cand⟩ ?_)
    · rintro _ ⟨x, hx, rfl⟩; exact ht₀_min x hx
    · rintro _ ⟨x, hx, rfl⟩; exact ht₀_min x hx
  exact ⟨⟨t₀, ht₀_cand, hmindur_eq.symm, hcand_le_all⟩, hmindur_eq.trans hsInf_cand.symm⟩

/-- Screen soundness for granular proximity: under `I.IsWellPosed`, if `proxHi I i j < proxLo I i j`
or `I.latest (.cust j) < evalTotal (I.arcATF (.cust i) (.cust j)) (proxLo I i j)`, then no feasible
route `rC` can traverse customer `i` immediately followed by customer `j`. -/
theorem no_feasible_route_of_granular_screen {C : Type*} (I : RoutingInstance C)
    (hI : I.IsWellPosed) {i j : C}
    (hscreen : proxHi I i j < proxLo I i j ∨
      I.latest (.cust j) < evalTotal (I.arcATF (.cust i) (.cust j)) (proxLo I i j))
    {rC : List C} (hfeas : I.IsFeasibleRoute rC) (r₁ r₂ : List C) :
    rC ≠ r₁ ++ i :: j :: r₂ := by
  intro hrC
  obtain ⟨_, _, hp_chain, _, _, t, ht_dom⟩ := I.isFeasibleRoute_iff.1 hfeas
  let p := RouteVertices rC
  have hp_eq : p = (.orig :: r₁.map .cust) ++ .cust i :: .cust j :: (r₂.map .cust ++ [.dest]) := by
    simp [p, routeVertices_def, hrC, List.map_append, List.append_assoc]
  let k := r₁.length + 1
  have hk_lt : k + 1 < p.length := by rw [hp_eq]; simp [k]
  have hkm1_lt : r₁.length + 1 < p.length := by omega
  have hpk : p[k]'(Nat.lt_of_succ_lt hk_lt) = .cust i := by simp [p, hp_eq, k]
  have hpk1 : p[k + 1]'hk_lt = .cust j := by simp [p, hp_eq, k]
  have htake_km1 : p.take (r₁.length + 1) = .orig :: r₁.map .cust := by simp [p, hp_eq]
  have htake_k : p.take (k + 1) = (.orig :: r₁.map .cust) ++ [.cust i] := by
    rw [hp_eq, List.cons_append, show k + 1 = (r₁.length + 1) + 1 by omega, List.take_succ_cons,
      List.take_append]; simp
  have hdom_all := (I.mem_dom_pathRTF_iff hI (routeVertices_ne_nil rC) hp_chain t).1 ht_dom
  obtain ⟨hdom_km1, harr_i_le⟩ := hdom_all.2 r₁.length hkm1_lt
  obtain ⟨hdom_k, harr_j_le⟩ := hdom_all.2 k hk_lt
  have hpre_ne : p.take (r₁.length + 1) ≠ [] := by rw [htake_km1]; simp
  have hlast_pre : (p.take (r₁.length + 1)).getLast hpre_ne = p[r₁.length]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [min_eq_left (by omega : r₁.length + 1 ≤ p.length)]
  have hpk_i : p[r₁.length + 1]'hkm1_lt = .cust i := hpk
  rw [hpk_i] at harr_i_le
  have hpath_step : I.pathRTF (p.take (k + 1)) =
      (I.vertexRTF (.cust i)).comp
        ((I.arcATF (p[r₁.length]'(by omega)) (.cust i)).comp
          (I.pathRTF (p.take (r₁.length + 1)))) := by
    have hsplit_tk : p.take (k + 1) = p.take (r₁.length + 1) ++ [.cust i] := by
      rw [htake_km1, htake_k]
    rw [hsplit_tk, I.pathRTF_append_singleton hpre_ne (.cust i), hlast_pre]
  have ht_pre_dom : t ∈ (I.pathRTF (p.take (r₁.length + 1))).Dom := by
    have hpre_ch : ((RouteVertices rC).take (r₁.length + 1)).IsChain (fun u v ↦ (u, v) ∈ I.arcs) :=
      (List.isChain_append.1
        ((List.take_append_drop (r₁.length + 1) (RouteVertices rC)).symm ▸ hp_chain)).1
    refine (I.mem_dom_pathRTF_iff hI hpre_ne hpre_ch t).2 ⟨?_, fun m hm ↦ ?_⟩
    · have hhd_eq : (p.take (r₁.length + 1)).head hpre_ne = p.head (routeVertices_ne_nil rC) := by
        simp [p, routeVertices_def]
      rw [hhd_eq]; exact hdom_all.1
    · have hm_lt : m + 1 < p.length := lt_of_lt_of_le hm (by simp)
      have h := hdom_all.2 m hm_lt
      have hm_le : m + 1 ≤ r₁.length + 1 := by simp at hm; omega
      have htk_m : (p.take (r₁.length + 1)).take (m + 1) = p.take (m + 1) := by
        rw [List.take_take, min_eq_left hm_le]
      have hm0 : (p.take (r₁.length + 1))[m]'(Nat.lt_of_succ_lt hm) =
          p[m]'(Nat.lt_of_succ_lt hm_lt) := List.getElem_take
      have hm1 : (p.take (r₁.length + 1))[m + 1]'hm = p[m + 1]'hm_lt := List.getElem_take
      rwa [htk_m, hm0, hm1]
  have harc_prev : (p[r₁.length]'(by omega), .cust i) ∈ I.arcs := by
    have h1 := List.isChain_iff_getElem.1 hp_chain r₁.length hkm1_lt; exact hpk_i ▸ h1
  have hdom_t : (I.ttf (p[r₁.length]'(by omega)) (.cust i)).Dom = I.arcDomain :=
    ((I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ harc_prev).1
  have hnonneg := ((I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ harc_prev).2.2.1
  have hdom_a : (I.arcATF (p[r₁.length]'(by omega)) (.cust i)).Dom = I.arcDomain := by
    rw [I.dom_arcATF, hdom_t]
  have hcomp_m : t ∈ ((I.arcATF (p[r₁.length]'(by omega)) (.cust i)).comp
      (I.pathRTF (p.take (r₁.length + 1)))).Dom := by
    rw [dom_comp_eq]; exact ⟨ht_pre_dom, hdom_a.symm ▸ hdom_km1⟩
  have htk_mem : t ∈ (I.pathRTF (p.take (k + 1))).Dom := by
    rw [hpath_step, dom_comp_eq]
    refine ⟨hcomp_m, ?_⟩
    have harr_i_le' : evalTotal (I.pathRTF (p.take (r₁.length + 1))) t +
        evalTotal (I.ttf (p[r₁.length]'(by omega)) (.cust i))
          (evalTotal (I.pathRTF (p.take (r₁.length + 1))) t) ≤ I.latest (.cust i) := by
      rwa [← I.evalTotal_arcATF _ _ (hdom_t.symm ▸ hdom_km1)]
    rw [I.dom_vertexRTF_cust, evalTotal_comp hcomp_m,
      I.evalTotal_arcATF _ _ (hdom_t.symm ▸ hdom_km1)]
    exact ⟨add_nonneg ((I.isWellPosed_iff.1 hI).2.1.trans (I.arcDomain_def ▸ hdom_km1).1)
      (hnonneg _ hdom_km1), harr_i_le'⟩
  have htk_mem' : t ∈ ((I.vertexRTF (.cust i)).comp
      ((I.arcATF (p[r₁.length]'(by omega)) (.cust i)).comp
        (I.pathRTF (p.take (r₁.length + 1))))).Dom := by rwa [← hpath_step]
  let arr_i := evalTotal (I.arcATF (p[r₁.length]'(by omega)) (.cust i))
    (evalTotal (I.pathRTF (p.take (r₁.length + 1))) t)
  have harr_i_dom : arr_i ∈ (I.vertexRTF (.cust i)).Dom := by
    have h2 := (dom_comp_eq _ _ ▸ htk_mem').2; rwa [evalTotal_comp hcomp_m] at h2
  have hready_eq : evalTotal (I.pathRTF (p.take (k + 1))) t =
      max arr_i (I.earliest (.cust i)) + I.service (.cust i) := by
    rw [hpath_step, evalTotal_comp htk_mem', evalTotal_comp hcomp_m,
      I.evalTotal_vertexRTF_cust i (I.dom_vertexRTF_cust i ▸ harr_i_dom)]
  have hdom_k' := hdom_k
  dsimp only [p] at hpk hpk1 hready_eq hdom_k' harr_j_le
  rw [hready_eq] at hdom_k'
  rw [hpk, hpk1, hready_eq] at harr_j_le
  rw [I.arcDomain_def] at hdom_k'
  have hlo_le : proxLo I i j ≤ max arr_i (I.earliest (.cust i)) + I.service (.cust i) :=
    max_le (by linarith [le_max_right arr_i (I.earliest (.cust i))]) hdom_k'.1
  have hmax_le : max arr_i (I.earliest (.cust i)) ≤ I.latest (.cust i) :=
    max_le harr_i_le ((I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.cust i)).2.1
  have hle_hi : max arr_i (I.earliest (.cust i)) + I.service (.cust i) ≤ proxHi I i j :=
    le_min (by linarith) hdom_k'.2
  rcases hscreen with hlt_lo_hi | hlt_lat
  · linarith [hlo_le.trans hle_hi]
  · have hij_arc : (.cust i, .cust j) ∈ I.arcs := by
      have h1 := List.isChain_iff_getElem.1 hp_chain k hk_lt
      rwa [hpk, hpk1] at h1
    have hmono := ((I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hij_arc).2.2.2.1
    have hlo_arc : proxLo I i j ∈ I.arcDomain :=
      proxIcc_subset_arcDomain I i j ⟨le_rfl, hlo_le.trans hle_hi⟩
    have hr_arc : max arr_i (I.earliest (.cust i)) + I.service (.cust i) ∈ I.arcDomain :=
      I.arcDomain_def.symm ▸ hdom_k'
    linarith [hmono hlo_arc hr_arc hlo_le]

/-! ### 2. Guarded Publication Stream, LAHC, and Singleton-Donor Fleet Credit -/

/-- Route-count cap predicate: when `routeCap = some cap`, `S.card ≤ cap`. -/
def obeysRouteCap {C : Type*} (routeCap : Option ℕ) (S : Finset (List C)) : Prop :=
  ∀ cap, routeCap = some cap → S.card ≤ cap

/-- Single guarded publication step for candidate `(t, S)` with objective `obj` and optional
`routeCap`: publishes `(t, obj S, S)` iff `S` is feasible, obeys `routeCap`, and strictly improves
the previous published objective `best`. -/
noncomputable def guardedPublishStep {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (routeCap : Option ℕ)
    (best : Option ℝ) (cand : ℝ × Finset (List C)) :
    Option ℝ × Option (ℝ × ℝ × Finset (List C)) :=
  by
    classical
    exact if I.IsFeasibleSolution cand.2 ∧ obeysRouteCap routeCap cand.2 ∧
        match best with | none => True | some zBest => obj cand.2 < zBest then
      (some (obj cand.2), some (cand.1, obj cand.2, cand.2))
    else
      (best, none)

/-- Auxiliary accumulator for `guardedPublishStream` carrying the best objective published so far.
-/
noncomputable def guardedPublishStreamAux {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (routeCap : Option ℕ) :
    Option ℝ → List (ℝ × Finset (List C)) → List (ℝ × ℝ × Finset (List C))
  | _, [] => []
  | best, cand :: rest =>
    let res := guardedPublishStep I obj routeCap best cand
    match res.2 with
    | none => guardedPublishStreamAux I obj routeCap res.1 rest
    | some pub => pub :: guardedPublishStreamAux I obj routeCap res.1 rest

/-- Filtered anytime publication stream over candidate trace `cands`. -/
noncomputable def guardedPublishStream {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (routeCap : Option ℕ)
    (cands : List (ℝ × Finset (List C))) : List (ℝ × ℝ × Finset (List C)) :=
  guardedPublishStreamAux I obj routeCap none cands

private lemma guardedPublishStreamAux_inv {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (routeCap : Option ℕ)
    (best : Option ℝ) (cands : List (ℝ × Finset (List C))) :
    let out := guardedPublishStreamAux I obj routeCap best cands
    (∀ x ∈ out, I.IsFeasibleSolution x.2.2 ∧ obeysRouteCap routeCap x.2.2 ∧ x.2.1 = obj x.2.2 ∧
      (∀ z0, best = some z0 → x.2.1 < z0) ∧
      ∃ cand ∈ cands, cand.1 = x.1 ∧ cand.2 = x.2.2) ∧
    (out.map (fun x ↦ x.2.1)).Pairwise (· > ·) := by
  classical
  induction cands generalizing best with
  | nil => simp [guardedPublishStreamAux]
  | cons cand rest ih =>
    dsimp only [guardedPublishStreamAux, guardedPublishStep]
    split_ifs with hcond
    · obtain ⟨ih_mem, ih_pw⟩ := ih (some (obj cand.2))
      refine ⟨fun x hx ↦ ?_, List.pairwise_cons.2 ⟨fun z hz ↦ ?_, ih_pw⟩⟩
      · rcases List.mem_cons.1 hx with rfl | hrest
        · refine ⟨hcond.1, hcond.2.1, rfl, fun z0 hz0 ↦ ?_, cand, List.mem_cons_self, rfl, rfl⟩
          have h2 := hcond.2.2; rw [hz0] at h2; exact h2
        · obtain ⟨hf, hcap, hobj, hlt, c0, hc0, ht, hs⟩ := ih_mem x hrest
          refine ⟨hf, hcap, hobj, fun z0 hz0 ↦ ?_, c0, List.mem_cons_of_mem _ hc0, ht, hs⟩
          have h2 := hcond.2.2; rw [hz0] at h2; exact (hlt _ rfl).trans h2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        exact (ih_mem x hx).2.2.2.1 _ rfl
    · obtain ⟨ih_mem, ih_pw⟩ := ih best
      exact ⟨fun x hx ↦
        let ⟨hf, hcap, hobj, hlt, c0, hc0, ht, hs⟩ := ih_mem x hx
        ⟨hf, hcap, hobj, hlt, c0, List.mem_cons_of_mem _ hc0, ht, hs⟩, ih_pw⟩

/-- Every record published by `guardedPublishStream` is a feasible solution obeying `routeCap`,
with exact objective `z = obj S` and originating from the candidate stream. -/
theorem guardedPublishStream_sound {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (routeCap : Option ℕ)
    (cands : List (ℝ × Finset (List C))) {t z : ℝ} {S : Finset (List C)}
    (hmem : (t, z, S) ∈ guardedPublishStream I obj routeCap cands) :
    I.IsFeasibleSolution S ∧ obeysRouteCap routeCap S ∧ z = obj S ∧
      ∃ cand ∈ cands, cand.1 = t ∧ cand.2 = S := by
  obtain ⟨hf, hcap, hobj, _, cand, hcand, ht, hs⟩ :=
    (guardedPublishStreamAux_inv I obj routeCap none cands).1 (t, z, S) hmem
  exact ⟨hf, hcap, hobj, cand, hcand, ht, hs⟩

/-- Objective values emitted by `guardedPublishStream` are strictly decreasing. -/
theorem guardedPublishStream_pairwise_gt {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (routeCap : Option ℕ)
    (cands : List (ℝ × Finset (List C))) :
    ((guardedPublishStream I obj routeCap cands).map (fun x ↦ x.2.1)).Pairwise (· > ·) :=
  (guardedPublishStreamAux_inv I obj routeCap none cands).2

private lemma guardedPublishStreamAux_eq_nil_iff {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (cap : ℕ) (best : Option ℝ)
    (cands : List (ℝ × Finset (List C))) :
    guardedPublishStreamAux I obj (some cap) best cands = [] ↔
      ∀ cand ∈ cands, ¬ (I.IsFeasibleSolution cand.2 ∧ cand.2.card ≤ cap ∧
        match best with | none => True | some zBest => obj cand.2 < zBest) := by
  classical
  induction cands generalizing best with
  | nil => simp [guardedPublishStreamAux]
  | cons cand rest ih =>
    dsimp only [guardedPublishStreamAux, guardedPublishStep]
    have hcap_iff : obeysRouteCap (some cap) cand.2 ↔ cand.2.card ≤ cap :=
      ⟨fun h ↦ h cap rfl, fun h _ hsome ↦ Option.some.inj hsome ▸ h⟩
    split_ifs with hcond
    · simp only [false_iff, not_forall, not_not]
      exact ⟨cand, List.mem_cons_self, hcond.1, hcap_iff.1 hcond.2.1, hcond.2.2⟩
    · rw [ih best]
      refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ h c (List.mem_cons_of_mem _ hc)⟩
      rcases List.mem_cons.1 hc with rfl | hrest
      · exact fun ⟨hf, hle, hb⟩ ↦ hcond ⟨hf, hcap_iff.2 hle, hb⟩
      · exact h c hrest

/-- Negative fleet-tightness reportability: `guardedPublishStream I obj (some cap) cands = []`
if and only if no candidate in `cands` is a feasible solution with at most `cap` routes. -/
theorem guardedPublishStream_eq_nil_iff {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (cap : ℕ) (cands : List (ℝ × Finset (List C))) :
    guardedPublishStream I obj (some cap) cands = [] ↔
      ∀ cand ∈ cands, ¬ (I.IsFeasibleSolution cand.2 ∧ cand.2.card ≤ cap) := by
  rw [guardedPublishStream, guardedPublishStreamAux_eq_nil_iff]
  simp only [and_true]

/-- State of Late-Acceptance Hill Climbing (LAHC) with circular history buffer `late` and cursor
`idx`. -/
structure LAHCState (C : Type*) where
  /-- Current incumbent solution. -/
  current : Finset (List C)
  /-- Circular late-acceptance objective history buffer. -/
  late : List ℝ
  /-- Current cursor index into `late`. -/
  idx : ℕ

/-- One step of LAHC with both Burke–Bykov enhancements: accepts `cand` iff
`obj cand < late[k] ∨ obj cand < obj st.current`, updates `late[k] := min late[k] (obj sNext)`,
and advances `k ↦ (k + 1) % L`. -/
noncomputable def lahcStep {C : Type*} (obj : Finset (List C) → ℝ) (st : LAHCState C)
    (cand : Finset (List C)) : LAHCState C :=
  if hne : st.late = [] then
    { st with current := if obj cand < obj st.current then cand else st.current }
  else
    let k := st.idx % st.late.length
    let lk := st.late[k]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))
    let sNext := if obj cand < lk ∨ obj cand < obj st.current then cand else st.current
    { current := sNext
      late := st.late.set k (min lk (obj sNext))
      idx := (k + 1) % st.late.length }

/-- `lahcStep` preserves the length of the history buffer `late`. -/
@[simp]
theorem lahcStep_late_length {C : Type*} (obj : Finset (List C) → ℝ) (st : LAHCState C)
    (cand : Finset (List C)) : (lahcStep obj st cand).late.length = st.late.length := by
  dsimp only [lahcStep]; split_ifs <;> simp

/-- Every entry of `(lahcStep obj st cand).late` is at most the corresponding entry of `st.late`.
-/
theorem lahcStep_late_entry_le {C : Type*} (obj : Finset (List C) → ℝ) (st : LAHCState C)
    (cand : Finset (List C)) (i : ℕ) (hi : i < st.late.length) :
    (lahcStep obj st cand).late[i]'(by rw [lahcStep_late_length]; exact hi) ≤ st.late[i]'hi := by
  dsimp only [lahcStep]
  by_cases hne : st.late = []
  · simp [hne]
  · simp only [hne, ↓reduceDIte]
    split_ifs with hcond <;> simp only [List.getElem_set] <;> split_ifs with hki
    · subst hki; exact min_le_left _ _
    · exact le_rfl
    · subst hki; exact min_le_left _ _
    · exact le_rfl

private lemma list_sum_le_of_getElem_le {l₁ l₂ : List ℝ} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (hi : i < l₁.length), l₁[i]'hi ≤ l₂[i]'(hlen ▸ hi)) : l₁.sum ≤ l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => exact le_rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.sum_cons]
      have h0 := hle 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      exact add_le_add h0 (ih hlen fun i hi ↦ by
        simpa using hle (i + 1) (Nat.succ_lt_succ hi))

/-- `lahcStep` never increases the sum of the late-acceptance history buffer. -/
theorem lahcStep_late_sum_le {C : Type*} (obj : Finset (List C) → ℝ) (st : LAHCState C)
    (cand : Finset (List C)) : (lahcStep obj st cand).late.sum ≤ st.late.sum :=
  list_sum_le_of_getElem_le (lahcStep_late_length obj st cand)
    fun i hi ↦ lahcStep_late_entry_le obj st cand i ((lahcStep_late_length obj st cand) ▸ hi)

/-- `lahcStep` always accepts any candidate strictly improving the incumbent objective. -/
theorem lahcStep_accepts_strict_improvement {C : Type*} (obj : Finset (List C) → ℝ)
    (st : LAHCState C) (cand : Finset (List C)) (himp : obj cand < obj st.current) :
    (lahcStep obj st cand).current = cand := by
  dsimp only [lahcStep]; split_ifs with hne hcond <;> simp_all

/-- Iterating `lahcStep` across any trace of feasible solutions preserves solution feasibility. -/
theorem lahcFold_preserves_feasible {C : Type*} (I : RoutingInstance C)
    (obj : Finset (List C) → ℝ) (st : LAHCState C) (cands : List (Finset (List C)))
    (hinit : I.IsFeasibleSolution st.current)
    (hcands : ∀ cand ∈ cands, I.IsFeasibleSolution cand) :
    I.IsFeasibleSolution (cands.foldl (lahcStep obj) st).current := by
  induction cands generalizing st with
  | nil => exact hinit
  | cons cand rest ih =>
    apply ih
    · dsimp only [lahcStep]; split_ifs <;> simp [hinit, hcands cand List.mem_cons_self]
    · exact fun x hx ↦ hcands x (List.mem_cons_of_mem _ hx)

/-- Singleton-donor fleet-credit equivalence: relocating the sole customer of a singleton route
`[c] ∈ S` into another route `r ∈ S` (`r ≠ [c]`) to form `r' ∉ (S.erase [c]).erase r` decreases
`I.fleetCostDurationObjective` if and only if the route-duration delta is strictly less than
`I.fleetCost`. -/
theorem singleton_donor_fleet_credit_iff {C : Type*} [DecidableEq C] (I : RoutingInstance C)
    {S : Finset (List C)} {c : C} {r r' : List C}
    (hc : [c] ∈ S) (hr : r ∈ S) (hne : r ≠ [c]) (hr' : r' ∉ (S.erase [c]).erase r) :
    let S' := insert r' ((S.erase [c]).erase r)
    I.fleetCostDurationObjective S' < I.fleetCostDurationObjective S ↔
      I.routeMinDuration r' - (I.routeMinDuration r + I.routeMinDuration [c]) < I.fleetCost := by
  intro S'
  let S₀ := (S.erase [c]).erase r
  have hr_er : r ∈ S.erase [c] := Finset.mem_erase.2 ⟨hne, hr⟩
  have hcard_er1 : (S.erase [c]).card + 1 = S.card := Finset.card_erase_add_one hc
  have hcard_er2 : S₀.card + 1 = (S.erase [c]).card := Finset.card_erase_add_one hr_er
  have hcard_S' : S'.card + 1 = S.card := by
    have : S'.card = S₀.card + 1 := Finset.card_insert_of_notMem hr'; omega
  have hcard_real : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
    have h1 : (S'.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard_S'
    linarith
  have hsum1 : I.routeMinDuration [c] + I.durationObjective (S.erase [c]) =
      I.durationObjective S := by
    rw [I.durationObjective_def, I.durationObjective_def]; exact Finset.add_sum_erase S _ hc
  have hsum2 : I.routeMinDuration r + I.durationObjective S₀ =
      I.durationObjective (S.erase [c]) := by
    rw [I.durationObjective_def, I.durationObjective_def]; exact Finset.add_sum_erase _ _ hr_er
  have hsum' : I.durationObjective S' = I.routeMinDuration r' + I.durationObjective S₀ := by
    rw [I.durationObjective_def, I.durationObjective_def]; exact Finset.sum_insert hr'
  rw [I.fleetCostDurationObjective_def, I.fleetCostDurationObjective_def, hcard_real, hsum']
  constructor <;> intro h <;> linarith

/-! ### 3. All-or-Nothing Fleet Descent and Penalty-Tolerant Zero-Warp Squeeze -/

/-- Inserts list `w` at position `pos` of `xs`. -/
def insertAt {α : Type*} (xs : List α) (pos : ℕ) (w : List α) : List α :=
  xs.take pos ++ w ++ xs.drop pos

/-- Replaces half-open contiguous customer window `[i, j)` of `r` in place by `w`, returning
`(rNew, ejectedWindow)`. -/
def ejectWindowAndInsert {α : Type*} (r : List α) (i j : ℕ) (w : List α) :
    List α × List α :=
  (r.take i ++ w ++ r.drop j, (r.drop i).take (j - i))

private lemma list_take_add_eq {α : Type*} (r : List α) (a b : ℕ) :
    r.take (a + b) = r.take a ++ (r.drop a).take b := by
  induction a generalizing r with
  | zero => simp
  | succ a ih =>
    cases r with
    | nil => simp
    | cons x xs => simp [Nat.succ_add, ih xs]

private lemma take_append_window_append_drop {α : Type*} (r : List α) {i j : ℕ} (hij : i ≤ j) :
    r.take i ++ (r.drop i).take (j - i) ++ r.drop j = r := by
  rw [← list_take_add_eq, Nat.add_sub_of_le hij, List.take_append_drop]

namespace RoutingInstance

variable {C : Type*}

private lemma nodup_of_isFeasibleRoute {I : RoutingInstance C} {r : List C}
    (hr : I.IsFeasibleRoute r) : r.Nodup := by
  have hrv : (RouteVertices r).Nodup :=
    (I.isFeasiblePath_iff.1 (I.isFeasibleRoute_iff.1 hr).2).2.2.1
  rw [routeVertices_def, List.cons_append, List.nodup_cons, List.nodup_append] at hrv
  exact (List.nodup_map_iff (fun _ _ h ↦ by injection h)).1 hrv.2.1

/-- Rung-1 feasible single-customer insertion candidates into `S_rem`. -/
noncomputable def directInsertCandidates {C : Type*} [DecidableEq C]
    (I : RoutingInstance C) (S_rem : Finset (List C)) (u : C) : Finset (Finset (List C)) :=
  by
    classical
    exact S_rem.biUnion fun r ↦
      ((Finset.range (r.length + 1)).filter fun pos ↦
        I.IsFeasibleRoute (insertAt r pos [u])).image fun pos ↦
          insert (insertAt r pos [u]) (S_rem.erase r)

/-- Rung-2 feasible contiguous-window replacement (`1..2` customers replaced in place by `[u]`)
candidates into `S_rem`, paired with the ejected customer window. -/
noncomputable def ejectionCandidates {C : Type*} [DecidableEq C]
    (I : RoutingInstance C) (S_rem : Finset (List C)) (u : C) :
    Finset (Finset (List C) × List C) :=
  by
    classical
    exact S_rem.biUnion fun r ↦
      (Finset.range r.length).biUnion fun i ↦
        (({1, 2} : Finset ℕ).filter fun len ↦
          i + len ≤ r.length ∧
            I.IsFeasibleRoute (ejectWindowAndInsert r i (i + len) [u]).1).image fun len ↦
          let res := ejectWindowAndInsert r i (i + len) [u]
          (insert res.1 (S_rem.erase r), res.2)

/-- Bounded-fuel execution of the two-rung ejection ladder over an unplaced LIFO customer stack
`pool` and per-customer difficulty counter `diff : C → ℕ`: Rung 1 commits a minimum-duration
feasible direct insertion; on Rung-1 failure, `diff u` is incremented and Rung 2 commits a feasible
`1..2`-customer window replacement minimizing the sum of ejected customers' difficulty counters. -/
noncomputable def ejectionLadderRun {C : Type*} [DecidableEq C]
    (I : RoutingInstance C) :
    ℕ → (C → ℕ) → List C → Finset (List C) → Option (Finset (List C))
  | _, _, [], S_rem => some S_rem
  | 0, _, _ :: _, _ => none
  | fuel + 1, diff, u :: rest, S_rem =>
    by
      classical
      let dir := directInsertCandidates I S_rem u
      exact if hdir : dir.Nonempty then
        let S₁ := Classical.choose (Finset.exists_min_image dir
          (fun S' ↦ I.durationObjective S') hdir)
        ejectionLadderRun I fuel diff rest S₁
      else
        let diff' := Function.update diff u (diff u + 1)
        let ej := ejectionCandidates I S_rem u
        if hej : ej.Nonempty then
          let pr := Classical.choose (Finset.exists_min_image ej
            (fun pr ↦ (pr.2.map diff').sum) hej)
          ejectionLadderRun I fuel diff' (pr.2 ++ rest) pr.1
        else
          none

private def LadderInv {C : Type*} (I : RoutingInstance C) (targetCard : ℕ)
    (pool : List C) (S_rem : Finset (List C)) : Prop :=
  S_rem.card = targetCard ∧
    targetCard ≤ I.fleetBound ∧
    (∀ r ∈ S_rem, I.IsFeasibleRoute r) ∧
    pool.Nodup ∧
    ∀ c : C, (c ∈ pool ∧ ∀ r ∈ S_rem, c ∉ r) ∨ (c ∉ pool ∧ ∃! r, r ∈ S_rem ∧ c ∈ r)

private lemma ladderInv_nil {C : Type*} {I : RoutingInstance C} {targetCard : ℕ}
    {S_rem : Finset (List C)} (hinv : LadderInv I targetCard [] S_rem) :
    I.IsFeasibleSolution S_rem ∧ S_rem.card = targetCard := by
  obtain ⟨hcard, hfleet, hroutes, _, hpart⟩ := hinv
  refine ⟨I.isFeasibleSolution_iff.2 ⟨hcard ▸ hfleet, hroutes, fun c ↦ ?_⟩, hcard⟩
  rcases hpart c with ⟨hmem, _⟩ | ⟨_, hex⟩
  · simp at hmem
  · exact hex

private lemma ladderInv_init {C : Type*} [DecidableEq C] {I : RoutingInstance C}
    {S : Finset (List C)} (hS : I.IsFeasibleSolution S) {victim : List C} (hv : victim ∈ S) :
    LadderInv I (S.card - 1) victim (S.erase victim) ∧ (S.card - 1) + 1 = S.card := by
  obtain ⟨hcard, hroutes, hpart⟩ := I.isFeasibleSolution_iff.1 hS
  have hpos : 1 ≤ S.card := Finset.one_le_card.2 ⟨victim, hv⟩
  have herase_card : (S.erase victim).card = S.card - 1 := Finset.card_erase_of_mem hv
  refine ⟨⟨herase_card, Nat.le_trans (Nat.sub_le _ _) hcard,
    fun r hr ↦ hroutes r (Finset.mem_of_mem_erase hr),
    nodup_of_isFeasibleRoute (hroutes victim hv), fun c ↦ ?_⟩, by omega⟩
  obtain ⟨r₀, ⟨hr₀_mem, hc_r₀⟩, hr₀_uniq⟩ := hpart c
  by_cases hrv : r₀ = victim
  · subst hrv
    refine Or.inl ⟨hc_r₀, fun r hr hc_r ↦ ?_⟩
    exact (Finset.ne_of_mem_erase hr) (hr₀_uniq r ⟨Finset.mem_of_mem_erase hr, hc_r⟩)
  · refine Or.inr ⟨fun hc_v ↦ hrv (hr₀_uniq victim ⟨hv, hc_v⟩).symm,
      ⟨r₀, ⟨Finset.mem_erase.2 ⟨hrv, hr₀_mem⟩, hc_r₀⟩, fun r ⟨hr_er, hc_r⟩ ↦
        hr₀_uniq r ⟨Finset.mem_of_mem_erase hr_er, hc_r⟩⟩⟩

private lemma ladderInv_step {C : Type*} [DecidableEq C] {I : RoutingInstance C}
    {targetCard : ℕ} {u : C} {rest : List C} {S_rem : Finset (List C)}
    (hinv : LadderInv I targetCard (u :: rest) S_rem)
    {r : List C} (hr_mem : r ∈ S_rem) {i j : ℕ} (hij : i ≤ j)
    (hr'_feas : I.IsFeasibleRoute (ejectWindowAndInsert r i j [u]).1) :
    let res := ejectWindowAndInsert r i j [u]
    LadderInv I targetCard (res.2 ++ rest) (insert res.1 (S_rem.erase r)) := by
  dsimp only
  obtain ⟨hcard, hfleet, hroutes, hpool_nd, hpart⟩ := hinv
  obtain ⟨hu_not_rest, hrest_nd⟩ := List.nodup_cons.1 hpool_nd
  set r' := (ejectWindowAndInsert r i j [u]).1
  set ej := (ejectWindowAndInsert r i j [u]).2
  have hu_r' : u ∈ r' := by simp [r', ejectWindowAndInsert]
  have hu_out : ∀ r₂ ∈ S_rem, u ∉ r₂ := by
    rcases hpart u with ⟨_, hout⟩ | ⟨hnot, _⟩
    · exact hout
    · exact False.elim (hnot List.mem_cons_self)
  have hr'_not_er : r' ∉ S_rem.erase r := fun hmem ↦
    hu_out r' (Finset.mem_of_mem_erase hmem) hu_r'
  have hcard' : (insert r' (S_rem.erase r)).card = targetCard := by
    rw [Finset.card_insert_of_notMem hr'_not_er, Finset.card_erase_add_one hr_mem, hcard]
  have hroutes' : ∀ r₂ ∈ insert r' (S_rem.erase r), I.IsFeasibleRoute r₂ := by
    intro r₂ hr₂
    rcases Finset.mem_insert.1 hr₂ with rfl | her
    · exact hr'_feas
    · exact hroutes r₂ (Finset.mem_of_mem_erase her)
  have hr_decomp : r.take i ++ ej ++ r.drop j = r := take_append_window_append_drop r hij
  have hr_nd : (r.take i ++ ej ++ r.drop j).Nodup :=
    hr_decomp.symm ▸ nodup_of_isFeasibleRoute (hroutes r hr_mem)
  obtain ⟨hti_ej_nd, _, hdisj_drop⟩ := List.nodup_append.1 hr_nd
  obtain ⟨_, hej_nd, hdisj_take⟩ := List.nodup_append.1 hti_ej_nd
  have hej_sub_r : ∀ x ∈ ej, x ∈ r := fun x hx ↦ by
    rw [← hr_decomp]; simp [hx]
  have hpool'_nd : (ej ++ rest).Nodup := by
    refine List.nodup_append.2 ⟨hej_nd, hrest_nd, fun x hxej y hyrest hxy ↦ ?_⟩
    subst hxy
    rcases hpart x with ⟨_, hxout⟩ | ⟨hxnot, _⟩
    · exact hxout r hr_mem (hej_sub_r x hxej)
    · exact hxnot (List.mem_cons_of_mem u hyrest)
  refine ⟨hcard', hfleet, hroutes', hpool'_nd, fun c ↦ ?_⟩
  have hmem_r' : c ∈ r' ↔ (c ∈ r.take i ∨ c = u) ∨ c ∈ r.drop j := by
    simp [r', ejectWindowAndInsert]; tauto
  by_cases hcu : c = u
  · subst hcu
    have hu_not_ej : c ∉ ej := fun h ↦ hu_out r hr_mem (hej_sub_r c h)
    refine Or.inr ⟨by simp [hu_not_ej, hu_not_rest], ⟨r', ⟨Finset.mem_insert_self _ _, hu_r'⟩,
      fun r₂ ⟨hr₂_mem, hc_r₂⟩ ↦ ?_⟩⟩
    rcases Finset.mem_insert.1 hr₂_mem with rfl | her
    · rfl
    · exact False.elim (hu_out r₂ (Finset.mem_of_mem_erase her) hc_r₂)
  · rcases hpart c with ⟨hc_pool, hc_out⟩ | ⟨hc_not_pool, ⟨r₀, ⟨hr₀_mem, hc_r₀⟩, hr₀_uniq⟩⟩
    · have hc_rest : c ∈ rest := (List.mem_cons.1 hc_pool).resolve_left hcu
      have hc_not_r : c ∉ r := hc_out r hr_mem
      have hc_not_r' : c ∉ r' := by
        rw [hmem_r']
        rintro ((hti | rfl) | hdr)
        · exact hc_not_r (by rw [← hr_decomp]; simp [hti])
        · exact hcu rfl
        · exact hc_not_r (by rw [← hr_decomp]; simp [hdr])
      refine Or.inl ⟨List.mem_append_right _ hc_rest, fun r₂ hr₂ ↦ ?_⟩
      rcases Finset.mem_insert.1 hr₂ with rfl | her
      · exact hc_not_r'
      · exact hc_out r₂ (Finset.mem_of_mem_erase her)
    · have hc_not_rest : c ∉ rest := fun h ↦ hc_not_pool (List.mem_cons_of_mem u h)
      by_cases hr₀r : r₀ = r
      · subst hr₀r
        have hc_not_other : ∀ r₂ ∈ S_rem.erase r₀, c ∉ r₂ := fun r₂ her hc₂ ↦
          (Finset.ne_of_mem_erase her) (hr₀_uniq r₂ ⟨Finset.mem_of_mem_erase her, hc₂⟩)
        by_cases hcej : c ∈ ej
        · have hc_not_ti : c ∉ r₀.take i := fun hti ↦ hdisj_take c hti c hcej rfl
          have hc_not_dr : c ∉ r₀.drop j := fun hdr ↦
            hdisj_drop c (List.mem_append_right _ hcej) c hdr rfl
          have hc_not_r' : c ∉ r' := by
            rw [hmem_r']; rintro ((hti | rfl) | hdr)
            · exact hc_not_ti hti
            · exact hcu rfl
            · exact hc_not_dr hdr
          refine Or.inl ⟨List.mem_append_left _ hcej, fun r₂ hr₂ ↦ ?_⟩
          rcases Finset.mem_insert.1 hr₂ with rfl | her
          · exact hc_not_r'
          · exact hc_not_other r₂ her
        · have hc_r' : c ∈ r' := by
            rw [← hr_decomp] at hc_r₀
            rw [hmem_r']
            rcases List.mem_append.1 hc_r₀ with h1 | hdr
            · rcases List.mem_append.1 h1 with hti | hej_m
              · exact Or.inl (Or.inl hti)
              · exact False.elim (hcej hej_m)
            · exact Or.inr hdr
          refine Or.inr ⟨by simp [hcej, hc_not_rest], ⟨r', ⟨Finset.mem_insert_self _ _, hc_r'⟩,
            fun r₂ ⟨hr₂_mem, hc_r₂⟩ ↦ ?_⟩⟩
          rcases Finset.mem_insert.1 hr₂_mem with rfl | her
          · rfl
          · exact False.elim (hc_not_other r₂ her hc_r₂)
      · have hc_not_r : c ∉ r := fun hcr ↦ hr₀r (hr₀_uniq r ⟨hr_mem, hcr⟩).symm
        have hc_not_ej : c ∉ ej := fun h ↦ hc_not_r (hej_sub_r c h)
        have hc_not_r' : c ∉ r' := by
          rw [hmem_r']; rintro ((hti | rfl) | hdr)
          · exact hc_not_r (by rw [← hr_decomp]; simp [hti])
          · exact hcu rfl
          · exact hc_not_r (by rw [← hr_decomp]; simp [hdr])
        have hr₀_ins : r₀ ∈ insert r' (S_rem.erase r) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hr₀r, hr₀_mem⟩)
        refine Or.inr ⟨by simp [hc_not_ej, hc_not_rest], ⟨r₀, ⟨hr₀_ins, hc_r₀⟩,
          fun r₂ ⟨hr₂_mem, hc_r₂⟩ ↦ ?_⟩⟩
        rcases Finset.mem_insert.1 hr₂_mem with rfl | her
        · exact False.elim (hc_not_r' hc_r₂)
        · exact hr₀_uniq r₂ ⟨Finset.mem_of_mem_erase her, hc_r₂⟩

private lemma ejectionLadderRun_sound {C : Type*} [DecidableEq C] (I : RoutingInstance C)
    (fuel : ℕ) (diff : C → ℕ) (pool : List C) (S_rem S' : Finset (List C)) {targetCard : ℕ}
    (hinv : LadderInv I targetCard pool S_rem)
    (hrun : ejectionLadderRun I fuel diff pool S_rem = some S') :
    I.IsFeasibleSolution S' ∧ S'.card = targetCard := by
  induction fuel generalizing diff pool S_rem with
  | zero =>
    cases pool with
    | nil =>
      simp only [ejectionLadderRun, Option.some.injEq] at hrun
      exact hrun ▸ ladderInv_nil hinv
    | cons u rest => simp [ejectionLadderRun] at hrun
  | succ fuel ih =>
    cases pool with
    | nil =>
      simp only [ejectionLadderRun, Option.some.injEq] at hrun
      exact hrun ▸ ladderInv_nil hinv
    | cons u rest =>
      classical
      dsimp only [ejectionLadderRun] at hrun
      split_ifs at hrun with hdir hej
      · set S₁ := Classical.choose (Finset.exists_min_image (directInsertCandidates I S_rem u)
          (fun S'' ↦ I.durationObjective S'') hdir)
        have hS₁_mem : S₁ ∈ directInsertCandidates I S_rem u :=
          (Classical.choose_spec (Finset.exists_min_image (directInsertCandidates I S_rem u)
            (fun S'' ↦ I.durationObjective S'') hdir)).1
        dsimp only [directInsertCandidates] at hS₁_mem
        obtain ⟨r, hr_mem, hS₁_img⟩ := Finset.mem_biUnion.1 hS₁_mem
        obtain ⟨pos, hpos_flt, hS₁_eq⟩ := Finset.mem_image.1 hS₁_img
        have hfeas_pos : I.IsFeasibleRoute (insertAt r pos [u]) := (Finset.mem_filter.1 hpos_flt).2
        have hej_pos : ejectWindowAndInsert r pos pos [u] = (insertAt r pos [u], []) := by
          simp [ejectWindowAndInsert, insertAt]
        have hstep := ladderInv_step hinv hr_mem (le_rfl : pos ≤ pos)
          (by rw [hej_pos]; exact hfeas_pos)
        simp only [hej_pos, List.nil_append, hS₁_eq] at hstep
        exact ih diff rest S₁ hstep hrun
      · let diff' := Function.update diff u (diff u + 1)
        set pr := Classical.choose (Finset.exists_min_image (ejectionCandidates I S_rem u)
          (fun pr ↦ (pr.2.map diff').sum) hej)
        have hpr_mem : pr ∈ ejectionCandidates I S_rem u :=
          (Classical.choose_spec (Finset.exists_min_image (ejectionCandidates I S_rem u)
            (fun pr ↦ (pr.2.map diff').sum) hej)).1
        dsimp only [ejectionCandidates] at hpr_mem
        obtain ⟨r, hr_mem, hpr_i⟩ := Finset.mem_biUnion.1 hpr_mem
        obtain ⟨i, _, hpr_len⟩ := Finset.mem_biUnion.1 hpr_i
        obtain ⟨len, hlen_flt, hpr_eq⟩ := Finset.mem_image.1 hpr_len
        have hfeas_ej : I.IsFeasibleRoute (ejectWindowAndInsert r i (i + len) [u]).1 :=
          (Finset.mem_filter.1 hlen_flt).2.2
        have hstep := ladderInv_step hinv hr_mem (Nat.le_add_right i len) hfeas_ej
        have hpr1 : pr.1 = insert (ejectWindowAndInsert r i (i + len) [u]).1 (S_rem.erase r) :=
          (Prod.ext_iff.1 hpr_eq).1.symm
        have hpr2 : pr.2 = (ejectWindowAndInsert r i (i + len) [u]).2 :=
          (Prod.ext_iff.1 hpr_eq).2.symm
        dsimp only at hstep
        rw [← hpr1, ← hpr2] at hstep
        exact ih diff' (pr.2 ++ rest) pr.1 hstep hrun

/-- Constructive two-rung fleet-descent attempt removing `victim ∈ S` and running the ejection
ladder (`Rung 1` direct insertion, `Rung 2` difficulty-minimizing `1..2`-customer window
replacement) within `budget` steps, rolling back identically to `S` on failure or budget exhaustion.
-/
noncomputable def fleetDescentAttempt {C : Type*} [DecidableEq C] (I : RoutingInstance C)
    (S : Finset (List C)) (victim : List C) (budget : ℕ) : Finset (List C) :=
  by
    classical
    exact if victim ∈ S then
      match ejectionLadderRun I budget (fun _ ↦ 0) victim (S.erase victim) with
      | none => S
      | some S' => S'
    else
      S

/-- All-or-nothing contract for `fleetDescentAttempt`: on any feasible solution `S`, it either
returns `S` unchanged or returns a feasible solution `S'` with strictly one fewer route
(`S'.card + 1 = S.card`). -/
theorem fleetDescentAttempt_all_or_nothing {C : Type*} [DecidableEq C] (I : RoutingInstance C)
    {S : Finset (List C)} (hS : I.IsFeasibleSolution S) (victim : List C) (budget : ℕ) :
    I.fleetDescentAttempt S victim budget = S ∨
      (I.IsFeasibleSolution (I.fleetDescentAttempt S victim budget) ∧
        (I.fleetDescentAttempt S victim budget).card + 1 = S.card) := by
  classical
  dsimp only [fleetDescentAttempt]
  split_ifs with hv
  · cases hrun : ejectionLadderRun I budget (fun _ ↦ 0) victim (S.erase victim) with
    | none => left; rfl
    | some S' =>
      dsimp only
      right
      obtain ⟨hinv₀, hcard_eq⟩ := ladderInv_init hS hv
      obtain ⟨hfeas', hcard'⟩ :=
        ejectionLadderRun_sound I budget (fun _ ↦ 0) victim (S.erase victim) S' hinv₀ hrun
      exact ⟨hfeas', by omega⟩
  · left; rfl

/-- Single-step time-warp transition along arc `(u, v)` from ready time `ready` and accumulated
warp `warp`, clamping departure to `I.arcDomain` and late arrivals to `I.latest v`. -/
noncomputable def arcStepWarp {C : Type*} (I : RoutingInstance C) (u v : Vertex C)
    (ready warp : ℝ) : ℝ × ℝ :=
  let dep := min (max ready I.arcLower) I.arcUpper
  let depWarp := max 0 (I.arcLower - ready) + max 0 (ready - I.arcUpper)
  let arr := evalTotal (I.arcATF u v) dep
  let lateWarp := max 0 (arr - I.latest v)
  let ready' := match v with
    | .orig => min (max arr (I.earliest .orig)) (I.latest .orig)
    | .dest => min (max arr 0) (I.latest .dest)
    | .cust c => min (max arr (I.earliest (.cust c))) (I.latest (.cust c)) + I.service (.cust c)
  (ready', warp + depWarp + lateWarp)

/-- Step-by-step time-warp rollout `(lastVertex, exitReadyTime, totalWarp)` along path `p` from
departure time `t`. -/
noncomputable def foldPathWarp {C : Type*} (I : RoutingInstance C) :
    List (Vertex C) → ℝ → Vertex C × ℝ × ℝ
  | [], t => (.orig, t, 0)
  | v₁ :: vs, t =>
    vs.foldl
      (fun (st : Vertex C × ℝ × ℝ) v ↦
        let step := I.arcStepWarp st.1 v st.2.1 st.2.2
        (v, step.1, step.2))
      (v₁, t, 0)

/-- Accumulated time warp `W(r, t) ≥ 0` along route `rC` departed at time `t`. -/
noncomputable def routeTimeWarp {C : Type*} (I : RoutingInstance C) (rC : List C) (t : ℝ) : ℝ :=
  (I.foldPathWarp (RouteVertices rC) t).2.2

/-- Time-warp clamped route duration `δ_r^{warp}(t) - t` along route `rC` departed at time `t`. -/
noncomputable def routeWarpDuration {C : Type*} (I : RoutingInstance C) (rC : List C) (t : ℝ) :
    ℝ :=
  (I.foldPathWarp (RouteVertices rC) t).2.1 - t

/-- Penalized route cost `Δ_r^{warp}(t) + η · W(r, t)` used during the time-warp squeeze phase. -/
noncomputable def penalizedRouteCost {C : Type*} (I : RoutingInstance C) (η : ℝ) (rC : List C)
    (t : ℝ) : ℝ :=
  I.routeWarpDuration rC t + η * I.routeTimeWarp rC t

private lemma foldPathWarp_fst (I : RoutingInstance C) (v₁ : Vertex C) (st : ℝ × ℝ)
    (vs : List (Vertex C)) :
    (vs.foldl
      (fun (acc : Vertex C × ℝ × ℝ) v ↦
        let step := I.arcStepWarp acc.1 v acc.2.1 acc.2.2
        (v, step.1, step.2))
      (v₁, st)).1 = (v₁ :: vs).getLast (List.cons_ne_nil v₁ vs) := by
  induction vs generalizing v₁ st with
  | nil => rfl
  | cons v₂ rest ih => simp only [List.foldl_cons]; rw [ih]; rfl

private lemma foldPathWarp_append_singleton (I : RoutingInstance C) {p : List (Vertex C)}
    (hp : p ≠ []) (v : Vertex C) (t : ℝ) :
    I.foldPathWarp (p ++ [v]) t =
      let prev := I.foldPathWarp p t
      let step := I.arcStepWarp (p.getLast hp) v prev.2.1 prev.2.2
      (v, step.1, step.2) := by
  cases p with
  | nil => exact False.elim (hp rfl)
  | cons v₁ vs =>
    simp only [List.cons_append, foldPathWarp, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [foldPathWarp_fst]

private lemma foldPathWarp_warp_nonneg (I : RoutingInstance C) (p : List (Vertex C)) (t : ℝ) :
    0 ≤ (I.foldPathWarp p t).2.2 := by
  induction p using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton p' w ih =>
    cases p' with
    | nil => exact le_rfl
    | cons v₀ vs =>
      have hp'_ne : v₀ :: vs ≠ [] := List.cons_ne_nil v₀ vs
      rw [foldPathWarp_append_singleton I hp'_ne w t]
      dsimp only [arcStepWarp]
      linarith [le_max_left (0 : ℝ) (I.arcLower - (I.foldPathWarp (v₀ :: vs) t).2.1),
        le_max_left (0 : ℝ) ((I.foldPathWarp (v₀ :: vs) t).2.1 - I.arcUpper),
        le_max_left (0 : ℝ) (evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w)
          (min (max (I.foldPathWarp (v₀ :: vs) t).2.1 I.arcLower) I.arcUpper) - I.latest w)]

/-- Accumulated route time warp is always non-negative. -/
theorem routeTimeWarp_nonneg (I : RoutingInstance C) (rC : List C) (t : ℝ) :
    0 ≤ I.routeTimeWarp rC t :=
  foldPathWarp_warp_nonneg I (RouteVertices rC) t

private lemma foldPathWarp_zero_iff_and_eval (I : RoutingInstance C) (hI : I.IsWellPosed)
    {p : List (Vertex C)} (hp_ne : p ≠ [])
    (hp_chain : p.IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {t : ℝ} (ht_base : t ∈ I.pathBaseDom (p.head hp_ne)) :
    ((I.foldPathWarp p t).2.2 = 0 ↔ t ∈ (I.pathRTF p).Dom) ∧
      ((I.foldPathWarp p t).2.2 = 0 → (I.foldPathWarp p t).2.1 = evalTotal (I.pathRTF p) t) := by
  induction p using List.reverseRecOn with
  | nil => exact False.elim (hp_ne rfl)
  | append_singleton p' w ih =>
    cases p' with
    | nil =>
      simp only [List.nil_append, foldPathWarp, List.foldl_nil, pathRTF_singleton, dom_idOn]
      exact ⟨⟨fun _ ↦ ht_base, fun _ ↦ trivial⟩, fun _ ↦ (evalTotal_idOn ht_base).symm⟩
    | cons v₀ vs =>
      have hp'_ne : v₀ :: vs ≠ [] := List.cons_ne_nil _ _
      have hp'_chain : (v₀ :: vs).IsChain (fun a b ↦ (a, b) ∈ I.arcs) :=
        (List.isChain_append.1 hp_chain).1
      have hlast_arc : ((v₀ :: vs).getLast hp'_ne, w) ∈ I.arcs :=
        (List.isChain_append.1 hp_chain).2.2 _ (List.getLast?_eq_some_getLast hp'_ne) _ rfl
      have hw_ne_orig : w ≠ .orig :=
        ((isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hlast_arc).2.2
      have hhead : ((v₀ :: vs) ++ [w]).head hp_ne = (v₀ :: vs).head hp'_ne := by simp
      obtain ⟨ih_iff, ih_eval⟩ := ih hp'_ne hp'_chain (hhead ▸ ht_base)
      let prev := I.foldPathWarp (v₀ :: vs) t
      have hwarp_prev_nn : 0 ≤ prev.2.2 := foldPathWarp_warp_nonneg I (v₀ :: vs) t
      let dep := min (max prev.2.1 I.arcLower) I.arcUpper
      let depWarp := max 0 (I.arcLower - prev.2.1) + max 0 (prev.2.1 - I.arcUpper)
      let arr := evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w) dep
      let lateWarp := max 0 (arr - I.latest w)
      have hdep_nn : 0 ≤ depWarp := add_nonneg (le_max_left _ _) (le_max_left _ _)
      have hlate_nn : 0 ≤ lateWarp := le_max_left _ _
      have hstep_warp : (I.foldPathWarp ((v₀ :: vs) ++ [w]) t).2.2 =
          prev.2.2 + depWarp + lateWarp := by
        rw [foldPathWarp_append_singleton I hp'_ne w t]; rfl
      have hdep_zero_iff : depWarp = 0 ↔ prev.2.1 ∈ I.arcDomain := by
        rw [I.arcDomain_def]
        constructor
        · intro hz
          have h1 : max 0 (I.arcLower - prev.2.1) = 0 := by
            linarith [le_max_left (0 : ℝ) (I.arcLower - prev.2.1),
              le_max_left (0 : ℝ) (prev.2.1 - I.arcUpper)]
          have h2 : max 0 (prev.2.1 - I.arcUpper) = 0 := by linarith
          exact ⟨by linarith [le_max_right (0 : ℝ) (I.arcLower - prev.2.1)],
            by linarith [le_max_right (0 : ℝ) (prev.2.1 - I.arcUpper)]⟩
        · rintro ⟨hlo, hhi⟩
          simp [depWarp, max_eq_left (sub_nonpos.2 hlo), max_eq_left (sub_nonpos.2 hhi)]
      have hdep_eq_of_arc : prev.2.1 ∈ I.arcDomain → dep = prev.2.1 := by
        rintro ⟨hlo, hhi⟩
        dsimp only [dep]
        rw [max_eq_left hlo, min_eq_left hhi]
      have hdom_ttf : (I.ttf ((v₀ :: vs).getLast hp'_ne) w).Dom = I.arcDomain :=
        ((isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hlast_arc).1
      have hdom_atf : (I.arcATF ((v₀ :: vs).getLast hp'_ne) w).Dom = I.arcDomain := by
        rw [I.dom_arcATF, hdom_ttf]
      have hdom_w : (I.vertexRTF w).Dom = Set.Icc 0 (I.latest w) := by
        cases w with
        | orig => exact False.elim (hw_ne_orig rfl)
        | dest => simp [vertexRTF_dest]
        | cust c => exact I.dom_vertexRTF_cust c
      have hdom_step : t ∈ (I.pathRTF ((v₀ :: vs) ++ [w])).Dom ↔
          t ∈ (I.pathRTF (v₀ :: vs)).Dom ∧
          evalTotal (I.pathRTF (v₀ :: vs)) t ∈ I.arcDomain ∧
          evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w)
            (evalTotal (I.pathRTF (v₀ :: vs)) t) ≤ I.latest w := by
        rw [I.pathRTF_append_singleton hp'_ne w, dom_comp_eq, dom_comp_eq]
        simp only [Set.mem_sep_iff]
        refine ⟨fun ⟨⟨ht_p, ht_a⟩, ht_w⟩ ↦ ?_, fun ⟨ht_p, ht_arc, ht_le⟩ ↦ ?_⟩
        · have hmem_c : t ∈ ((I.arcATF ((v₀ :: vs).getLast hp'_ne) w).comp
              (I.pathRTF (v₀ :: vs))).Dom := by rw [dom_comp_eq]; exact ⟨ht_p, ht_a⟩
          rw [evalTotal_comp hmem_c, hdom_w] at ht_w
          exact ⟨ht_p, hdom_atf ▸ ht_a, ht_w.2⟩
        · have ht_a : evalTotal (I.pathRTF (v₀ :: vs)) t ∈
              (I.arcATF ((v₀ :: vs).getLast hp'_ne) w).Dom := hdom_atf.symm ▸ ht_arc
          have hmem_c : t ∈ ((I.arcATF ((v₀ :: vs).getLast hp'_ne) w).comp
              (I.pathRTF (v₀ :: vs))).Dom := by rw [dom_comp_eq]; exact ⟨ht_p, ht_a⟩
          refine ⟨⟨ht_p, ht_a⟩, ?_⟩
          rw [evalTotal_comp hmem_c, hdom_w]
          have hnonneg := ((isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hlast_arc).2.2.1
          have ht_le' : evalTotal (I.pathRTF (v₀ :: vs)) t +
              evalTotal (I.ttf ((v₀ :: vs).getLast hp'_ne) w)
                (evalTotal (I.pathRTF (v₀ :: vs)) t) ≤ I.latest w := by
            rwa [← I.evalTotal_arcATF _ _ (hdom_ttf.symm ▸ ht_arc)]
          rw [I.evalTotal_arcATF _ _ (hdom_ttf.symm ▸ ht_arc)]
          exact ⟨add_nonneg ((isWellPosed_iff.1 hI).2.1.trans (I.arcDomain_def ▸ ht_arc).1)
            (hnonneg _ ht_arc), ht_le'⟩
      refine ⟨?_, ?_⟩
      · rw [hstep_warp, hdom_step]
        constructor
        · intro hz
          have hw0 : prev.2.2 = 0 := by linarith
          have hd0 : depWarp = 0 := by linarith
          have hl0 : lateWarp = 0 := by linarith
          have hp_dom := ih_iff.1 hw0
          have hp_eval := ih_eval hw0
          have harc : evalTotal (I.pathRTF (v₀ :: vs)) t ∈ I.arcDomain :=
            hp_eval ▸ hdep_zero_iff.1 hd0
          have hdep_eq : dep = evalTotal (I.pathRTF (v₀ :: vs)) t :=
            (hdep_eq_of_arc (hp_eval ▸ harc)).trans hp_eval
          have hlate_le : arr ≤ I.latest w := by
            linarith [le_max_right (0 : ℝ) (arr - I.latest w)]
          exact ⟨hp_dom, harc, by simpa [arr, hdep_eq] using hlate_le⟩
        · rintro ⟨hp_dom, harc, hlate_le⟩
          have hw0 := ih_iff.2 hp_dom
          have hp_eval := ih_eval hw0
          have hd0 := hdep_zero_iff.2 (hp_eval.symm ▸ harc)
          have hdep_eq : dep = evalTotal (I.pathRTF (v₀ :: vs)) t :=
            (hdep_eq_of_arc (hp_eval.symm ▸ harc)).trans hp_eval
          have hl0 : lateWarp = 0 := by
            dsimp only [lateWarp, arr]; rw [hdep_eq]; exact max_eq_left (sub_nonpos.2 hlate_le)
          linarith
      · intro hz
        have hw0 : prev.2.2 = 0 := by linarith [hstep_warp]
        have hd0 : depWarp = 0 := by linarith [hstep_warp]
        have hl0 : lateWarp = 0 := by linarith [hstep_warp]
        have hp_dom := ih_iff.1 hw0
        have hp_eval := ih_eval hw0
        have harc : evalTotal (I.pathRTF (v₀ :: vs)) t ∈ I.arcDomain :=
          hp_eval ▸ hdep_zero_iff.1 hd0
        have hdep_eq : dep = evalTotal (I.pathRTF (v₀ :: vs)) t :=
          (hdep_eq_of_arc (hp_eval ▸ harc)).trans hp_eval
        have hlate_le : arr ≤ I.latest w := by
          linarith [le_max_right (0 : ℝ) (arr - I.latest w)]
        have hnonneg := ((isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hlast_arc).2.2.1
        have harr_nn : 0 ≤ arr := by
          dsimp only [arr]; rw [hdep_eq, I.evalTotal_arcATF _ _ (hdom_ttf.symm ▸ harc)]
          exact add_nonneg ((isWellPosed_iff.1 hI).2.1.trans (I.arcDomain_def ▸ harc).1)
            (hnonneg _ harc)
        have hfull_dom : t ∈ ((I.vertexRTF w).comp ((I.arcATF ((v₀ :: vs).getLast hp'_ne) w).comp
            (I.pathRTF (v₀ :: vs)))).Dom := by
          rw [← I.pathRTF_append_singleton hp'_ne w]
          exact hdom_step.2 ⟨hp_dom, harc, by simpa [arr, hdep_eq] using hlate_le⟩
        have hcomp_m : t ∈ ((I.arcATF ((v₀ :: vs).getLast hp'_ne) w).comp
            (I.pathRTF (v₀ :: vs))).Dom := by
          rw [dom_comp_eq]; exact ⟨hp_dom, hdom_atf.symm ▸ harc⟩
        rw [foldPathWarp_append_singleton I hp'_ne w t, I.pathRTF_append_singleton hp'_ne w,
          evalTotal_comp hfull_dom, evalTotal_comp hcomp_m]
        dsimp only [arcStepWarp]
        have harr_eq : evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w)
            (min (max prev.2.1 I.arcLower) I.arcUpper) =
            evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w)
              (evalTotal (I.pathRTF (v₀ :: vs)) t) := congrArg _ hdep_eq
        have harr_nn' : 0 ≤ evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w)
            (evalTotal (I.pathRTF (v₀ :: vs)) t) := harr_eq ▸ harr_nn
        have hlate_le' : evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) w)
            (evalTotal (I.pathRTF (v₀ :: vs)) t) ≤ I.latest w := harr_eq ▸ hlate_le
        cases w with
        | orig => exact False.elim (hw_ne_orig rfl)
        | dest =>
          dsimp only; rw [harr_eq, I.vertexRTF_dest,
            evalTotal_idOn (S := Set.Icc 0 (I.latest .dest)) ⟨harr_nn', hlate_le'⟩,
            max_eq_left harr_nn', min_eq_left hlate_le']
        | cust c =>
          dsimp only
          have hmem_c : evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) (.cust c))
              (evalTotal (I.pathRTF (v₀ :: vs)) t) ∈ Set.Icc 0 (I.latest (.cust c)) :=
            ⟨harr_nn', hlate_le'⟩
          rw [harr_eq, I.evalTotal_vertexRTF_cust c hmem_c]
          have hmax_le : max (evalTotal (I.arcATF ((v₀ :: vs).getLast hp'_ne) (.cust c))
              (evalTotal (I.pathRTF (v₀ :: vs)) t)) (I.earliest (.cust c)) ≤
              I.latest (.cust c) :=
            max_le hlate_le' ((I.isWellPosed_iff.1 hI).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (.cust c)).2.1
          exact congrArg (· + I.service (.cust c)) (min_eq_left hmax_le)

/-- Exact zero-warp consistency for route feasibility: for any well-posed instance `I`, valid arc
chain `RouteVertices rC`, and `t ∈ I.pathBaseDom .orig`, `I.routeTimeWarp rC t = 0` holds if and
only if `t ∈ (I.routeRTF rC).Dom`. -/
theorem routeTimeWarp_eq_zero_iff (I : RoutingInstance C) (hI : I.IsWellPosed) {rC : List C}
    (hp_chain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {t : ℝ} (ht_base : t ∈ I.pathBaseDom .orig) :
    I.routeTimeWarp rC t = 0 ↔ t ∈ (I.routeRTF rC).Dom :=
  (foldPathWarp_zero_iff_and_eval I hI (routeVertices_ne_nil rC) hp_chain ht_base).1

/-- Exact zero-warp consistency for route duration and penalized cost: whenever
`I.routeTimeWarp rC t = 0`, both `I.routeWarpDuration rC t` and `I.penalizedRouteCost η rC t`
equal the exact route duration `evalTotal (I.routeRDF rC) t`. -/
theorem routeWarpDuration_eq_evalTotal_of_zero_warp (I : RoutingInstance C) (hI : I.IsWellPosed)
    (η : ℝ) {rC : List C}
    (hp_chain : (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs))
    {t : ℝ} (ht_base : t ∈ I.pathBaseDom .orig) (hwarp : I.routeTimeWarp rC t = 0) :
    I.routeWarpDuration rC t = evalTotal (I.routeRDF rC) t ∧
      I.penalizedRouteCost η rC t = evalTotal (I.routeRDF rC) t := by
  obtain ⟨hiff, heval⟩ :=
    foldPathWarp_zero_iff_and_eval I hI (routeVertices_ne_nil rC) hp_chain ht_base
  have ht_dom : t ∈ (I.routeRTF rC).Dom := hiff.1 hwarp
  have hdur : I.routeWarpDuration rC t = evalTotal (I.routeRDF rC) t := by
    rw [routeWarpDuration, heval hwarp, I.routeRDF_def, evalTotal_durationFun ht_dom,
      I.routeRTF_def]
  refine ⟨hdur, ?_⟩
  rw [penalizedRouteCost, hdur, hwarp, mul_zero, add_zero]

/-- Structural route feasibility relaxing time windows (allowing time warp while enforcing
non-emptiness, valid arcs, elementarity, and capacity). -/
def IsWarpRelaxedRoute (I : RoutingInstance C) (rC : List C) : Prop :=
  rC ≠ [] ∧ (RouteVertices rC).IsChain (fun u v ↦ (u, v) ∈ I.arcs) ∧
    (RouteVertices rC).Nodup ∧ ((RouteVertices rC).map I.demand).sum ≤ I.capacity

/-- Structural solution feasibility relaxing time windows (at most `I.fleetBound` warp-relaxed
routes partitioning `C`). -/
def IsWarpRelaxedSolution (I : RoutingInstance C) (S : Finset (List C)) : Prop :=
  S.card ≤ I.fleetBound ∧ (∀ rC ∈ S, I.IsWarpRelaxedRoute rC) ∧ ∀ c : C, ∃! rC ∈ S, c ∈ rC

/-- Total accumulated time warp across all routes of `S` under departure schedule `τ`. -/
noncomputable def solutionTimeWarp (I : RoutingInstance C) (S : Finset (List C))
    (τ : List C → ℝ) : ℝ :=
  ∑ rC ∈ S, I.routeTimeWarp rC (τ rC)

/-- Total penalized cost across all routes of `S` under departure schedule `τ`. -/
noncomputable def solutionPenalizedCost (I : RoutingInstance C) (η : ℝ) (S : Finset (List C))
    (τ : List C → ℝ) : ℝ :=
  ∑ rC ∈ S, I.penalizedRouteCost η rC (τ rC)

/-- Any warp-relaxed solution with zero total time warp under origin-feasible departure times `τ`
is a strictly feasible DM-TDVRPTW solution (`I.IsFeasibleSolution S`). -/
theorem isFeasibleSolution_of_zero_warp (I : RoutingInstance C) (hI : I.IsWellPosed)
    {S : Finset (List C)} (hrel : I.IsWarpRelaxedSolution S) {τ : List C → ℝ}
    (hbase : ∀ rC ∈ S, τ rC ∈ I.pathBaseDom .orig) (hwarp : I.solutionTimeWarp S τ = 0) :
    I.IsFeasibleSolution S := by
  obtain ⟨hcard, hroutes, hpart⟩ := hrel
  have hzero_each : ∀ rC ∈ S, I.routeTimeWarp rC (τ rC) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun rC _ ↦ I.routeTimeWarp_nonneg rC (τ rC)).1 hwarp
  refine ⟨hcard, fun rC hrC ↦ ?_, hpart⟩
  obtain ⟨hne, hchain, hnodup, hcap⟩ := hroutes rC hrC
  refine I.isFeasibleRoute_iff.2 ⟨hne, I.isFeasiblePath_iff.2 ⟨routeVertices_ne_nil rC, hchain,
    hnodup, hcap, ⟨τ rC, (I.routeTimeWarp_eq_zero_iff hI hchain (hbase rC hrC)).1
      (hzero_each rC hrC)⟩⟩⟩

/-- Zero-warp banking gate (`squeezePhase`): scans a trace of time-warp states `(S_cand, τ_cand)`
starting from feasible solution `S₀`, banking only states with `solutionTimeWarp = 0` that are
valid customer partitions within capacity and fleet bound and strictly improve `obj`, returning the
final banked solution or `S₀` unchanged if none was banked. -/
noncomputable def squeezePhase (I : RoutingInstance C) (obj : Finset (List C) → ℝ)
    (S₀ : Finset (List C)) (trace : List (Finset (List C) × (List C → ℝ))) : Finset (List C) :=
  by
    classical
    exact (trace.foldl
      (fun (best : Finset (List C)) (st : Finset (List C) × (List C → ℝ)) ↦
        if I.IsWarpRelaxedSolution st.1 ∧ (∀ rC ∈ st.1, st.2 rC ∈ I.pathBaseDom .orig) ∧
            I.solutionTimeWarp st.1 st.2 = 0 ∧ obj st.1 < obj best then
          st.1
        else
          best)
      S₀)

private lemma squeezePhase_inv (I : RoutingInstance C) (hI : I.IsWellPosed)
    (obj : Finset (List C) → ℝ) (S₀ : Finset (List C))
    (trace : List (Finset (List C) × (List C → ℝ))) (h₀ : I.IsFeasibleSolution S₀) :
    let out := I.squeezePhase obj S₀ trace
    I.IsFeasibleSolution out ∧ (out = S₀ ∨ obj out < obj S₀) := by
  classical
  dsimp only [squeezePhase]
  induction trace generalizing S₀ with
  | nil => exact ⟨h₀, Or.inl rfl⟩
  | cons st rest ih =>
    simp only [List.foldl_cons]
    split_ifs with hcond
    · have hfeas1 : I.IsFeasibleSolution st.1 :=
        I.isFeasibleSolution_of_zero_warp hI hcond.1 hcond.2.1 hcond.2.2.1
      obtain ⟨hf_rest, hor_rest⟩ := ih st.1 hfeas1
      refine ⟨hf_rest, Or.inr ?_⟩
      rcases hor_rest with heq | hlt
      · rw [heq]; exact hcond.2.2.2
      · exact hlt.trans hcond.2.2.2
    · exact ih S₀ h₀

/-- Warp never crosses the phase boundary: `I.squeezePhase` always outputs a feasible solution
`I.IsFeasibleSolution`. -/
theorem squeezePhase_isFeasibleSolution (I : RoutingInstance C) (hI : I.IsWellPosed)
    (obj : Finset (List C) → ℝ) (S₀ : Finset (List C))
    (trace : List (Finset (List C) × (List C → ℝ))) (h₀ : I.IsFeasibleSolution S₀) :
    I.IsFeasibleSolution (I.squeezePhase obj S₀ trace) :=
  (I.squeezePhase_inv hI obj S₀ trace h₀).1

/-- `I.squeezePhase` either returns `S₀` unchanged (when nothing is banked) or strictly improves
the true objective (`obj (I.squeezePhase obj S₀ trace) < obj S₀`). -/
theorem squeezePhase_eq_or_lt (I : RoutingInstance C) (hI : I.IsWellPosed)
    (obj : Finset (List C) → ℝ) (S₀ : Finset (List C))
    (trace : List (Finset (List C) × (List C → ℝ))) (h₀ : I.IsFeasibleSolution S₀) :
    I.squeezePhase obj S₀ trace = S₀ ∨ obj (I.squeezePhase obj S₀ trace) < obj S₀ :=
  (I.squeezePhase_inv hI obj S₀ trace h₀).2

end RoutingInstance

end Papers.arxiv_2609_29597
