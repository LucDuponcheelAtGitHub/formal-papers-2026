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

/-!
# Chain-Invariant Duration Minimum and Optimal Dispatch Time

Proofs of Lemma D.2 (`lemma:minimum`): for every non-empty `IsNDLCF` function `h` and any
breakpoint chain `β` representing `h`, the duration function `Δ_h(t) = h(t) - t` attains its
minimum on `h.Dom`, that minimum equals the minimum of `y_k - x_k` across the breakpoints of `β`,
and the earliest minimizer in `h.Dom` equals the earliest abscissa of `β` attaining that minimum,
for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon, *KAYROS: An Anytime and
Exact Solver for the Time-Dependent Vehicle Routing Problem with Time Windows - Extended Version*
(`arXiv:2609.29597v3`).

## Main declarations

- `minDurationPFun`, `dispatchTimePFun`: infimum duration and earliest duration minimizer of a
  partial real function.
- `chainMinDuration`, `chainDispatchTime`: one-pass breakpoint readings of minimum duration and
  earliest minimizing abscissa on a chain `β`.
- `minDurationPFun_eq_chainMinDuration`, `dispatchTimePFun_eq_chainDispatchTime`: exact agreement
  between the function-level quantities and one-pass chain readings on any representing chain.
- `IsNDLCF.attains_minDuration_at_dispatchTime`: attainment of `minDurationPFun h` at
  `dispatchTimePFun h ∈ h.Dom`.
- `chainMinDuration_eq_of_selectedFun_eq`, `chainDispatchTime_eq_of_selectedFun_eq`:
  representation invariance across chains selecting the same function.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `lemma:minimum` (`app:taxonomy-proofs`, `subsec:taxonomy`): `minDurationPFun`,
    `dispatchTimePFun`, `chainMinDuration`, `chainDispatchTime`,
    `minDurationPFun_eq_chainMinDuration`, `dispatchTimePFun_eq_chainDispatchTime`,
    `IsNDLCF.attains_minDuration_at_dispatchTime`, `chainMinDuration_eq_of_selectedFun_eq`,
    `chainDispatchTime_eq_of_selectedFun_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2609_29597

private lemma linearInterp_eq_affine (p q : ℝ × ℝ) :
    ∃ c d : ℝ, ∀ t : ℝ, linearInterp p q t = c * t + d := by
  refine ⟨(q.2 - p.2) / (q.1 - p.1), p.2 - p.1 * ((q.2 - p.2) / (q.1 - p.1)), fun t ↦ ?_⟩
  rw [linearInterp_def]
  ring

/-- Minimum duration of a partial function `h`: `sInf { evalTotal h t - t | t ∈ h.Dom }`. -/
noncomputable def minDurationPFun (h : ℝ →. ℝ) : ℝ :=
  sInf (evalTotal (durationFun h) '' h.Dom)

theorem minDurationPFun_def (h : ℝ →. ℝ) :
    minDurationPFun h = sInf (evalTotal (durationFun h) '' h.Dom) := rfl

/-- Optimal dispatch time of `h`:
`sInf { t ∈ h.Dom | IsMinOn (evalTotal (durationFun h)) h.Dom t }`. -/
noncomputable def dispatchTimePFun (h : ℝ →. ℝ) : ℝ :=
  sInf { t ∈ h.Dom | IsMinOn (evalTotal (durationFun h)) h.Dom t }

theorem dispatchTimePFun_def (h : ℝ →. ℝ) :
    dispatchTimePFun h = sInf { t ∈ h.Dom | IsMinOn (evalTotal (durationFun h)) h.Dom t } := rfl

/-- Minimum duration of a breakpoint chain `β`: minimum of `p.2 - p.1` over `p ∈ β`,
defaulting to `0` when `β = []`. -/
noncomputable def chainMinDuration (β : List (ℝ × ℝ)) : ℝ :=
  match β with
  | [] => 0
  | p :: ps => ps.foldl (fun acc q ↦ min acc (q.2 - q.1)) (p.2 - p.1)

theorem chainMinDuration_def (β : List (ℝ × ℝ)) :
    chainMinDuration β =
      match β with
      | [] => 0
      | p :: ps => ps.foldl (fun acc q ↦ min acc (q.2 - q.1)) (p.2 - p.1) := rfl

@[simp, grind =] theorem chainMinDuration_nil : chainMinDuration [] = 0 := rfl

/-- Minimum abscissa `p.1` among breakpoints `p ∈ β` attaining `p.2 - p.1 = chainMinDuration β`,
defaulting to `0` when `β = []`. -/
noncomputable def chainDispatchTime (β : List (ℝ × ℝ)) : ℝ := by
  classical
  exact match β.filter fun p ↦ decide (p.2 - p.1 = chainMinDuration β) with
    | [] => 0
    | p :: ps => ps.foldl (fun acc q ↦ min acc q.1) p.1

theorem chainDispatchTime_def (β : List (ℝ × ℝ)) :
    chainDispatchTime β =
      match β.filter fun p ↦
          @Decidable.decide (p.2 - p.1 = chainMinDuration β) (Classical.propDecidable _) with
      | [] => 0
      | p :: ps => ps.foldl (fun acc q ↦ min acc q.1) p.1 := by
  unfold chainDispatchTime; congr

@[simp, grind =] theorem chainDispatchTime_nil : chainDispatchTime [] = 0 := by
  simp [chainDispatchTime_def]

private lemma foldl_min_eq_mem_le {α : Type*} (f : α → ℝ) (xs : List α) (init : ℝ) :
    (xs.foldl (fun acc x ↦ min acc (f x)) init ≤ init) ∧
      (∀ x ∈ xs, xs.foldl (fun acc x ↦ min acc (f x)) init ≤ f x) ∧
      ((xs.foldl (fun acc x ↦ min acc (f x)) init = init) ∨
        ∃ x ∈ xs, xs.foldl (fun acc x ↦ min acc (f x)) init = f x) := by
  induction xs generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h), Or.inl rfl⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (min init (f a))
    refine ⟨h1.trans (min_le_left _ _), fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hxa
      · exact h1.trans (min_le_right _ _)
      · exact h2 x hxa
    · rcases h3 with heq | ⟨x, hx, heq⟩
      · rcases min_choice init (f a) with hmin | hmin
        · exact Or.inl (heq.trans hmin)
        · exact Or.inr ⟨a, List.mem_cons_self, heq.trans hmin⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, heq⟩

private lemma chainMinDuration_le_of_mem {β : List (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ β) :
    chainMinDuration β ≤ p.2 - p.1 := by
  cases β with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons a as =>
    rcases List.mem_cons.1 hp with rfl | hpa
    · exact (foldl_min_eq_mem_le (fun q : ℝ × ℝ ↦ q.2 - q.1) as (p.2 - p.1)).1
    · exact (foldl_min_eq_mem_le (fun q : ℝ × ℝ ↦ q.2 - q.1) as (a.2 - a.1)).2.1 p hpa

private lemma exists_mem_eq_chainMinDuration {β : List (ℝ × ℝ)} (hne : β ≠ []) :
    ∃ p ∈ β, p.2 - p.1 = chainMinDuration β := by
  cases β with
  | nil => exact False.elim (hne rfl)
  | cons a as =>
    rcases (foldl_min_eq_mem_le (fun q : ℝ × ℝ ↦ q.2 - q.1) as (a.2 - a.1)).2.2 with
      heq | ⟨p, hp, heq⟩
    · exact ⟨a, List.mem_cons_self, heq.symm⟩
    · exact ⟨p, List.mem_cons_of_mem a hp, heq.symm⟩

private lemma affine_min_endpoint {p q : ℝ × ℝ} (hlt : p.1 < q.1) {t : ℝ}
    (ht : t ∈ Set.Icc p.1 q.1) :
    min (p.2 - p.1) (q.2 - q.1) ≤ linearInterp p q t - t := by
  obtain ⟨c, d, hcd⟩ := linearInterp_eq_affine p q
  have hp : p.2 = c * p.1 + d := by rw [← hcd p.1, linearInterp_self_left]
  have hq : q.2 = c * q.1 + d := by rw [← hcd q.1, linearInterp_self_right hlt.ne]
  rw [hcd t, hp, hq]
  rcases le_or_gt c 1 with hc | hc
  · exact (min_le_right _ _).trans (by nlinarith [ht.2])
  · exact (min_le_left _ _).trans (by nlinarith [ht.1])

/-- For any breakpoint chain `β` representing `h`, the minimum duration of `h` equals the minimum
of `p.2 - p.1` over `p ∈ β`, and is achieved at some breakpoint of `β`. -/
theorem minDurationPFun_eq_chainMinDuration {β : List (ℝ × ℝ)} {h : ℝ →. ℝ}
    (hrep : RepresentsChain β h) :
    minDurationPFun h = chainMinDuration β := by
  rw [← hrep.2]
  by_cases hne : β = []
  · subst hne; simp [minDurationPFun]
  · have hβ := hrep.1
    have hdom_eq : (selectedFun β).Dom =
        Set.Icc (β.head hne).1 (β.getLast hne).1 := dom_selectedFun_of_ne_nil hne
    have hach : ∀ p ∈ β, ∃ t ∈ (selectedFun β).Dom,
        evalTotal (durationFun (selectedFun β)) t ≤ p.2 - p.1 := by
      intro p hp
      have hp_dom : p.1 ∈ (selectedFun β).Dom := hdom_eq ▸ hβ.fst_mem_Icc hne hp
      refine ⟨p.1, hp_dom, ?_⟩
      rw [evalTotal_durationFun hp_dom]
      exact sub_le_sub_right (evalTotal_selectedFun_le_of_mem hβ hp) p.1
    obtain ⟨p₀, hp₀, hp₀_min⟩ := exists_mem_eq_chainMinDuration hne
    obtain ⟨t₀, ht₀_dom, ht₀_le⟩ := hach p₀ hp₀
    have hbdd : ∀ y ∈ evalTotal (durationFun (selectedFun β)) '' (selectedFun β).Dom,
        chainMinDuration β ≤ y := by
      rintro y ⟨t, ht, rfl⟩; rw [evalTotal_durationFun ht]
      obtain ⟨N, s, hs, _, hcells⟩ := exists_abscissa_subdivision hβ hne
      rw [hdom_eq] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · rw [evalTotal_selectedFun_head hβ hne]; exact chainMinDuration_le_of_mem (List.head_mem hne)
      · obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hat, ht.2⟩
        obtain ⟨_, _, p, q, hsplit, hp_eq, hq_eq, _, _, _, hIoc, _, _⟩ := hcells k
        rw [hIoc t hk]
        exact (le_min (chainMinDuration_le_of_mem (by simp [hsplit]))
          (chainMinDuration_le_of_mem (by simp [hsplit]))).trans
          (affine_min_endpoint (hp_eq ▸ hq_eq ▸ hs.apply_castSucc_lt_succ k)
            ⟨(hp_eq ▸ hk.1).le, hq_eq ▸ hk.2⟩)
    exact le_antisymm
      ((csInf_le ⟨chainMinDuration β, hbdd⟩ (Set.mem_image_of_mem _ ht₀_dom)).trans
        (ht₀_le.trans hp₀_min.le))
      (le_csInf ⟨evalTotal (durationFun (selectedFun β)) t₀, Set.mem_image_of_mem _ ht₀_dom⟩ hbdd)

/-- If two breakpoint chains represent the same partial function, their `chainMinDuration` values
agree. -/
theorem chainMinDuration_eq_of_selectedFun_eq {β₁ β₂ : List (ℝ × ℝ)}
    (h₁ : IsBreakpointChain β₁) (h₂ : IsBreakpointChain β₂)
    (heq : selectedFun β₁ = selectedFun β₂) :
    chainMinDuration β₁ = chainMinDuration β₂ := by
  rw [← minDurationPFun_eq_chainMinDuration ⟨h₁, rfl⟩,
    ← minDurationPFun_eq_chainMinDuration ⟨h₂, heq.symm⟩]

private lemma chainDispatchTime_spec (β : List (ℝ × ℝ)) :
    let F := β.filter fun p ↦ @Decidable.decide (p.2 - p.1 = chainMinDuration β)
      (Classical.propDecidable _)
    (F = [] → chainDispatchTime β = 0) ∧
      (∀ p₀ ∈ F, chainDispatchTime β ≤ p₀.1) ∧
      (F ≠ [] → ∃ p₀ ∈ F, p₀.1 = chainDispatchTime β) := by
  classical
  dsimp only
  rw [chainDispatchTime_def]
  cases hFs : β.filter (fun p ↦ @Decidable.decide (p.2 - p.1 = chainMinDuration β)
      (Classical.propDecidable _)) with
  | nil =>
    exact ⟨fun _ ↦ rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun h ↦ False.elim (h rfl)⟩
  | cons a as =>
    refine ⟨fun h ↦ False.elim (List.cons_ne_nil _ _ h), fun p₀ hp₀ ↦ ?_, fun _ ↦ ?_⟩
    · rcases List.mem_cons.1 hp₀ with rfl | hpa
      · exact (foldl_min_eq_mem_le (fun q : ℝ × ℝ ↦ q.1) as p₀.1).1
      · exact (foldl_min_eq_mem_le (fun q : ℝ × ℝ ↦ q.1) as a.1).2.1 p₀ hpa
    · rcases (foldl_min_eq_mem_le (fun q : ℝ × ℝ ↦ q.1) as a.1).2.2 with heq | ⟨q, hq, heq⟩
      · exact ⟨a, List.mem_cons_self, heq.symm⟩
      · exact ⟨q, List.mem_cons_of_mem a hq, heq.symm⟩

/-- For any breakpoint chain `β` representing `h`, `dispatchTimePFun h` equals
`chainDispatchTime β`, and for non-empty `β` it is attained in `h.Dom`. -/
theorem dispatchTimePFun_eq_chainDispatchTime {β : List (ℝ × ℝ)} {h : ℝ →. ℝ}
    (hrep : RepresentsChain β h) :
    dispatchTimePFun h = chainDispatchTime β := by
  rw [← hrep.2]
  classical
  by_cases hne : β = []
  · subst hne; simp [dispatchTimePFun]
  · have hβ := hrep.1
    have hdom_eq : (selectedFun β).Dom =
        Set.Icc (β.head hne).1 (β.getLast hne).1 := dom_selectedFun_of_ne_nil hne
    have hmin_eq := minDurationPFun_eq_chainMinDuration ⟨hβ, rfl⟩
    let d := chainMinDuration β
    let F := β.filter fun p ↦ @Decidable.decide (p.2 - p.1 = d) (Classical.propDecidable _)
    have hF_ne : F ≠ [] := by
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := exists_mem_eq_chainMinDuration hne
      intro hnil
      have : p₀ ∈ F := List.mem_filter.2 ⟨hp₀, decide_eq_true hp₀_eq⟩
      rw [hnil] at this; exact List.not_mem_nil this
    have hmin_le : ∀ t ∈ (selectedFun β).Dom, d ≤ evalTotal (durationFun (selectedFun β)) t := by
      intro t ht; dsimp only [d]; rw [← hmin_eq, minDurationPFun]
      exact csInf_le ⟨d, by
        rintro y ⟨u, hu, rfl⟩; rw [evalTotal_durationFun hu]
        obtain ⟨N, s, hs, _, hcells⟩ := exists_abscissa_subdivision hβ hne
        rw [hdom_eq] at hu
        rcases eq_or_lt_of_le hu.1 with rfl | hau
        · rw [evalTotal_selectedFun_head hβ hne]
          exact chainMinDuration_le_of_mem (List.head_mem hne)
        · obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hau, hu.2⟩
          obtain ⟨_, _, p, q, hsplit, hp_eq, hq_eq, _, _, _, hIoc, _, _⟩ := hcells k
          rw [hIoc u hk]
          exact (le_min (chainMinDuration_le_of_mem (by simp [hsplit]))
            (chainMinDuration_le_of_mem (by simp [hsplit]))).trans
            (affine_min_endpoint (hp_eq ▸ hq_eq ▸ hs.apply_castSucc_lt_succ k)
              ⟨(hp_eq ▸ hk.1).le, hq_eq ▸ hk.2⟩)⟩
        (Set.mem_image_of_mem _ ht)
    have hmem_F_attains : ∀ p ∈ F, p.1 ∈ (selectedFun β).Dom ∧
        IsMinOn (evalTotal (durationFun (selectedFun β))) (selectedFun β).Dom p.1 := by
      intro p hp
      have hp_mem : p ∈ β := (List.mem_filter.1 hp).1
      have hp_eq : p.2 - p.1 = d := of_decide_eq_true (List.mem_filter.1 hp).2
      have hp_dom : p.1 ∈ (selectedFun β).Dom := hdom_eq ▸ hβ.fst_mem_Icc hne hp_mem
      refine ⟨hp_dom, fun t ht ↦ ?_⟩
      rw [evalTotal_durationFun hp_dom]
      exact (sub_le_sub_right (evalTotal_selectedFun_le_of_mem hβ hp_mem) p.1).trans
        (hp_eq.symm ▸ hmin_le t ht)
    have hspec := chainDispatchTime_spec β
    have hcdt_le_F : ∀ q ∈ F, chainDispatchTime β ≤ q.1 := fun q hq ↦ hspec.2.1 q hq
    obtain ⟨p₀, hp₀_F, hp₀_eq⟩ := hspec.2.2 hF_ne
    obtain ⟨hp₀_dom, hp₀_min⟩ := hmem_F_attains p₀ hp₀_F
    have hle_cdt : dispatchTimePFun (selectedFun β) ≤ chainDispatchTime β := by
      rw [← hp₀_eq, dispatchTimePFun]
      refine csInf_le ⟨(β.head hne).1, fun t ht ↦ ?_⟩ ⟨hp₀_dom, hp₀_min⟩
      rw [hdom_eq] at ht; exact ht.1.1
    have hge_cdt : chainDispatchTime β ≤ dispatchTimePFun (selectedFun β) := by
      rw [dispatchTimePFun]
      refine le_csInf ⟨p₀.1, hp₀_dom, hp₀_min⟩ fun t ⟨ht_dom, ht_min⟩ ↦ ?_
      have ht_val : evalTotal (durationFun (selectedFun β)) t = d := by
        refine le_antisymm ?_ (hmin_le t ht_dom)
        have hle_p₀ : evalTotal (durationFun (selectedFun β)) t ≤
            evalTotal (durationFun (selectedFun β)) p₀.1 := ht_min hp₀_dom
        rw [evalTotal_durationFun hp₀_dom] at hle_p₀
        have hp₀_d : p₀.2 - p₀.1 = d := of_decide_eq_true (List.mem_filter.1 hp₀_F).2
        exact hle_p₀.trans
          ((sub_le_sub_right (evalTotal_selectedFun_le_of_mem hβ (List.mem_filter.1 hp₀_F).1)
            p₀.1).trans hp₀_d.le)
      rw [evalTotal_durationFun ht_dom] at ht_val
      obtain ⟨N, s, hs, _, hcells⟩ := exists_abscissa_subdivision hβ hne
      have ht_Icc : t ∈ Set.Icc (β.head hne).1 (β.getLast hne).1 := hdom_eq ▸ ht_dom
      rcases eq_or_lt_of_le ht_Icc.1 with rfl | hat
      · rw [evalTotal_selectedFun_head hβ hne] at ht_val
        exact hcdt_le_F (β.head hne) (List.mem_filter.2 ⟨List.head_mem hne, decide_eq_true ht_val⟩)
      · obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hat, ht_Icc.2⟩
        obtain ⟨_, _, p, q, hsplit, hp_eq, hq_eq, _, _, _, hIoc, _, _⟩ := hcells k
        rw [hIoc t hk] at ht_val
        have hp_lt_q : p.1 < q.1 := hp_eq ▸ hq_eq ▸ hs.apply_castSucc_lt_succ k
        obtain ⟨c, e, hce⟩ := linearInterp_eq_affine p q
        have hp_ce : p.2 = c * p.1 + e := by rw [← hce p.1, linearInterp_self_left]
        have hq_ce : q.2 = c * q.1 + e := by rw [← hce q.1, linearInterp_self_right hp_lt_q.ne]
        rw [hce t] at ht_val
        have hp_d : d ≤ p.2 - p.1 := chainMinDuration_le_of_mem (by simp [hsplit])
        have hq_d : d ≤ q.2 - q.1 := chainMinDuration_le_of_mem (by simp [hsplit])
        have hp_le_t : p.1 ≤ t := (hp_eq ▸ hk.1).le; have ht_le_q : t ≤ q.1 := hq_eq ▸ hk.2
        rcases lt_trichotomy c 1 with hlt1 | rfl | hgt1
        · have hqt : t = q.1 := by nlinarith
          have hqd : q.2 - q.1 = d := by rw [← hqt, ← ht_val, hq_ce, hqt]
          exact hqt ▸ hcdt_le_F q (List.mem_filter.2 ⟨by simp [hsplit], decide_eq_true hqd⟩)
        · have hpd : p.2 - p.1 = d := by rw [← ht_val, hp_ce]; ring
          exact (hcdt_le_F p
            (List.mem_filter.2 ⟨by simp [hsplit], decide_eq_true hpd⟩)).trans hp_le_t
        · have hpt : t = p.1 := by nlinarith
          exact False.elim ((hp_eq ▸ hk.1).ne hpt.symm)
    exact le_antisymm hle_cdt hge_cdt

/-- For any non-empty `IsNDLCF` partial function `h`, `minDurationPFun h` and `dispatchTimePFun h`
are attained at `dispatchTimePFun h ∈ h.Dom`. -/
theorem IsNDLCF.attains_minDuration_at_dispatchTime {h : ℝ →. ℝ} (hh : IsNDLCF h)
    (hne : h.Dom.Nonempty) :
    dispatchTimePFun h ∈ h.Dom ∧
      evalTotal (durationFun h) (dispatchTimePFun h) = minDurationPFun h := by
  classical
  have hrep := representsChain_canonicalChain hh
  have hne_c : canonicalChain h ≠ [] := fun hnil ↦
    hne.ne_empty ((canonicalChain_eq_nil_iff hh).1 hnil ▸ dom_emptyPFun)
  have hβ := hrep.1
  let d := chainMinDuration (canonicalChain h)
  let F := (canonicalChain h).filter fun p ↦
    @Decidable.decide (p.2 - p.1 = d) (Classical.propDecidable _)
  have hF_ne : F ≠ [] := by
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := exists_mem_eq_chainMinDuration hne_c
    intro hnil
    have : p₀ ∈ F := List.mem_filter.2 ⟨hp₀, decide_eq_true hp₀_eq⟩
    rw [hnil] at this; exact List.not_mem_nil this
  obtain ⟨p₀, hp₀_F, hp₀_eq⟩ := (chainDispatchTime_spec (canonicalChain h)).2.2 hF_ne
  have hp₀_mem := (List.mem_filter.1 hp₀_F).1
  have hp₀_d : p₀.2 - p₀.1 = d := of_decide_eq_true (List.mem_filter.1 hp₀_F).2
  have hp₀_dom : p₀.1 ∈ h.Dom := by
    rw [← hrep.2, dom_selectedFun_of_ne_nil hne_c]; exact hβ.fst_mem_Icc hne_c hp₀_mem
  rw [dispatchTimePFun_eq_chainDispatchTime hrep, minDurationPFun_eq_chainMinDuration hrep]
  refine ⟨hp₀_eq ▸ hp₀_dom, ?_⟩
  rw [← hp₀_eq, evalTotal_durationFun hp₀_dom]
  refine le_antisymm ?_ ?_
  · have hle_p₀ := sub_le_sub_right (evalTotal_selectedFun_le_of_mem hβ hp₀_mem) p₀.1
    rw [hrep.2] at hle_p₀
    exact hle_p₀.trans hp₀_d.le
  · have hmin_eq := minDurationPFun_eq_chainMinDuration hrep
    rw [← hmin_eq, minDurationPFun]
    exact csInf_le ⟨d, by
      rintro y ⟨t, ht, rfl⟩; rw [← hrep.2] at ht ⊢; rw [evalTotal_durationFun ht]
      obtain ⟨N, s, hs, _, hcells⟩ := exists_abscissa_subdivision hβ hne_c
      rw [dom_selectedFun_of_ne_nil hne_c] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · rw [evalTotal_selectedFun_head hβ hne_c]
        exact chainMinDuration_le_of_mem (List.head_mem hne_c)
      · obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hat, ht.2⟩
        obtain ⟨_, _, p, q, hsplit, hp_eq, hq_eq, _, _, _, hIoc, _, _⟩ := hcells k
        rw [hIoc t hk]
        exact (le_min (chainMinDuration_le_of_mem (by simp [hsplit]))
          (chainMinDuration_le_of_mem (by simp [hsplit]))).trans
          (affine_min_endpoint (hp_eq ▸ hq_eq ▸ hs.apply_castSucc_lt_succ k)
            ⟨(hp_eq ▸ hk.1).le, hq_eq ▸ hk.2⟩)⟩
      ⟨p₀.1, hp₀_dom, evalTotal_durationFun hp₀_dom⟩

/-- If two breakpoint chains represent the same partial function, their `chainDispatchTime` values
agree. -/
theorem chainDispatchTime_eq_of_selectedFun_eq {β₁ β₂ : List (ℝ × ℝ)}
    (h₁ : IsBreakpointChain β₁) (h₂ : IsBreakpointChain β₂)
    (heq : selectedFun β₁ = selectedFun β₂) :
    chainDispatchTime β₁ = chainDispatchTime β₂ := by
  rw [← dispatchTimePFun_eq_chainDispatchTime ⟨h₁, rfl⟩,
    ← dispatchTimePFun_eq_chainDispatchTime ⟨h₂, heq.symm⟩]


end Papers.arxiv_2609_29597
