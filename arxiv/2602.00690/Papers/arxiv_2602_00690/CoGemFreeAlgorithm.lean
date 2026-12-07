module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2602_00690.CanonicalGenerators
public import Papers.arxiv_2602_00690.CographAlgorithm

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Papers.arxiv_2602_00690.CanonicalOptPlan
import Papers.arxiv_2602_00690.GraphObservations

/-!
# Polynomial-Time Miniature Painting on Co-Gem-Free Graphs (`arXiv:2602.00690v1`, Section 5)

This module proves Lemmas 10, 12, and 13 (`lem:heads`, `lem:tails`, `lem:heads_and_tails`),
defines Algorithm 1 (`alg:co-gem`), and proves Theorem 14 (`thm:main_result`) of Rosenke and
Scheibner (`arXiv:2602.00690v1`).

## Main definitions

* `solveCoGemFree`: Algorithm 1 (`alg:co-gem`), computing an optimal painting plan for any nonempty
  co-gem-free graph instance in polynomial time.

## Main results

* `lem_tails`: Lemma 12 (`lem:tails`) — `generateTails` contains every maximal `(12, ≺)`-canonical
  tail of length-`s` plans using template colors for any color ordering `≺`.
* `lem_heads_and_tails`: Lemma 13 (`lem:heads_and_tails`) — `generateHeadsAndTailsWithOrder`
  produces the exact set `P_s` of maximal `(12, ≺)`-canonical plans of length `s` using template
  colors for any color ordering `≺` (with `<` specialization `lem_heads_and_tails_lt`).
* `lem_heads`: Lemma 10 (`lem:heads`) — `generateHeadsWithOrder` produces the exact set `H_s` of
  `(12, ≺)`-canonical heads of length-`s` plans using template colors for any color ordering `≺`.
* `computableInPolyTime_solveCoGemFree`, `isOptimalPlan_solveCoGemFree`, `thm_main_result`:
  Theorem 14 (`thm:main_result`) — Algorithm 1 runs in polynomial time, outputs an optimal painting
  plan on every nonempty co-gem-free graph, and places co-gem-free **Miniature Painting** in
  `Cslib.Complexity.P encPaintingDecisionInstance`.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Correctness of Lemmas 12, 13, and 10 -/

section GeneratorCorrectness

/-- Adding a vertex `v` with a neighbor in `A` to a painting area `A` yields a painting area. -/
private theorem isPaintingArea_insert_of_adj {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hA : IsPaintingArea G A) {u v : V} (hu : u ∈ A) (hadj : G.Adj u v) :
    IsPaintingArea G (insert v A) := by
  rw [isPaintingArea_iff]
  refine ⟨⟨u, Set.mem_insert_of_mem v hu⟩, fun x y ↦ ?_⟩
  have hreach_u : ∀ z : ↑(insert v A), (G.induce (insert v A)).Reachable
      ⟨u, Set.mem_insert_of_mem v hu⟩ z := by
    rintro ⟨z, hz | hzA⟩
    · subst z
      have hadj' : (G.induce (insert v A)).Adj ⟨u, Set.mem_insert_of_mem v hu⟩
          ⟨v, Set.mem_insert v A⟩ := hadj
      exact hadj'.reachable
    · obtain ⟨p⟩ := hA.preconnected ⟨u, hu⟩ ⟨z, hzA⟩
      let f : G.induce A →g G.induce (insert v A) :=
        ⟨fun q ↦ ⟨q.1, Set.mem_insert_of_mem v q.2⟩, fun h ↦ h⟩
      exact ⟨p.map f⟩
  exact (hreach_u x).symm.trans (hreach_u y)

/-- In a connected induced subgraph `G[B]`, if `A ⊆ B` contains `a` and excludes `b ∈ B`, then
some `v ∈ B \ A` is adjacent in `G` to some `u ∈ A`. -/
private theorem exists_adj_boundary {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : A ⊆ B) (hBpre : (G.induce B).Preconnected) {a b : V} (ha : a ∈ A) (hbB : b ∈ B)
    (hbA : b ∉ A) : ∃ u ∈ A, ∃ v ∈ B, v ∉ A ∧ G.Adj u v := by
  obtain ⟨p⟩ := hBpre ⟨a, hAB ha⟩ ⟨b, hbB⟩
  have hwalk : ∀ {x y : B} (q : (G.induce B).Walk x y), x.1 ∈ A → y.1 ∉ A →
      ∃ u ∈ A, ∃ v ∈ B, v ∉ A ∧ G.Adj u v := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact (hy hx).elim
    | @cons x y z hxy q' ih =>
      intro hx hz
      by_cases hyA : y.1 ∈ A
      · exact ih hyA hz
      · exact ⟨x.1, hx, y.1, y.2, hyA, hxy⟩
  exact hwalk p ha hbA

/-- **Lemma 12 (`lem:tails`)**: `generateTails` runs in polynomial time
(`computableInPolyTime_generateTails`) and produces a superset `T_s` containing the tail
`planTail 12 P` of every maximal `(12, r)`-canonical painting plan `P` of length `s` whose stroke
colors occur in `inst.template`, for any color relation `r`. -/
theorem lem_tails (inst : PaintingInstance) (s : ℕ) (r : ℕ → ℕ → Prop) :
    ∀ P : List (Stroke {v // v ∈ inst.graph.vertices} ℕ),
      P.length = s →
      (∀ σ ∈ P, σ.color ∈ Set.range inst.template) →
      IsMaximalTwelveCanonical inst.graph.induced inst.template r P →
      ∃ T ∈ generateTails inst s, decodePlan inst.graph T = planTail 12 P := by
  intro P hPlen hPcols hmax12
  obtain ⟨D, _, hmax⟩ := isMaximalTwelveCanonical_iff.mp hmax12
  obtain ⟨hcan, hnomore⟩ := isMaximalCanonical_iff.mp hmax
  obtain ⟨hplan, hDarea, hDdom, hhead_area, hhead_ord⟩ := isCanonicalPlan_iff.mp hcan
  set m := min s 12
  have hm_le : m ≤ 12 := Nat.min_le_right s 12
  have htail_len : (planTail 12 P).length = m := by rw [length_planTail, hPlen]
  let cs : List ℕ := (planTail 12 P).map Stroke.color
  have hcs_len : cs.length = m := by simp [cs, htail_len]
  have hcs_mem : cs ∈ listPow m (usedColorsSorted inst) := by
    rw [mem_listPow_iff]
    refine ⟨hcs_len, fun c hc ↦ ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hc
    rw [mem_usedColorsSorted_iff]
    exact hPcols σ (List.mem_of_mem_drop hσ)
  classical
  let pickSeed (σ : Stroke {v // v ∈ inst.graph.vertices} ℕ) : ℕ :=
    if h : σ.area.Nonempty then h.choose.1 else 0
  let vs : List ℕ := (planTail 12 P).map pickSeed
  have hvs_len : vs.length = m := by simp [vs, htail_len]
  have hvs_spec : ∀ j (hj : j < m),
      ∃ hmem : vs[j]'(by omega) ∈ inst.graph.vertices,
        (⟨vs[j]'(by omega), hmem⟩ : {v // v ∈ inst.graph.vertices}) ∈
          ((planTail 12 P)[j]'(by omega)).area := by
    intro j hj
    have hj_tail : j < (planTail 12 P).length := by rw [htail_len]; exact hj
    have hσ_mem : (planTail 12 P)[j]'hj_tail ∈ P :=
      List.mem_of_mem_drop (List.getElem_mem hj_tail)
    have hne : ((planTail 12 P)[j]'hj_tail).area.Nonempty :=
      (hplan.area_isPaintingArea hσ_mem).nonempty
    refine ⟨?_, ?_⟩
    · simp only [vs, List.getElem_map, pickSeed, hne, ↓reduceDIte]
      exact hne.choose.2
    · simp only [vs, List.getElem_map, pickSeed, hne, ↓reduceDIte]
      exact hne.choose_spec
  have hvs_mem : vs ∈ listPow m inst.graph.distinctVertices := by
    rw [mem_listPow_iff]
    refine ⟨hvs_len, fun v hv ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨hmem, _⟩ := hvs_spec j (by omega)
    exact inst.graph.mem_distinctVertices.mpr hmem
  let pairs := cs.zip vs
  have hpairs_len : pairs.length = m := by simp [pairs, hcs_len, hvs_len]
  let T := buildTailRec inst 12 pairs
  have hT_mem : T ∈ generateTails inst s :=
    mem_generateTails_iff.mpr ⟨cs, hcs_mem, vs, hvs_mem, rfl⟩
  refine ⟨T, hT_mem, ?_⟩
  have hT_len : T.length = m := by rw [length_buildTailRec (by omega), hpairs_len]
  -- Unified backward strong induction on `d = m - 1 - j`.
  have hback : ∀ d : ℕ, ∀ j : ℕ, (hj : j < m) → m - 1 - j = d →
      (decodePlan inst.graph T)[j]'(by simp [hT_len, hj]) = (planTail 12 P)[j]'(by omega) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hj hdj
      have hsucc_eq : ∀ k (hk : k < m), j < k →
          (decodePlan inst.graph T)[k]'(by simp [hT_len, hk]) = (planTail 12 P)[k]'(by omega) :=
        fun k hk hjk ↦ ih (m - 1 - k) (by omega) k hk rfl
      obtain ⟨hcolT, hareaT⟩ := buildTailRec_getElem (inst := inst) (k := 12) (pairs := pairs)
        (by omega) j (by omega)
      have hpair_eq : pairs[j]'(by omega) =
          (((planTail 12 P)[j]'(by omega)).color, vs[j]'(by omega)) := by
        simp [pairs, cs, List.getElem_zip]
      have hcol_eq : (T[j]'(by omega)).2 = ((planTail 12 P)[j]'(by omega)).color := by
        simpa [hpair_eq] using hcolT
      rw [decodePlan_getElem]
      ext v
      · rw [decodeStroke_area]
        change v.1 ∈ ((buildTailRec inst 12 pairs)[j]'(by
          have : (buildTailRec inst 12 pairs).length = m := hT_len; omega)).1 ↔ _
        rw [hareaT, hpair_eq, mem_bfsVerts_iff]
        set i := P.length - 12 + j
        have hi_lt : i < P.length := by omega
        have hi_tail : (planTail 12 P)[j]'(by omega) = P[i] := by rw [planTail_getElem]
        have hcol_pi : ((planTail 12 P)[j]'(by omega)).color = P[i].color := by rw [hi_tail]
        have harea_pi : ((planTail 12 P)[j]'(by omega)).area = P[i].area := by rw [hi_tail]
        rw [hcol_pi, harea_pi]
        set allowed := inst.graph.distinctVertices.filter fun u ↦
          decide (templateColor inst u = P[i].color) ||
            (T.drop (j + 1)).any fun σ ↦ σ.1.contains u
        have hmem_allowed : ∀ x : {y // y ∈ inst.graph.vertices},
            x.1 ∈ allowed ↔
              inst.template x = P[i].color ∨
                ∃ l, ∃ (_ : l < P.length), i < l ∧ x ∈ P[l].area := by
          intro x
          simp only [allowed, List.mem_filter, inst.graph.mem_distinctVertices.mpr x.2, true_and,
            Bool.or_eq_true, decide_eq_true_eq, templateColor_eq_template inst x, List.any_eq_true,
            List.contains_iff_mem]
          refine or_congr_right ⟨?_, ?_⟩
          · rintro ⟨σ, hσ, hxσ⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hσ
            rw [List.length_drop] at hr
            rw [List.getElem_drop] at hxσ
            have hk : j + 1 + r < m := by omega
            have hEq_k := hsucc_eq (j + 1 + r) hk (by omega)
            refine ⟨P.length - 12 + (j + 1 + r), by omega, by omega, ?_⟩
            have hmem_dec :
                x ∈ ((decodePlan inst.graph T)[j + 1 + r]'(by simp [hT_len, hk])).area := by
              rw [decodePlan_getElem, decodeStroke_area]
              exact hxσ
            rw [hEq_k, planTail_getElem] at hmem_dec
            exact hmem_dec
          · rintro ⟨l, hl, hil, hxl⟩
            set k := l - (P.length - 12)
            have hkm : k < m := by omega
            have hjk : j < k := by omega
            have hEq_k := hsucc_eq k hkm hjk
            have hkl : P.length - 12 + k = l := by omega
            have hxk_tail : x ∈ ((planTail 12 P)[k]'(by omega)).area := by
              rw [planTail_getElem]
              simpa [hkl] using hxl
            rw [← hEq_k] at hxk_tail
            have hxk_T : x.1 ∈ (T[k]'(by omega)).1 := by
              rw [decodePlan_getElem, decodeStroke_area] at hxk_tail
              exact hxk_tail
            refine ⟨T[k]'(by omega), ?_, hxk_T⟩
            have hr : k - (j + 1) < (T.drop (j + 1)).length := by
              rw [List.length_drop]; omega
            have hget : (T.drop (j + 1))[k - (j + 1)] = T[k]'(by omega) := by
              rw [List.getElem_drop]; congr 1; omega
            rw [← hget]
            exact List.getElem_mem hr
        have hPi_sub : ∀ x ∈ P[i].area, x.1 ∈ allowed := by
          intro x hx
          rw [hmem_allowed]
          by_cases hover : ∃ l, ∃ (_ : l < P.length), i < l ∧ x ∈ P[l].area
          · exact Or.inr hover
          · left
            push Not at hover
            have h1 := congrFun hplan.applyPlan_eq x
            have h2 : applyPlan P emptyPainting x = some P[i].color :=
              applyPlan_eq_some_of_last hi_lt hx (fun l hl hlt ↦ hover l hl hlt)
            exact Option.some.inj (h1.symm.trans h2)
        obtain ⟨hseedG, hseed_mem⟩ := hvs_spec j hj
        rw [harea_pi] at hseed_mem
        set seed : {y // y ∈ inst.graph.vertices} := ⟨vs[j]'(by omega), hseedG⟩
        constructor
        · rintro ⟨_, _, _, _, hreach⟩
          by_contra hv_not
          obtain ⟨p⟩ := hreach
          have hstep : ∀ {a b : {x : {y // y ∈ inst.graph.vertices} | x.1 ∈ allowed}}
              (q : (inst.graph.induced.induce {x | x.1 ∈ allowed}).Walk a b),
              a.1 ∈ P[i].area → b.1 ∉ P[i].area →
              ∃ u ∈ P[i].area, ∃ w : {y // y ∈ inst.graph.vertices},
                w.1 ∈ allowed ∧ w ∉ P[i].area ∧ inst.graph.induced.Adj u w := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact (hb ha).elim
            | @cons a b c hab q' ihq =>
              intro ha hc
              by_cases hbA : b.1 ∈ P[i].area
              · exact ihq hbA hc
              · exact ⟨a.1, ha, b.1, b.2, hbA, hab⟩
          obtain ⟨u, huA, w, hwAllow, hwNot, hadj⟩ := hstep p hseed_mem hv_not
          have harea_ins : IsPaintingArea inst.graph.induced (insert w P[i].area) :=
            isPaintingArea_insert_of_adj (hplan.area_isPaintingArea (List.getElem_mem hi_lt))
              huA hadj
          have hcan_ins : IsCanonicalPlan inst.graph.induced inst.template D 12 r
              (P.set i ⟨insert w P[i].area, P[i].color⟩) := by
            rw [isCanonicalPlan_iff]
            refine ⟨isPaintingPlan_iff.mpr ⟨by simp [hplan.ne_nil], ?_, ?_⟩, hDarea, hDdom,
              ?_, ?_⟩
            · intro σ hσ
              obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hσ
              rw [List.length_set] at hj'
              rw [List.getElem_set]
              split_ifs with hEq
              · subst hEq; exact harea_ins
              · exact hplan.area_isPaintingArea (List.getElem_mem hj')
            · funext z
              rw [totalPainting_apply]
              by_cases hzw : z = w
              · subst hzw
                rcases (hmem_allowed z).mp hwAllow with htz | ⟨l₀, hl₀, hil₀, hzl₀⟩
                · by_cases hover : ∃ l, ∃ (_ : l < P.length), i < l ∧ z ∈ P[l].area
                  · obtain ⟨l, hl, hzl, hlast, hcol_l⟩ :=
                      exists_last_stroke_of_applyPlan_eq_some (congrFun hplan.applyPlan_eq z)
                    obtain ⟨l₁, hl₁, hil₁, hzl₁⟩ := hover
                    have hli : i < l := by
                      by_contra hle_l
                      exact hlast l₁ hl₁ (by omega) hzl₁
                    refine (applyPlan_eq_some_of_last (i := l) (by simp [hl]) ?_ ?_).trans ?_
                    · rw [List.getElem_set_ne (by omega)]; exact hzl
                    · intro r hr hlr
                      rw [List.length_set] at hr
                      rw [List.getElem_set_ne (by omega)]
                      exact hlast r hr hlr
                    · rw [List.getElem_set_ne (by omega)]; exact congrArg some hcol_l
                  · push Not at hover
                    refine (applyPlan_eq_some_of_last (i := i) (by simp [hi_lt]) ?_ ?_).trans ?_
                    · simp [List.getElem_set_self]
                    · intro r hr hlr
                      rw [List.length_set] at hr
                      rw [List.getElem_set_ne (by omega)]
                      exact hover r hr hlr
                    · simp [List.getElem_set_self, htz]
                · obtain ⟨l, hl, hzl, hlast, hcol_l⟩ :=
                    exists_last_stroke_of_applyPlan_eq_some (congrFun hplan.applyPlan_eq z)
                  have hli : i < l := by
                    by_contra hle_l
                    exact hlast l₀ hl₀ (by omega) hzl₀
                  refine (applyPlan_eq_some_of_last (i := l) (by simp [hl]) ?_ ?_).trans ?_
                  · rw [List.getElem_set_ne (by omega)]; exact hzl
                  · intro r hr hlr
                    rw [List.length_set] at hr
                    rw [List.getElem_set_ne (by omega)]
                    exact hlast r hr hlr
                  · rw [List.getElem_set_ne (by omega)]; exact congrArg some hcol_l
              · obtain ⟨l, hl, hzl, hlast, hcol_l⟩ :=
                  exists_last_stroke_of_applyPlan_eq_some (congrFun hplan.applyPlan_eq z)
                refine (applyPlan_eq_some_of_last (i := l) (by simp [hl]) ?_ ?_).trans ?_
                · rw [List.getElem_set]; split_ifs with hEq
                  · subst hEq; exact Set.mem_insert_of_mem w hzl
                  · exact hzl
                · intro r hr hlr
                  rw [List.length_set] at hr
                  rw [List.getElem_set]
                  split_ifs with hEq
                  · subst hEq
                    rintro (rfl | hzA)
                    · exact hzw rfl
                    · exact hlast i hr hlr hzA
                  · exact hlast r hr hlr
                · rw [List.getElem_set]; split_ifs with hEq
                  · subst hEq; exact congrArg some hcol_l
                  · exact congrArg some hcol_l
            · intro l hl
              rw [List.length_set] at hl
              rw [List.getElem_set_ne (by omega)]
              exact hhead_area l hl
            · intro l₁ l₂ hl₁ hl₂ hlt
              rw [List.length_set] at hl₁ hl₂
              rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
              exact hhead_ord l₁ l₂ hl₁ hl₂ hlt
          exact hnomore i hi_lt w hwNot hcan_ins
        · intro hvA
          refine ⟨hseedG, v.2, hPi_sub seed hseed_mem, hPi_sub v hvA, ?_⟩
          obtain ⟨p⟩ := (hplan.area_isPaintingArea (List.getElem_mem hi_lt)).preconnected
            ⟨seed, hseed_mem⟩ ⟨v, hvA⟩
          let f : inst.graph.induced.induce P[i].area →g
              inst.graph.induced.induce {x | x.1 ∈ allowed} :=
            ⟨fun q ↦ ⟨q.1, hPi_sub q.1 q.2⟩, fun h ↦ h⟩
          exact ⟨p.map f⟩
      · rw [decodeStroke_color]
        exact hcol_eq
  refine List.ext_getElem (by simp [hT_len, htail_len]) fun j hj₁ hj₂ ↦ ?_
  have hjm : j < m := by omega
  exact hback (m - 1 - j) j hjm rfl

/-- Any list that is pairwise related under an asymmetric relation on `S` is duplicate-free. -/
private theorem nodup_of_pairwise_asym {α : Type*} {r : α → α → Prop} {S : Set α} {l : List α}
    (hl_sub : ∀ x ∈ l, x ∈ S) (hl_pw : l.Pairwise r)
    (hr : ∀ a ∈ S, ∀ b ∈ S, r a b → ¬ r b a) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hl_pw
    refine List.nodup_cons.mpr ⟨fun ha_in ↦ ?_,
      ih (fun x hx ↦ hl_sub x (List.mem_cons_of_mem _ hx)) has⟩
    have haS : a ∈ S := hl_sub a List.mem_cons_self
    exact hr a haS a haS (ha a ha_in) (ha a ha_in)

/-- Insert `x` into a list ordered by `r` (used in `exists_colorOrder_list`). -/
private def insertColorOrder (r : ℕ → ℕ → Prop) [DecidableRel r] (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if r x y then x :: y :: ys else y :: insertColorOrder r x ys

private theorem mem_insertColorOrder {r : ℕ → ℕ → Prop} [DecidableRel r] (x : ℕ)
    (l : List ℕ) (z : ℕ) : z ∈ insertColorOrder r x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertColorOrder]
  | cons y ys ih =>
    dsimp only [insertColorOrder]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]
      tauto

private theorem length_insertColorOrder {r : ℕ → ℕ → Prop} [DecidableRel r] (x : ℕ)
    (l : List ℕ) : (insertColorOrder r x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertColorOrder]
  | cons y ys ih =>
    dsimp only [insertColorOrder]
    split_ifs <;> simp [ih]

/-- Any transitive trichotomous relation `r` on the template colors `Set.range inst.template` (in
particular, any strict total order) is represented by an ordering list `ord : List ℕ` of length
`(usedColorsSorted inst).length`. -/
theorem exists_colorOrder_list (inst : PaintingInstance) (r : ℕ → ℕ → Prop)
    (hr_trans : ∀ a ∈ Set.range inst.template, ∀ b ∈ Set.range inst.template,
      ∀ c ∈ Set.range inst.template, r a b → r b c → r a c)
    (hr_total : ∀ a ∈ Set.range inst.template, ∀ b ∈ Set.range inst.template,
      a ≠ b → r a b ∨ r b a) :
    ∃ ord : List ℕ,
      (∀ c, c ∈ ord ↔ c ∈ Set.range inst.template) ∧
      ord.Pairwise r ∧
      ord.length = (usedColorsSorted inst).length := by
  classical
  have hins_pw : ∀ {x : ℕ} {l : List ℕ},
      x ∈ Set.range inst.template →
      (∀ y ∈ l, y ∈ Set.range inst.template) →
      x ∉ l → l.Pairwise r → (insertColorOrder r x l).Pairwise r := by
    intro x l hxS hlS hxnot hpw
    induction l with
    | nil => simp [insertColorOrder]
    | cons y ys ih =>
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hpw
      have hyS : y ∈ Set.range inst.template := hlS y List.mem_cons_self
      have hysS : ∀ z ∈ ys, z ∈ Set.range inst.template :=
        fun z hz ↦ hlS z (List.mem_cons_of_mem _ hz)
      have hxny : x ≠ y := fun h ↦ hxnot (h ▸ List.mem_cons_self)
      have hx_notin : x ∉ ys := fun h ↦ hxnot (List.mem_cons_of_mem _ h)
      dsimp only [insertColorOrder]
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, hpw⟩
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hxy
        · exact hr_trans x hxS y hyS z (hysS z hzys) hxy (hy z hzys)
      · have hyx : r y x := (hr_total x hxS y hyS hxny).resolve_left hxy
        refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hysS hx_notin hys⟩
        rcases (mem_insertColorOrder x ys z).mp hz with rfl | hzys
        · exact hyx
        · exact hy z hzys
  have hbuild : ∀ l : List ℕ, l.Nodup → (∀ c ∈ l, c ∈ Set.range inst.template) →
      ∃ ord : List ℕ, (∀ c, c ∈ ord ↔ c ∈ l) ∧ ord.Pairwise r ∧ ord.length = l.length := by
    intro l hnd hsub
    induction l with
    | nil => exact ⟨[], by simp, List.Pairwise.nil, rfl⟩
    | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hxs_sub : ∀ c ∈ xs, c ∈ Set.range inst.template :=
        fun c hc ↦ hsub c (List.mem_cons_of_mem _ hc)
      obtain ⟨ord', hord'_mem, hord'_pw, hord'_len⟩ := ih hxs_nd hxs_sub
      refine ⟨insertColorOrder r x ord', fun c ↦ ?_, hins_pw (hsub x List.mem_cons_self)
        (fun y hy ↦ hxs_sub y ((hord'_mem y).mp hy)) (fun h ↦ hx_not ((hord'_mem x).mp h))
        hord'_pw, by rw [length_insertColorOrder, hord'_len]; rfl⟩
      rw [mem_insertColorOrder, List.mem_cons, hord'_mem]
  obtain ⟨ord, hmem, hpw, hlen⟩ := hbuild (usedColorsSorted inst) (nodup_usedColorsSorted inst)
    (fun c hc ↦ (mem_usedColorsSorted_iff inst c).mp hc)
  exact ⟨ord, fun c ↦ (hmem c).trans (mem_usedColorsSorted_iff inst c), hpw, hlen⟩

/-- **Lemma 13 (`lem:heads_and_tails`)**: `generateHeadsAndTailsWithOrder` runs in polynomial time
(`computableInPolyTime_generateHeadsAndTailsWithOrder`) and generates the exact set `P_s` of all
maximal `(12, r)`-canonical painting plans of length `s` whose stroke colors occur in
`inst.template`, for any color ordering `r` encoded by `ord`. -/
theorem lem_heads_and_tails (inst : PaintingInstance) (ord : List ℕ) (s : ℕ)
    (r : ℕ → ℕ → Prop)
    (hord_mem : ∀ c, c ∈ ord ↔ c ∈ Set.range inst.template)
    (hord_pw : ord.Pairwise r)
    (hr_asym : ∀ a ∈ Set.range inst.template, ∀ b ∈ Set.range inst.template, r a b → ¬ r b a)
    (P : List (Stroke {v // v ∈ inst.graph.vertices} ℕ)) :
    (∃ Q ∈ generateHeadsAndTailsWithOrder inst ord s, decodePlan inst.graph Q = P) ↔
      P.length = s ∧
        (∀ σ ∈ P, σ.color ∈ Set.range inst.template) ∧
        IsMaximalTwelveCanonical inst.graph.induced inst.template r P := by
  have hord_nd : ord.Nodup :=
    nodup_of_pairwise_asym (fun c hc ↦ (hord_mem c).mp hc) hord_pw hr_asym
  set c := ord.length
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨⟨H, hH, T, hT, rfl⟩, hQvalid⟩ := mem_generateHeadsAndTailsWithOrder_iff.mp hQ
    have hplan : IsPaintingPlan inst.graph.induced inst.template
        (decodePlan inst.graph (H ++ T)) :=
      (isValidPlanBool_eq_true_iff inst (H ++ T)).mp hQvalid
    set m := min s 12
    have hm_le : m ≤ 12 := Nat.min_le_right s 12
    obtain ⟨cs, hcs_pow, vs, hvs_pow, rfl⟩ := mem_generateTails_iff.mp hT
    obtain ⟨hcs_len, hcs_sub⟩ := mem_listPow_iff.mp hcs_pow
    obtain ⟨hvs_len, _⟩ := mem_listPow_iff.mp hvs_pow
    set pairs := cs.zip vs
    have hpairs_len : pairs.length = m := by simp [pairs, hcs_len, hvs_len, m]
    set T := buildTailRec inst 12 pairs
    have hT_len : T.length = m := by rw [length_buildTailRec (by omega), hpairs_len]
    obtain ⟨hsc, hsc12, hHcases⟩ := mem_generateHeadsSupWithOrder_iff.mp hH
    have hH_spec : ∃ D : Set {v // v ∈ inst.graph.vertices},
        IsInducedP4 inst.graph.induced D ∧
        inst.graph.induced.IsDominatingSet D ∧
        H.length = s - 12 ∧
        (∀ σ ∈ H, σ.2 ∈ Set.range inst.template) ∧
        (∀ i (hi : i < H.length),
          (decodeStroke inst.graph H[i]).area =
            inst.template ⁻¹' {(decodeStroke inst.graph H[i]).color} ∪ D) ∧
        (∀ i j (hi : i < H.length) (hj : j < H.length),
          i < j → r (decodeStroke inst.graph H[i]).color (decodeStroke inst.graph H[j]).color) := by
      rcases hHcases with ⟨hs12, hp4ne, rfl⟩ | ⟨hgt12, L, hLmem, R, _, hFlen, rfl⟩
      · cases hp4s : dominatingP4s inst.graph with
        | nil => exact (hp4ne hp4s).elim
        | cons L Ls =>
          have hLmem : L ∈ dominatingP4s inst.graph := by simp [hp4s]
          obtain ⟨_, hP4, hdom⟩ := isInducedP4_and_dominating_of_mem_dominatingP4s hLmem
          exact ⟨{v | v.1 ∈ L}, hP4, hdom, by simp only [List.length_nil]; omega, by simp,
            fun i hi ↦ by simp at hi, fun i _ hi _ _ ↦ by simp at hi⟩
      · obtain ⟨_, hP4, hdom⟩ := isInducedP4_and_dominating_of_mem_dominatingP4s hLmem
        set F' := ord.filter fun col ↦ !(R.contains col)
        have hF'pw : F'.Pairwise r := hord_pw.filter _
        refine ⟨{v | v.1 ∈ L}, hP4, hdom, by rw [List.length_map]; exact hFlen, ?_, ?_, ?_⟩
        · intro σ hσ
          obtain ⟨col, hcolF, rfl⟩ := List.mem_map.mp hσ
          have hcol_eq : (buildHeadStroke inst L col).2 = col :=
            congrArg Stroke.color (decodeStroke_buildHeadStroke inst L col)
          rw [hcol_eq]
          exact (hord_mem col).mp (List.mem_filter.mp hcolF).1
        · intro i hi
          have hiF : i < F'.length := by simpa [F'] using hi
          simp only [List.getElem_map, decodeStroke_buildHeadStroke]
        · intro i j hi hj hij
          have hiF : i < F'.length := by simpa [F'] using hi
          have hjF : j < F'.length := by simpa [F'] using hj
          simp only [List.getElem_map, decodeStroke_buildHeadStroke]
          exact List.pairwise_iff_getElem.mp hF'pw i j hiF hjF hij
    obtain ⟨D, hDP4, hDdom, hHlen, hHcols, hHarea, hHord⟩ := hH_spec
    have hlen_HT : (decodePlan inst.graph (H ++ T)).length = s := by
      simp only [length_decodePlan, List.length_append, hHlen, hT_len, m]
      omega
    have hsub12 : (decodePlan inst.graph (H ++ T)).length - 12 = H.length := by
      rw [hlen_HT, hHlen]
    refine ⟨hlen_HT, ?_, isMaximalTwelveCanonical_iff.mpr ⟨D, hDP4, ?_⟩⟩
    · intro σ hσ
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hσ
      rcases List.mem_append.mp hτ with hτH | hτT
      · exact hHcols τ hτH
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτT
        have hjm : j < m := by omega
        obtain ⟨hcolT, _⟩ := buildTailRec_getElem (inst := inst) (k := 12) (pairs := pairs)
          (by omega) j (by omega)
        have hcol_mem : (T[j]'hj).2 ∈ usedColorsSorted inst := by
          rw [hcolT]
          simp only [pairs, List.getElem_zip]
          exact hcs_sub cs[j] (List.getElem_mem (by omega))
        exact (mem_usedColorsSorted_iff inst _).mp hcol_mem
    · have hcan : IsCanonicalPlan inst.graph.induced inst.template D 12 r
          (decodePlan inst.graph (H ++ T)) := by
        rw [isCanonicalPlan_iff]
        refine ⟨hplan, hDP4.isPaintingArea, hDdom, ?_, ?_⟩
        · intro i hi
          rw [hsub12] at hi
          rw [decodePlan_getElem, List.getElem_append_left hi]
          exact hHarea i hi
        · intro i j hi hj hij
          rw [hsub12] at hi hj
          rw [decodePlan_getElem, decodePlan_getElem, List.getElem_append_left hi,
            List.getElem_append_left hj]
          exact hHord i j hi hj hij
      rw [isMaximalCanonical_iff]
      refine ⟨hcan, fun i hi v hv_not hcan_ins ↦ ?_⟩
      set Q := decodePlan inst.graph (H ++ T)
      have hQlen : Q.length = s := hlen_HT
      by_cases hi_head : i < Q.length - 12
      · have h1 := (isCanonicalPlan_iff.mp hcan_ins).2.2.2.1 i
          (by rw [List.length_set]; exact hi_head)
        have h2 := (isCanonicalPlan_iff.mp hcan).2.2.2.1 i hi_head
        simp only [List.getElem_set_self] at h1
        exact hv_not (by rw [h2, ← h1]; exact Set.mem_insert v _)
      · have hi_ge : H.length ≤ i := by omega
        set j := i - H.length
        have hjm : j < m := by omega
        have hQ_i : Q[i] = decodeStroke inst.graph (T[j]'(by omega)) := by
          rw [decodePlan_getElem]
          congr 1
          rw [List.getElem_append_right hi_ge]
        obtain ⟨hcolT, hareaT⟩ := buildTailRec_getElem (inst := inst) (k := 12) (pairs := pairs)
          (by omega) j (by omega)
        have hplan_ins := (isCanonicalPlan_iff.mp hcan_ins).1
        have harea_ins : IsPaintingArea inst.graph.induced (insert v Q[i].area) := by
          have hi_set : i < (Q.set i ⟨insert v Q[i].area, Q[i].color⟩).length := by
            rw [List.length_set]
            exact hi
          have := hplan_ins.area_isPaintingArea (List.getElem_mem (n := i) hi_set)
          simpa [List.getElem_set_self] using this
        obtain ⟨u₀, hu₀⟩ := (hplan.area_isPaintingArea (List.getElem_mem hi)).nonempty
        obtain ⟨u, huA, w, hwB, hwNot, hadj⟩ :=
          exists_adj_boundary (Set.subset_insert v Q[i].area) harea_ins.preconnected hu₀
            (Set.mem_insert v Q[i].area) hv_not
        have hw_eq : w = v := by
          rcases hwB with rfl | hwA
          · rfl
          · exact (hwNot hwA).elim
        subst w
        have huT : u.1 ∈ (T[j]'(by omega)).1 := by rw [hQ_i] at huA; exact huA
        rw [hareaT] at huT
        obtain ⟨hseedG, _, hseedAllow, huAllow, hreach_u⟩ := mem_bfsVerts_iff.mp huT
        have hvAllow : v.1 ∈ inst.graph.distinctVertices.filter fun x ↦
            decide (templateColor inst x = pairs[j].1) ||
              (T.drop (j + 1)).any fun σ ↦ σ.1.contains x := by
          rw [List.mem_filter]
          refine ⟨inst.graph.mem_distinctVertices.mpr v.2, ?_⟩
          rw [Bool.or_eq_true, decide_eq_true_eq, templateColor_eq_template inst v,
            List.any_eq_true]
          by_cases hover : ∃ l, ∃ (_ : l < Q.length), i < l ∧ v ∈ Q[l].area
          · right
            obtain ⟨l, hl, hil, hvl⟩ := hover
            have hlH : H.length ≤ l := by omega
            have hkl : l - H.length < T.length := by omega
            have hQl : Q[l] = decodeStroke inst.graph (T[l - H.length]'hkl) := by
              rw [decodePlan_getElem]
              congr 1
              rw [List.getElem_append_right hlH]
            rw [hQl] at hvl
            refine ⟨T[l - H.length]'hkl, ?_, List.contains_iff_mem.mpr hvl⟩
            have hr : l - H.length - (j + 1) < (T.drop (j + 1)).length := by
              rw [List.length_drop]; omega
            have hget : (T.drop (j + 1))[l - H.length - (j + 1)] = T[l - H.length]'hkl := by
              rw [List.getElem_drop]; congr 1; omega
            rw [← hget]
            exact List.getElem_mem hr
          · left
            push Not at hover
            have h1 := congrFun hplan_ins.applyPlan_eq v
            have h2 : applyPlan (Q.set i ⟨insert v Q[i].area, Q[i].color⟩) emptyPainting v =
                some Q[i].color := by
              refine (applyPlan_eq_some_of_last (i := i) (by simp [hi]) ?_ ?_).trans ?_
              · simp [List.getElem_set_self]
              · intro l hl hlt
                rw [List.length_set] at hl
                rw [List.getElem_set_ne (by omega)]
                exact hover l hl hlt
              · simp [List.getElem_set_self]
            have htv : inst.template v = Q[i].color := Option.some.inj (h1.symm.trans h2)
            rw [htv, hQ_i, decodeStroke_color]
            exact hcolT
        have hadj_allow : (inst.graph.induced.induce {x | x.1 ∈
            inst.graph.distinctVertices.filter fun x ↦
              decide (templateColor inst x = pairs[j].1) ||
                (T.drop (j + 1)).any fun σ ↦ σ.1.contains x}).Adj
            ⟨u, huAllow⟩ ⟨v, hvAllow⟩ := hadj
        have hvT : v.1 ∈ (T[j]'(by omega)).1 := by
          rw [hareaT]
          exact mem_bfsVerts_iff.mpr ⟨hseedG, v.2, hseedAllow, hvAllow,
            hreach_u.trans hadj_allow.reachable⟩
        exact hv_not (by rw [hQ_i]; exact hvT)
  · rintro ⟨hPlen, hPcols, hmax12⟩
    obtain ⟨T, hTmem, hTdec⟩ := lem_tails inst s r P hPlen hPcols hmax12
    obtain ⟨D, hDP4, hmax⟩ := isMaximalTwelveCanonical_iff.mp hmax12
    obtain ⟨hcan, _⟩ := isMaximalCanonical_iff.mp hmax
    obtain ⟨hplan, _, hDdom, hhead_area, hhead_ord⟩ := isCanonicalPlan_iff.mp hcan
    have hsc : c ≤ s := by
      have hsub : ord.toFinset ⊆ (P.map Stroke.color).toFinset := by
        intro col hcol
        rw [List.mem_toFinset] at hcol ⊢
        obtain ⟨v, rfl⟩ := (hord_mem col).mp hcol
        obtain ⟨_, hi, hcol_i⟩ := mem_finalizedSet_finalizingIndex hplan v
        exact List.mem_map.mpr ⟨P[finalizingIndex P v], List.getElem_mem hi, hcol_i⟩
      calc c = ord.toFinset.card :=
            (List.toFinset_card_of_nodup hord_nd).symm
        _ ≤ (P.map Stroke.color).toFinset.card := Finset.card_le_card hsub
        _ ≤ (P.map Stroke.color).length := List.toFinset_card_le _
        _ = s := by rw [List.length_map, hPlen]
    let headCols : List ℕ := (planHead 12 P).map Stroke.color
    have hheadCols_pw : headCols.Pairwise r := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [headCols, List.length_map, length_planHead] at hi hj
      simp only [headCols, List.getElem_map, planHead_getElem]
      exact hhead_ord i j hi hj hij
    have hheadCols_sub_range : ∀ col ∈ headCols, col ∈ Set.range inst.template := by
      intro col hcol
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hcol
      exact hPcols σ (List.mem_of_mem_take hσ)
    have hheadCols_nd : headCols.Nodup :=
      nodup_of_pairwise_asym hheadCols_sub_range hheadCols_pw hr_asym
    have hheadCols_sub : ∀ col ∈ headCols, col ∈ ord :=
      fun col hcol ↦ (hord_mem col).mpr (hheadCols_sub_range col hcol)
    have hsc12 : s ≤ c + 12 := by
      have hle : headCols.length ≤ ord.length := by
        rw [← List.toFinset_card_of_nodup hheadCols_nd,
          ← List.toFinset_card_of_nodup hord_nd]
        exact Finset.card_le_card fun x hx ↦
          List.mem_toFinset.mpr (hheadCols_sub x (List.mem_toFinset.mp hx))
      have hlen_hc : headCols.length = s - 12 := by simp [headCols, hPlen]
      omega
    obtain ⟨L, hLmem, hLset⟩ := exists_mem_dominatingP4s_of_isInducedP4 hDP4 hDdom
    have hH_exists : ∃ H ∈ generateHeadsSupWithOrder inst ord s,
        decodePlan inst.graph H = planHead 12 P := by
      by_cases hs12 : s ≤ 12
      · refine ⟨[], mem_generateHeadsSupWithOrder_iff.mpr
            ⟨hsc, hsc12, Or.inl ⟨hs12, List.ne_nil_of_mem hLmem, rfl⟩⟩, ?_⟩
        have hnil : planHead 12 P = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_planHead, hPlen]; omega)
        rw [decodePlan_nil, hnil]
      · let R := ord.filter fun col ↦ !(headCols.contains col)
        have hR_len : R.length = c + 12 - s := by
          have hcard : R.toFinset = ord.toFinset \ headCols.toFinset := by
            ext x
            simp [R, List.mem_toFinset, Finset.mem_sdiff]
          have hsub_fin : headCols.toFinset ⊆ ord.toFinset := fun x hx ↦
            List.mem_toFinset.mpr (hheadCols_sub x (List.mem_toFinset.mp hx))
          rw [← List.toFinset_card_of_nodup (hord_nd.filter _), hcard,
            Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_fin,
            List.toFinset_card_of_nodup hord_nd,
            List.toFinset_card_of_nodup hheadCols_nd]
          have hlen_hc : headCols.length = s - 12 := by simp [headCols, hPlen]
          rw [hlen_hc]
          change c - (s - 12) = c + 12 - s
          omega
        have hR_mem : R ∈ listPow (c + 12 - s) ord :=
          mem_listPow_iff.mpr ⟨hR_len, fun col hcol ↦ (List.mem_filter.mp hcol).1⟩
        let F := ord.filter fun col ↦ !(R.contains col)
        have hF_eq : F = headCols := by
          have hmem_iff : ∀ x, x ∈ F ↔ x ∈ headCols := by
            intro x
            simp only [F, R, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
              List.contains_iff_mem]
            constructor
            · rintro ⟨hxC, hnot⟩
              by_contra hxH
              exact hnot ⟨hxC, hxH⟩
            · intro hxH
              exact ⟨hheadCols_sub x hxH, fun h ↦ h.2 hxH⟩
          have heq_of_pw : ∀ (l₁ l₂ : List ℕ),
              (∀ x ∈ l₁, x ∈ Set.range inst.template) →
              (∀ x ∈ l₂, x ∈ Set.range inst.template) →
              l₁.Pairwise r → l₂.Pairwise r →
              (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
            intro l₁
            induction l₁ with
            | nil =>
              intro l₂ _ _ _ _ hiff
              cases l₂ with
              | nil => rfl
              | cons b bs =>
                have := (hiff b).mpr List.mem_cons_self
                simp at this
            | cons a as ih =>
              intro l₂ hl₁_sub hl₂_sub hp1 hp2 hiff
              cases l₂ with
              | nil =>
                have := (hiff a).mp List.mem_cons_self
                simp at this
              | cons b bs =>
                obtain ⟨ha_lt, hpas⟩ := List.pairwise_cons.mp hp1
                obtain ⟨hb_lt, hpbs⟩ := List.pairwise_cons.mp hp2
                have haS : a ∈ Set.range inst.template := hl₁_sub a List.mem_cons_self
                have hbS : b ∈ Set.range inst.template := hl₂_sub b List.mem_cons_self
                have hab : a = b := by
                  rcases List.mem_cons.mp ((hiff a).mp List.mem_cons_self) with hEq | habs
                  · exact hEq
                  · rcases List.mem_cons.mp ((hiff b).mpr List.mem_cons_self) with hba | hbas
                    · exact hba.symm
                    · exact (hr_asym a haS b hbS (ha_lt b hbas) (hb_lt a habs)).elim
                subst b
                congr 1
                refine ih bs (fun x hx ↦ hl₁_sub x (List.mem_cons_of_mem _ hx))
                  (fun x hx ↦ hl₂_sub x (List.mem_cons_of_mem _ hx)) hpas hpbs fun x ↦ ?_
                by_cases hxa : x = a
                · subst x
                  exact iff_of_false
                    (fun h ↦ hr_asym a haS a haS (ha_lt a h) (ha_lt a h))
                    (fun h ↦ hr_asym a haS a haS (hb_lt a h) (hb_lt a h))
                · simpa [hxa] using hiff x
          exact heq_of_pw F headCols
            (fun col hcol ↦ (hord_mem col).mp (List.mem_filter.mp hcol).1)
            hheadCols_sub_range (hord_pw.filter _) hheadCols_pw hmem_iff
        let H := F.map (buildHeadStroke inst L)
        refine ⟨H, mem_generateHeadsSupWithOrder_iff.mpr
            ⟨hsc, hsc12, Or.inr ⟨by omega, L, hLmem, R, hR_mem,
              by change F.length = s - 12; rw [hF_eq]; simp [headCols, hPlen], rfl⟩⟩, ?_⟩
        refine List.ext_getElem (by rw [length_decodePlan]; simp [H, hF_eq, headCols])
          fun i hi₁ hi₂ ↦ ?_
        have hi_head : i < P.length - 12 := by simpa [length_planHead] using hi₂
        have hiF : i < F.length := by simpa [hF_eq, headCols] using hi₂
        simp only [H, decodePlan_getElem, List.getElem_map, decodeStroke_buildHeadStroke,
          planHead_getElem]
        have hFi : F[i] = P[i].color := by
          have hiH : i < headCols.length := by rwa [← hF_eq]
          have h := congrArg (fun l : List ℕ ↦ l.getD i 0) hF_eq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiF,
            List.getElem?_eq_getElem hiH, Option.getD_some] at h
          simpa [headCols, planHead_getElem] using h
        rw [hFi, hLset, ← hhead_area i hi_head]
    obtain ⟨H, hHmem, hHdec⟩ := hH_exists
    have hHT_dec : decodePlan inst.graph (H ++ T) = P := by
      rw [decodePlan_append, hHdec, hTdec, planHead_append_planTail]
    exact ⟨H ++ T, mem_generateHeadsAndTailsWithOrder_iff.mpr
      ⟨⟨H, hHmem, T, hTmem, rfl⟩, (isValidPlanBool_eq_true_iff inst _).mpr (hHT_dec ▸ hplan)⟩,
      hHT_dec⟩

/-- Specialization of Lemma 13 (`lem:heads_and_tails`) to `(· < ·)` on `usedColorsSorted inst`,
used by `solveCoGemFree`. -/
theorem lem_heads_and_tails_lt (inst : PaintingInstance) (s : ℕ)
    (P : List (Stroke {v // v ∈ inst.graph.vertices} ℕ)) :
    (∃ Q ∈ generateHeadsAndTails inst s, decodePlan inst.graph Q = P) ↔
      P.length = s ∧
        (∀ σ ∈ P, σ.color ∈ Set.range inst.template) ∧
        IsMaximalTwelveCanonical inst.graph.induced inst.template (· < ·) P := by
  rw [generateHeadsAndTails_eq]
  exact lem_heads_and_tails inst (usedColorsSorted inst) s (· < ·)
    (mem_usedColorsSorted_iff inst) (pairwise_lt_usedColorsSorted inst)
    (fun _ _ _ _ h ↦ lt_asymm h) P

/-- Helper extending a `(D, k, r)`-canonical plan to a maximal one preserving length, head, and
stroke colors. -/
private theorem obs_maximal_preserve_colors {V C : Type*} [Finite V] {G : SimpleGraph V}
    {t : V → C} {D : Set V} {k : ℕ} {r : C → C → Prop} {P : List (Stroke V C)}
    (hP : IsCanonicalPlan G t D k r P) :
    ∃ P' : List (Stroke V C),
      IsMaximalCanonical G t D k r P' ∧ P'.length = P.length ∧
        planHead k P' = planHead k P ∧ P'.map Stroke.color = P.map Stroke.color := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let cardSum (Q : List (Stroke V C)) : ℕ := ∑ i : Fin Q.length, (Q[i].area.toFinset).card
  have hcard_le : ∀ Q : List (Stroke V C), cardSum Q ≤ Q.length * Fintype.card V := fun Q ↦ by
    calc ∑ i : Fin Q.length, (Q[i].area.toFinset).card
        ≤ ∑ _i : Fin Q.length, Fintype.card V := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_univ _
      _ = Q.length * Fintype.card V := by simp
  have hcard_inc : ∀ (Q : List (Stroke V C)) (i : ℕ) (hi : i < Q.length) (v : V),
      v ∉ Q[i].area → cardSum (Q.set i ⟨insert v Q[i].area, Q[i].color⟩) = cardSum Q + 1 := by
    intro Q i hi v hv
    let R := Q.set i ⟨insert v Q[i].area, Q[i].color⟩
    have hRlen : R.length = Q.length := List.length_set
    have hsum_cast : ∑ j : Fin R.length, (R[j].area.toFinset).card =
        ∑ j : Fin Q.length, ((R[j.val]'(by omega)).area.toFinset).card :=
      Fintype.sum_equiv (finCongr hRlen) _ _ fun _ ↦ rfl
    dsimp only [cardSum]
    rw [hsum_cast]
    let iFin : Fin Q.length := ⟨i, hi⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iFin),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ iFin)]
    have hterm_i : ((R[iFin.val]'(by omega)).area.toFinset).card =
        (Q[iFin].area.toFinset).card + 1 := by
      have hset : (R[iFin.val]'(by omega)).area.toFinset = insert v (Q[iFin].area.toFinset) := by
        ext x; simp [R, iFin, List.getElem_set_self]
      rw [hset, Finset.card_insert_of_notMem (by simpa [iFin] using hv)]
    have hrest : ∑ j ∈ Finset.univ.erase iFin, ((R[j.val]'(by omega)).area.toFinset).card =
        ∑ j ∈ Finset.univ.erase iFin, (Q[j].area.toFinset).card := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ i := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [R, List.getElem_set_ne hne.symm]
    rw [hterm_i, hrest]
    omega
  suffices ∀ n : ℕ, ∀ Q : List (Stroke V C), IsCanonicalPlan G t D k r Q →
      Q.length * Fintype.card V - cardSum Q ≤ n →
      ∃ P' : List (Stroke V C),
        IsMaximalCanonical G t D k r P' ∧ P'.length = Q.length ∧
          planHead k P' = planHead k Q ∧ P'.map Stroke.color = Q.map Stroke.color from
    this (P.length * Fintype.card V - cardSum P) P hP le_rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ hzero
    refine ⟨Q, isMaximalCanonical_iff.mpr ⟨hQ, fun i hi v hv _ ↦ ?_⟩, rfl, rfl, rfl⟩
    have hinc := hcard_inc Q i hi v hv
    have hle := hcard_le (Q.set i ⟨insert v Q[i].area, Q[i].color⟩)
    rw [List.length_set] at hle
    omega
  | succ n ih =>
    intro Q hQ hbound
    by_cases hmax : IsMaximalCanonical G t D k r Q
    · exact ⟨Q, hmax, rfl, rfl, rfl⟩
    · rw [isMaximalCanonical_iff] at hmax
      push Not at hmax
      obtain ⟨i, hi, v, hv, hQ'⟩ := hmax hQ
      let Q' := Q.set i ⟨insert v Q[i].area, Q[i].color⟩
      have hQ'len : Q'.length = Q.length := List.length_set
      have hinc := hcard_inc Q i hi v hv
      have hle := hcard_le Q'
      have hhead : planHead k Q' = planHead k Q := by
        refine List.ext_getElem (by simp [hQ'len]) fun j hj₁ hj₂ ↦ ?_
        have hj_head : j < Q.length - k := by simpa [length_planHead] using hj₂
        by_cases hji : j = i
        · subst hji
          exfalso
          have h1 := (isCanonicalPlan_iff.mp hQ').2.2.2.1 j (by simpa [hQ'len] using hj_head)
          have h2 := (isCanonicalPlan_iff.mp hQ).2.2.2.1 j hj_head
          simp only [List.getElem_set_self] at h1
          exact hv (by rw [h2, ← h1]; exact Set.mem_insert v _)
        · simp [Q', planHead_getElem, List.getElem_set_ne (Ne.symm hji)]
      have hcols : Q'.map Stroke.color = Q.map Stroke.color := by
        refine List.ext_getElem (by simp [hQ'len]) fun j hj₁ hj₂ ↦ ?_
        simp only [Q', List.getElem_map, List.getElem_set]
        split_ifs with hEq
        · subst hEq; rfl
        · rfl
      have hQ'bound : Q'.length * Fintype.card V - cardSum Q' ≤ n := by
        rw [hQ'len]
        change Q.length * Fintype.card V - cardSum (Q.set i ⟨insert v Q[i].area, Q[i].color⟩) ≤ n
        rw [hinc]
        rw [hQ'len] at hle
        change cardSum (Q.set i ⟨insert v Q[i].area, Q[i].color⟩) ≤ Q.length * Fintype.card V at hle
        rw [hinc] at hle
        omega
      obtain ⟨P', hP'max, hP'len, hP'head, hP'cols⟩ := ih Q' hQ' hQ'bound
      exact ⟨P', hP'max, hP'len.trans hQ'len, hP'head.trans hhead, hP'cols.trans hcols⟩

/-- **Lemma 10 (`lem:heads`)**: `generateHeadsWithOrder` runs in polynomial time
(`computableInPolyTime_generateHeadsWithOrder`) and generates the exact set `H_s` of all heads of
`(12, r)`-canonical painting plans of length `s` whose stroke colors occur in `inst.template`,
for any color ordering `r` encoded by `ord`. -/
theorem lem_heads (inst : PaintingInstance) (ord : List ℕ) (s : ℕ)
    (r : ℕ → ℕ → Prop)
    (hord_mem : ∀ c, c ∈ ord ↔ c ∈ Set.range inst.template)
    (hord_pw : ord.Pairwise r)
    (hr_asym : ∀ a ∈ Set.range inst.template, ∀ b ∈ Set.range inst.template, r a b → ¬ r b a)
    (H : List (Stroke {v // v ∈ inst.graph.vertices} ℕ)) :
    (∃ Q ∈ generateHeadsWithOrder inst ord s, decodePlan inst.graph Q = H) ↔
      ∃ P : List (Stroke {v // v ∈ inst.graph.vertices} ℕ),
        P.length = s ∧
        (∀ σ ∈ P, σ.color ∈ Set.range inst.template) ∧
        IsTwelveCanonical inst.graph.induced inst.template r P ∧
        planHead 12 P = H := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨R, hR, rfl⟩ := mem_generateHeadsWithOrder_iff.mp hQ
    obtain ⟨hRlen, hRcols, hRmax⟩ :=
      (lem_heads_and_tails inst ord s r hord_mem hord_pw hr_asym
        (decodePlan inst.graph R)).mp ⟨R, hR, rfl⟩
    obtain ⟨D, hDP4, hmax⟩ := isMaximalTwelveCanonical_iff.mp hRmax
    refine ⟨decodePlan inst.graph R, hRlen, hRcols,
      isTwelveCanonical_iff.mpr ⟨D, hDP4, (isMaximalCanonical_iff.mp hmax).1⟩, ?_⟩
    exact planHead_decodePlan inst.graph 12 R
  · rintro ⟨P, hPlen, hPcols, hcan12, rfl⟩
    obtain ⟨D, hDP4, hcan⟩ := isTwelveCanonical_iff.mp hcan12
    obtain ⟨P', hmax', hlen', hhead', hcols'⟩ := obs_maximal_preserve_colors hcan
    have hP'cols : ∀ σ ∈ P', σ.color ∈ Set.range inst.template := by
      intro σ hσ
      have hmem : σ.color ∈ P.map Stroke.color := by
        rw [← hcols']; exact List.mem_map_of_mem hσ
      obtain ⟨τ, hτ, hEq⟩ := List.mem_map.mp hmem
      exact hEq ▸ hPcols τ hτ
    obtain ⟨R, hRmem, hRdec⟩ :=
      (lem_heads_and_tails inst ord s r hord_mem hord_pw hr_asym P').mpr
        ⟨hlen'.trans hPlen, hP'cols, isMaximalTwelveCanonical_iff.mpr ⟨D, hDP4, hmax'⟩⟩
    refine ⟨R.take (R.length - 12), mem_generateHeadsWithOrder_iff.mpr ⟨R, hRmem, rfl⟩, ?_⟩
    rw [← hhead', ← hRdec]
    exact (planHead_decodePlan inst.graph 12 R).symm

end GeneratorCorrectness

/-! ### Algorithm 1 (`alg:co-gem`) and Theorem 14 (`thm:main_result`) -/

section CoGemFreeSolver

/-- **Algorithm 1 (`alg:co-gem`)**: polynomial-time optimal solver for **Miniature Painting** on
co-gem-free graphs. If `G` is a cograph, delegates to `solveCograph`; otherwise enumerates
`P_c, P_{c+1}, P_{c+2}, P_{c+3}` and returns the first valid maximal `(12, <)`-canonical plan. -/
def solveCoGemFree (inst : PaintingInstance) : EncodedPlan :=
  if isCographBool inst.graph then
    solveCograph inst
  else
    let c := (usedColorsSorted inst).length
    (generateHeadsAndTails inst c ++
      generateHeadsAndTails inst (c + 1) ++
      generateHeadsAndTails inst (c + 2) ++
      generateHeadsAndTails inst (c + 3)).headD []

/-- `solveCoGemFree` is computable in polynomial time. -/
theorem computableInPolyTime_solveCoGemFree :
    ComputableInPolyTime solveCoGemFree encPaintingInstance encEncodedPlan := by
  unfold solveCoGemFree
  have hG : ComputableInPolyTime PaintingInstance.graph encPaintingInstance encGraph :=
    computableInPolyTime_paintingInstance_graph
  have hcog : ComputableInPolyTime (fun inst : PaintingInstance ↦ isCographBool inst.graph)
      encPaintingInstance encBool :=
    computableInPolyTime_isCographBool.comp hG
  have hc : ComputableInPolyTime (fun inst : PaintingInstance ↦ (usedColorsSorted inst).length)
      encPaintingInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp computableInPolyTime_usedColorsSorted)
  have hS : ∀ k : ℕ, ComputableInPolyTime
      (fun inst : PaintingInstance ↦
        generateHeadsAndTails inst ((usedColorsSorted inst).length + k))
      encPaintingInstance encEncodedPlanList := fun k ↦
    computableInPolyTime_generateHeadsAndTails.comp'
      (ComputableInPolyTime.pair (enc := encPair encPaintingInstance encNat)
        ComputableInPolyTime.id'
        (ComputableInPolyTime.binary_add' hc (ComputableInPolyTime.const k)))
  have hS0 : ComputableInPolyTime
      (fun inst : PaintingInstance ↦ generateHeadsAndTails inst (usedColorsSorted inst).length)
      encPaintingInstance encEncodedPlanList :=
    computableInPolyTime_generateHeadsAndTails.comp'
      (ComputableInPolyTime.pair (enc := encPair encPaintingInstance encNat)
        ComputableInPolyTime.id' hc)
  have hall : ComputableInPolyTime
      (fun inst : PaintingInstance ↦
        (generateHeadsAndTails inst (usedColorsSorted inst).length ++
          generateHeadsAndTails inst ((usedColorsSorted inst).length + 1) ++
          generateHeadsAndTails inst ((usedColorsSorted inst).length + 2) ++
          generateHeadsAndTails inst ((usedColorsSorted inst).length + 3)).headD [])
      encPaintingInstance encEncodedPlan :=
    (ComputableInPolyTime.headD (encA := encEncodedPlan) []).comp
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hS0 (hS 1)) (hS 2)) (hS 3))
  exact ComputableInPolyTime.ite' hcog computableInPolyTime_solveCograph hall

/-- **Theorem 14 (`thm:main_result`, optimization form)**: on every nonempty co-gem-free graph
instance `inst`, Algorithm 1 (`solveCoGemFree`) produces an optimal painting plan. -/
theorem isOptimalPlan_solveCoGemFree {inst : PaintingInstance}
    (hcgf : IsCoGemFree inst.graph.induced)
    (hne : Nonempty {x // x ∈ inst.graph.vertices}) :
    IsOptimalPlan inst.graph.induced inst.template
      (decodePlan inst.graph (solveCoGemFree inst)) := by
  unfold solveCoGemFree
  by_cases hcog : inst.graph.induced.IsCograph
  · have htrue : isCographBool inst.graph = true := (isCographBool_eq_true_iff _).mpr hcog
    simp only [htrue, ↓reduceIte]
    exact isOptimalPlan_solveCograph hcog hne
  · have hfalse : isCographBool inst.graph = false := by
      cases h : isCographBool inst.graph
      · rfl
      · exact (hcog ((isCographBool_eq_true_iff _).mp h)).elim
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hP4 : ∃ D : Set {x // x ∈ inst.graph.vertices}, IsInducedP4 inst.graph.induced D := by
      have hnot := hcog
      rw [SimpleGraph.isCograph_iff_forall_four] at hnot
      push Not at hnot
      obtain ⟨a, b, c, d, hab, hbc, hcd, hac, had, hbd⟩ := hnot
      exact ⟨{v | v.1 ∈ ([a.1, b.1, c.1, d.1] : List ℕ)},
        isInducedP4_of_isInducedP4TupleBool
          (isInducedP4TupleBool_eq_true_iff.mpr ⟨hab, hbc, hcd, hac, had, hbd⟩)⟩
    obtain ⟨Popt, hopt, hmax12⟩ :=
      exists_isMaximalTwelveCanonical_optimal hcgf hP4 inst.template
    set c := (usedColorsSorted inst).length
    set s := Popt.length
    have hPopt_cols : ∀ σ ∈ Popt, σ.color ∈ Set.range inst.template := by
      intro σ hσ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
      obtain ⟨v, hv⟩ := finalizedSet_nonempty_of_isOptimalPlan hopt hi
      obtain ⟨_, hi', hcol'⟩ := mem_finalizedSet_finalizingIndex hopt.isPaintingPlan v
      have hfi : finalizingIndex Popt v = i :=
        (mem_finalizedSet_iff_finalizingIndex_eq hopt.isPaintingPlan).mp hv
      have hEq : Popt[finalizingIndex Popt v] = Popt[i] := by congr 1
      exact ⟨v, (congrArg Stroke.color hEq ▸ hcol').symm⟩
    have hcs : c ≤ s := by
      have hsub : (usedColorsSorted inst).toFinset ⊆ (Popt.map Stroke.color).toFinset := by
        intro col hcol
        rw [List.mem_toFinset] at hcol ⊢
        obtain ⟨v, rfl⟩ := (mem_usedColorsSorted_iff inst col).mp hcol
        obtain ⟨_, hi, hcol_i⟩ := mem_finalizedSet_finalizingIndex hopt.isPaintingPlan v
        exact List.mem_map.mpr ⟨Popt[finalizingIndex Popt v], List.getElem_mem hi, hcol_i⟩
      calc c = (usedColorsSorted inst).toFinset.card :=
            (List.toFinset_card_of_nodup (nodup_usedColorsSorted inst)).symm
        _ ≤ (Popt.map Stroke.color).toFinset.card := Finset.card_le_card hsub
        _ ≤ (Popt.map Stroke.color).length := List.toFinset_card_le _
        _ = s := List.length_map _
    have hsc3 : s ≤ c + 3 := by
      obtain ⟨D₀, hD₀P4⟩ := hP4
      obtain ⟨Q₃, hQ₃plan, hQ₃len⟩ :=
        exists_paintingPlan_length_le_card_add_three hcgf hD₀P4 inst.template
      have hle : s ≤ Q₃.length := hopt.length_le hQ₃plan
      have hcard_eq : (Finset.univ.image inst.template).card = c :=
        (length_usedColorsSorted inst).symm
      omega
    have hempty_lt : ∀ k < s, generateHeadsAndTails inst k = [] := by
      intro k hk
      cases hL : generateHeadsAndTails inst k with
      | nil => rfl
      | cons Q _ =>
        obtain ⟨hQlen, _, hQmax⟩ := (lem_heads_and_tails_lt inst k (decodePlan inst.graph Q)).mp
          ⟨Q, by simp [hL], rfl⟩
        obtain ⟨D', _, hmax'⟩ := isMaximalTwelveCanonical_iff.mp hQmax
        have hQplan := (isCanonicalPlan_iff.mp (isMaximalCanonical_iff.mp hmax').1).1
        have := hopt.length_le hQplan
        omega
    obtain ⟨Qopt, hQopt_mem, _⟩ :=
      (lem_heads_and_tails_lt inst s Popt).mpr ⟨rfl, hPopt_cols, hmax12⟩
    have hne_s : generateHeadsAndTails inst s ≠ [] := List.ne_nil_of_mem hQopt_mem
    set L := generateHeadsAndTails inst c ++ generateHeadsAndTails inst (c + 1) ++
      generateHeadsAndTails inst (c + 2) ++ generateHeadsAndTails inst (c + 3)
    have hhead_mem : L.headD [] ∈ generateHeadsAndTails inst s := by
      have hcase : s = c ∨ s = c + 1 ∨ s = c + 2 ∨ s = c + 3 := by omega
      rcases hcase with hEq | hEq | hEq | hEq
      · rw [hEq] at hne_s ⊢
        cases h0 : generateHeadsAndTails inst c with
        | nil => exact (hne_s h0).elim
        | cons q qs => simp [L, h0]
      · rw [show L = generateHeadsAndTails inst (c + 1) ++
            generateHeadsAndTails inst (c + 2) ++ generateHeadsAndTails inst (c + 3) by
          simp [L, hempty_lt c (by omega)]]
        rw [hEq] at hne_s ⊢
        cases h1 : generateHeadsAndTails inst (c + 1) with
        | nil => exact (hne_s h1).elim
        | cons q qs => simp
      · rw [show L = generateHeadsAndTails inst (c + 2) ++ generateHeadsAndTails inst (c + 3) by
          simp [L, hempty_lt c (by omega), hempty_lt (c + 1) (by omega)]]
        rw [hEq] at hne_s ⊢
        cases h2 : generateHeadsAndTails inst (c + 2) with
        | nil => exact (hne_s h2).elim
        | cons q qs => simp
      · rw [show L = generateHeadsAndTails inst (c + 3) by
          simp [L, hempty_lt c (by omega), hempty_lt (c + 1) (by omega),
            hempty_lt (c + 2) (by omega)]]
        rw [hEq] at hne_s ⊢
        cases h3 : generateHeadsAndTails inst (c + 3) with
        | nil => exact (hne_s h3).elim
        | cons q qs => simp
    obtain ⟨hlen_res, _, hmax_res⟩ :=
      (lem_heads_and_tails_lt inst s (decodePlan inst.graph (L.headD []))).mp
        ⟨L.headD [], hhead_mem, rfl⟩
    obtain ⟨D', _, hmax'⟩ := isMaximalTwelveCanonical_iff.mp hmax_res
    have hplan_res := (isCanonicalPlan_iff.mp (isMaximalCanonical_iff.mp hmax').1).1
    exact isOptimalPlan_iff.mpr ⟨hplan_res, fun Q hQ ↦ hlen_res.symm ▸ hopt.length_le hQ⟩

/-- **Theorem 14 (`thm:main_result`)**: the decision problem **Miniature Painting** restricted to
co-gem-free graphs belongs to `Cslib.Complexity.P encPaintingDecisionInstance`. -/
theorem thm_main_result :
    MiniaturePaintingLang (fun inst ↦ IsCoGemFree inst.graph.induced) ∈
      Cslib.Complexity.P encPaintingDecisionInstance := by
  rw [Cslib.Complexity.mem_P]
  let decider (x : PaintingDecisionInstance) : Bool :=
    isCoGemFreeBool x.inst.graph &&
      !x.inst.graph.distinctVertices.isEmpty &&
      decide ((solveCoGemFree x.inst).length ≤ x.bound)
  refine ⟨decider, ?_, ?_⟩
  · dsimp only [decider]
    have hinst : ComputableInPolyTime PaintingDecisionInstance.inst
        encPaintingDecisionInstance encPaintingInstance :=
      computableInPolyTime_paintingDecisionInstance_inst
    have hG : ComputableInPolyTime (fun x : PaintingDecisionInstance ↦ x.inst.graph)
        encPaintingDecisionInstance encGraph :=
      encPaintingInstance_graph_polyTime hinst
    have hcgf : ComputableInPolyTime
        (fun x : PaintingDecisionInstance ↦ isCoGemFreeBool x.inst.graph)
        encPaintingDecisionInstance encBool :=
      computableInPolyTime_isCoGemFreeBool.comp hG
    have hne : ComputableInPolyTime
        (fun x : PaintingDecisionInstance ↦ !x.inst.graph.distinctVertices.isEmpty)
        encPaintingDecisionInstance encBool :=
      ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listIsEmpty' encNat).comp
          (Graph.computableInPolyTime_distinctVertices.comp hG))
    have hlen : ComputableInPolyTime
        (fun x : PaintingDecisionInstance ↦ (solveCoGemFree x.inst).length)
        encPaintingDecisionInstance encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encEncodedStroke).comp
          (computableInPolyTime_solveCoGemFree.comp hinst))
    have hle : ComputableInPolyTime
        (fun x : PaintingDecisionInstance ↦ decide ((solveCoGemFree x.inst).length ≤ x.bound))
        encPaintingDecisionInstance encBool :=
      ComputableInPolyTime.binary_le' hlen computableInPolyTime_paintingDecisionInstance_bound
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hcgf hne) hle
  · intro x
    dsimp only [decider]
    rw [mem_miniaturePaintingLang_iff, canPaintInLe_iff, Bool.and_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq, isCoGemFreeBool_eq_true_iff]
    constructor
    · rintro ⟨hcgf, P, hP, hPlen⟩
      have hpos : 0 < P.length := List.length_pos_iff.mpr hP.ne_nil
      obtain ⟨v₀, _⟩ := (hP.area_isPaintingArea (List.getElem_mem hpos)).nonempty
      have hVne : x.inst.graph.distinctVertices ≠ [] :=
        List.ne_nil_of_mem (x.inst.graph.mem_distinctVertices.mpr v₀.2)
      have hopt := isOptimalPlan_solveCoGemFree hcgf ⟨v₀⟩
      have hopt_le : (solveCoGemFree x.inst).length ≤ P.length := by
        simpa [length_decodePlan] using hopt.length_le hP
      exact ⟨⟨hcgf, hVne⟩, hopt_le.trans hPlen⟩
    · rintro ⟨⟨hcgf, hVne⟩, hle⟩
      have hne : Nonempty {v // v ∈ x.inst.graph.vertices} := by
        cases hV : x.inst.graph.distinctVertices with
        | nil => exact (hVne hV).elim
        | cons v _ =>
          exact ⟨⟨v, x.inst.graph.mem_distinctVertices.mp (by simp [hV])⟩⟩
      have hopt := isOptimalPlan_solveCoGemFree hcgf hne
      exact ⟨hcgf, decodePlan x.inst.graph (solveCoGemFree x.inst), hopt.isPaintingPlan,
        by simpa [length_decodePlan] using hle⟩

end CoGemFreeSolver

end Papers.arxiv_2602_00690
