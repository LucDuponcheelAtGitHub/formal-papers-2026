module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityCwDecomp

/-!
# Bottom-Up Color-Profile DP on Cut-Rank Decompositions (`arXiv:2604.15274`)

Given a valid width-`R` flat-array binary cut-rank decomposition `nodes` (`IsValidCwDecomp G V R`)
of an acyclic mixed graph `G`, every node `W` has at most `4 ^ R` external mixed-neighborhood
classes (`card_extRows_le_four_pow`), hence at most `2 ^ (k * 4 ^ R)` distinct `k`-color profiles.
This module defines the padded bottom-up dynamic program `cwColorDP G V k P nodes` and proves its
exact equivalence to `G.toMixedGraph.Colorable k` whenever `2 ^ (k * 4 ^ R) ≤ P`.

## Main definitions

* `Papers.«arxiv-2604.15274».CwProfile`: color-profile representation `List (List Bool)`.
* `Papers.«arxiv-2604.15274».cwColorDP`: padded bottom-up color-profile DP.

## Main results

* `Papers.«arxiv-2604.15274».cwColorDP_eq_true_iff`: exact decision equivalence to
  `G.toMixedGraph.Colorable k` when `IsValidCwDecomp G V R nodes` and `2 ^ (k * 4 ^ R) ≤ P`.
-/

public section

namespace Papers.arxiv_2604_15274

open PaperLib

/-! ### 1. External Neighborhood Representatives and Color-Profile Operations -/

/-- A color profile on a node `W`: one length-`k` color-usage bitmask per external class of `W`. -/
abbrev CwProfile := List (List Bool)

/-- Tests whether `u₁` and `u₂` have identical `GF4` external neighborhoods toward `V \ W`. -/
@[expose] def cwSameExt (G : MixedGraphInstance) (V W : List ℕ) (u₁ u₂ : ℕ) : Bool :=
  (V.filter fun v ↦ !(decide (v ∈ W))).all fun v ↦ decide (gf4Entry G u₁ v = gf4Entry G u₂ v)

/-- Deduplicated representatives of the external `GF4`-neighborhood classes of `W` in `V`. -/
@[expose] def cwExtReps (G : MixedGraphInstance) (V W : List ℕ) : List ℕ :=
  W.foldl (fun reps u ↦ if reps.any (cwSameExt G V W · u) then reps else reps ++ [u]) []

/-- Leaf profiles for a single vertex under `k` colors (capped at `P`). -/
@[expose] def cwLeafProfs (k P : ℕ) : List CwProfile :=
  ((List.range k).map fun c ↦ [(List.range k).map fun j ↦ decide (j = c)]).take P

/-- Tests whether left/right child profiles `(pL, pR)` have no conflicting edge or arc between
`W_l` and `W_r`. -/
@[expose] def cwProfCompat (G : MixedGraphInstance) (repsL repsR : List ℕ) (k : ℕ)
    (pL pR : CwProfile) : Bool :=
  (List.range repsL.length).all fun i ↦
    (List.range repsR.length).all fun j ↦
      let u := repsL.getD i 0
      let v := repsR.getD j 0
      let mL := pL.getD i []
      let mR := pR.getD j []
      (!mndEdgeBool G u v ||
        (List.range k).all fun c ↦ !(mL.getD c false && mR.getD c false)) &&
      (!mndArcBool G u v ||
        (List.range k).all fun c₁ ↦ (List.range k).all fun c₂ ↦
          !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₁ < c₂)) &&
      (!mndArcBool G v u ||
        (List.range k).all fun c₁ ↦ (List.range k).all fun c₂ ↦
          !(mL.getD c₁ false && mR.getD c₂ false) || decide (c₂ < c₁))

/-- Combines child profiles `(pL, pR)` onto parent representatives `repsW`. -/
@[expose] def cwCombineProf (G : MixedGraphInstance) (V W repsL repsR repsW : List ℕ) (k : ℕ)
    (pL pR : CwProfile) : CwProfile :=
  repsW.map fun r ↦
    (List.range k).map fun c ↦
      (List.range repsL.length).any (fun i ↦
        cwSameExt G V W r (repsL.getD i 0) && (pL.getD i []).getD c false) ||
      (List.range repsR.length).any (fun j ↦
        cwSameExt G V W r (repsR.getD j 0) && (pR.getD j []).getD c false)

/-- Deduplicates a list of profiles while keeping its length bounded by `P`. -/
@[expose] def cwDedupTake (P : ℕ) (L : List CwProfile) : List CwProfile :=
  L.foldl (fun acc x ↦
    if decide (x ∈ acc) then acc
    else if decide (acc.length < P) then acc ++ [x]
    else acc) []

/-- Computes the joined profile table for parent `W` from child tables `tL` and `tR`. -/
@[expose] def cwJoinTables (G : MixedGraphInstance) (V W Wl Wr : List ℕ) (k P : ℕ)
    (tL tR : List CwProfile) : List CwProfile :=
  let repsL := cwExtReps G V Wl
  let repsR := cwExtReps G V Wr
  let repsW := cwExtReps G V W
  let raw := tL.flatMap fun pL ↦
    (tR.filter fun pR ↦ cwProfCompat G repsL repsR k pL pR).map fun pR ↦
      cwCombineProf G V W repsL repsR repsW k pL pR
  cwDedupTake P raw

/-- Parameter tuple for bottom-up color-profile DP. -/
abbrev CwDPPar := ((MixedGraphInstance × List ℕ) × (ℕ × ℕ)) × List CwNode

/-- One bottom-up DP step processing node `idx = nodes.length - 1 - t`. -/
@[expose] def cwDPStep (par : CwDPPar) (revTbl : List (List CwProfile)) (t : ℕ) :
    List (List CwProfile) :=
  let G := par.1.1.1
  let V := par.1.1.2
  let k := par.1.2.1
  let P := par.1.2.2
  let nodes := par.2
  let n := nodes.length
  let idx := n - 1 - t
  let nd := nodes.getD idx ([], (0, 0))
  let W := nd.1
  let tab :=
    if decide (W.length ≤ 1) then cwLeafProfs k P
    else
      let l := nd.2.1
      let r := nd.2.2
      let Wl := (nodes.getD l ([], (0, 0))).1
      let Wr := (nodes.getD r ([], (0, 0))).1
      let tL := revTbl.getD (n - 1 - l) []
      let tR := revTbl.getD (n - 1 - r) []
      cwJoinTables G V W Wl Wr k P tL tR
  revTbl ++ [tab]

/-- Padded bottom-up color-profile DP on a flat-array cut-rank decomposition. -/
@[expose] def cwColorDP (G : MixedGraphInstance) (V : List ℕ) (k P : ℕ)
    (nodes : List CwNode) : Bool :=
  if V.isEmpty then true
  else
    let revTbl := (List.range nodes.length).foldl (cwDPStep (((G, V), (k, P)), nodes)) []
    !(revTbl.getD (nodes.length - 1) []).isEmpty

/-! ### 2. Structural Properties of `cwExtReps`, `cwDedupTake`, and Profile Cardinality -/

private theorem cwSameExt_refl (G : MixedGraphInstance) (V W : List ℕ) (u : ℕ) :
    cwSameExt G V W u u = true := by
  simp [cwSameExt]

private theorem cwSameExt_symm (G : MixedGraphInstance) (V W : List ℕ) {u₁ u₂ : ℕ}
    (h : cwSameExt G V W u₁ u₂ = true) : cwSameExt G V W u₂ u₁ = true := by
  simp only [cwSameExt, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro v hv; exact (h v hv).symm

private theorem cwSameExt_trans (G : MixedGraphInstance) (V W : List ℕ) {u₁ u₂ u₃ : ℕ}
    (h₁ : cwSameExt G V W u₁ u₂ = true) (h₂ : cwSameExt G V W u₂ u₃ = true) :
    cwSameExt G V W u₁ u₃ = true := by
  simp only [cwSameExt, List.all_eq_true, decide_eq_true_eq] at h₁ h₂ ⊢
  intro v hv; exact (h₁ v hv).trans (h₂ v hv)

private theorem cwSameExt_mono {G : MixedGraphInstance} {V W₁ W₂ : List ℕ}
    (hsub : ∀ v, v ∈ W₁ → v ∈ W₂) {u₁ u₂ : ℕ} (h : cwSameExt G V W₁ u₁ u₂ = true) :
    cwSameExt G V W₂ u₁ u₂ = true := by
  simp only [cwSameExt, List.all_eq_true, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  intro v ⟨hvV, hvW₂⟩
  exact h v ⟨hvV, fun hvW₁ ↦ hvW₂ (hsub v hvW₁)⟩

private theorem cwExtReps_props (G : MixedGraphInstance) (V W : List ℕ) :
    let reps := cwExtReps G V W
    (∀ r ∈ reps, r ∈ W) ∧
    (∀ u ∈ W, ∃ r ∈ reps, cwSameExt G V W r u = true) ∧
    (∀ i j (hi : i < reps.length) (hj : j < reps.length),
      i ≠ j → cwSameExt G V W reps[i] reps[j] = false) := by
  have hfold : ∀ (L acc : List ℕ),
      (∀ r ∈ acc, r ∈ W) →
      (∀ i j (hi : i < acc.length) (hj : j < acc.length),
        i ≠ j → cwSameExt G V W acc[i] acc[j] = false) →
      (∀ u ∈ L, u ∈ W) →
      let res := L.foldl (fun reps u ↦
        if reps.any (cwSameExt G V W · u) then reps else reps ++ [u]) acc
      (∀ r ∈ res, r ∈ W) ∧
      (∀ r ∈ acc, r ∈ res) ∧
      (∀ u ∈ L, ∃ r ∈ res, cwSameExt G V W r u = true) ∧
      (∀ i j (hi : i < res.length) (hj : j < res.length),
        i ≠ j → cwSameExt G V W res[i] res[j] = false) := by
    intro L; induction L with
    | nil =>
      intro acc hacc hpair _
      exact ⟨hacc, fun _ h ↦ h, (fun _ h ↦ nomatch h), hpair⟩
    | cons u rest ih =>
      intro acc hacc hpair hL
      simp only [List.foldl_cons]
      have huW : u ∈ W := hL u List.mem_cons_self
      have hrestW : ∀ x ∈ rest, x ∈ W := fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
      by_cases hany : acc.any (cwSameExt G V W · u) = true
      · simp only [hany, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih acc hacc hpair hrestW
        refine ⟨h1, h2, fun x hx ↦ ?_, h4⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · obtain ⟨r, hr, hsr⟩ := List.any_eq_true.mp hany
          exact ⟨r, h2 r hr, hsr⟩
        · exact h3 x hx'
      · have hanyf : acc.any (cwSameExt G V W · u) = false := Bool.eq_false_iff.mpr hany
        simp only [hanyf, Bool.false_eq_true, ↓reduceIte]
        have hacc' : ∀ r ∈ acc ++ [u], r ∈ W := fun r hr ↦
          (List.mem_append.mp hr).elim (hacc r) (fun h ↦ (List.mem_singleton.mp h) ▸ huW)
        have hnot_eq : ∀ r ∈ acc, cwSameExt G V W r u = false := fun r hr ↦ by
          by_contra hne
          exact hany (List.any_eq_true.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false hne⟩)
        have hpair' : ∀ i j (hi : i < (acc ++ [u]).length) (hj : j < (acc ++ [u]).length),
            i ≠ j → cwSameExt G V W (acc ++ [u])[i] (acc ++ [u])[j] = false := by
          intro i j hi hj hne
          simp only [List.length_append, List.length_singleton] at hi hj
          by_cases hi' : i < acc.length <;> by_cases hj' : j < acc.length
          · rw [List.getElem_append_left hi', List.getElem_append_left hj']
            exact hpair i j hi' hj' hne
          · have hjeq : j = acc.length := by omega
            subst hjeq
            rw [List.getElem_append_left hi', List.getElem_append_right (le_refl _)]
            simpa using hnot_eq acc[i] (List.getElem_mem hi')
          · have hieq : i = acc.length := by omega
            subst hieq
            rw [List.getElem_append_right (le_refl _), List.getElem_append_left hj']
            have h1 := hnot_eq acc[j] (List.getElem_mem hj')
            by_contra hne2
            have h2 := cwSameExt_symm G V W (Bool.eq_true_of_not_eq_false hne2)
            simp [h1] at h2
          · omega
        obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [u]) hacc' hpair' hrestW
        refine ⟨h1, fun r hr ↦ h2 r (List.mem_append_left _ hr), fun x hx ↦ ?_, h4⟩
        rcases List.mem_cons.mp hx with hxu | hx'
        · rw [hxu]
          exact ⟨u, h2 u (List.mem_append_right _ List.mem_cons_self), cwSameExt_refl G V W u⟩
        · exact h3 x hx'
  obtain ⟨h1, _, h3, h4⟩ :=
    hfold W [] (fun _ h ↦ nomatch h) (fun _ _ h ↦ by simp at h) (fun _ h ↦ h)
  exact ⟨h1, h3, h4⟩

/-- External-class count bound: if `cwCutRank G V W ≤ R`, then `(cwExtReps G V W).length ≤ 4 ^ R`.
-/
private theorem cwExtReps_length_le_four_pow (G : MixedGraphInstance) (V : List ℕ)
    (hV_nd : V.Nodup) (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices)
    (W : List ℕ) (hW_sub : List.Sublist W V) {R : ℕ} (hr : cwCutRank G V W ≤ R) :
    (cwExtReps G V W).length ≤ 4 ^ R := by
  classical
  let VG := {v // v ∈ G.vertices}
  let _ : Fintype VG := Fintype.ofFinite VG
  let Ws : Set VG := {v | v.1 ∈ W}
  have hcut : (mixedGF4Matrix G.toMixedGraph).cutRank Ws ≤ R := by
    rw [← cwCutRank_eq_cutRank G V hV_nd hV_mem W hW_sub]; exact hr
  have hcard4 := card_extRows_le_four_pow G.toMixedGraph Ws hcut
  set reps := cwExtReps G V W
  obtain ⟨hsub, _, hpair⟩ := cwExtReps_props G V W
  let rowOf : Fin reps.length → (↥Wsᶜ → GF4) := fun i ↦
    ((mixedGF4Matrix G.toMixedGraph).submatrix ((↑) : Ws → VG) ((↑) : ↥Wsᶜ → VG)).row
      ⟨⟨reps[i], (hV_mem _).mp (hW_sub.subset (hsub _ (List.getElem_mem i.2)))⟩,
        hsub _ (List.getElem_mem i.2)⟩
  have hinj : Function.Injective rowOf := by
    intro i j hij
    by_contra hne
    have hfalse := hpair i.1 j.1 i.2 j.2 (fun h ↦ hne (Fin.ext h))
    have htrue : cwSameExt G V W reps[i] reps[j] = true := by
      simp only [cwSameExt, List.all_eq_true, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      intro v ⟨hvV, hvW⟩
      let vg : ↥Wsᶜ := ⟨⟨v, (hV_mem v).mp hvV⟩, hvW⟩
      have h1 := congrFun hij vg
      dsimp only [rowOf, Matrix.row, Matrix.submatrix_apply] at h1
      rw [← gf4Entry_eq_mixedGF4Matrix G, ← gf4Entry_eq_mixedGF4Matrix G] at h1
      exact h1
    exact Bool.false_ne_true (hfalse.symm.trans htrue)
  have hrange_sub : Set.range rowOf ⊆
      Set.range ((mixedGF4Matrix G.toMixedGraph).submatrix
        ((↑) : Ws → VG) ((↑) : ↥Wsᶜ → VG)).row := by
    rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
  calc reps.length
      = Nat.card (Fin reps.length) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    _ = (Set.range rowOf).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
    _ ≤ (Set.range ((mixedGF4Matrix G.toMixedGraph).submatrix
          ((↑) : Ws → VG) ((↑) : ↥Wsᶜ → VG)).row).ncard :=
        Set.ncard_le_ncard hrange_sub (Set.toFinite _)
    _ ≤ 4 ^ R := hcard4

/-- Bound on the number of distinct `m × k` Boolean profiles. -/
private theorem card_distinct_profiles_le (m k : ℕ) (L : List CwProfile) (hnd : L.Nodup)
    (hshape : ∀ p ∈ L, p.length = m ∧ ∀ r ∈ p, r.length = k) :
    L.length ≤ 2 ^ (k * m) := by
  let toMat : {p // p ∈ L.toFinset} → (Fin m → Fin k → Bool) := fun ⟨p, hp⟩ i j ↦
    have hpL : p ∈ L := List.mem_toFinset.mp hp
    have hi : i.1 < p.length := (hshape p hpL).1.symm ▸ i.2
    have hj : j.1 < p[i.1].length := ((hshape p hpL).2 _ (List.getElem_mem hi)).symm ▸ j.2
    p[i.1][j.1]
  have hinj : Function.Injective toMat := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    have h1L : p₁ ∈ L := List.mem_toFinset.mp hp₁
    have h2L : p₂ ∈ L := List.mem_toFinset.mp hp₂
    refine Subtype.ext (List.ext_getElem ((hshape p₁ h1L).1.trans (hshape p₂ h2L).1.symm)
      fun i hi₁ hi₂ ↦ List.ext_getElem
        (((hshape p₁ h1L).2 _ (List.getElem_mem hi₁)).trans
          ((hshape p₂ h2L).2 _ (List.getElem_mem hi₂)).symm) fun j hj₁ hj₂ ↦ ?_)
    have hi : i < m := (hshape p₁ h1L).1 ▸ hi₁
    have hj : j < k := (hshape p₁ h1L).2 _ (List.getElem_mem hi₁) ▸ hj₁
    exact congrFun (congrFun heq ⟨i, hi⟩) ⟨j, hj⟩
  calc L.length
      = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ = Fintype.card {p // p ∈ L.toFinset} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin m → Fin k → Bool) := Fintype.card_le_of_injective toMat hinj
    _ = 2 ^ (k * m) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← pow_mul]

/-- Basic structural properties of `cwDedupTake`. -/
theorem cwDedupTake_props (P : ℕ) (L : List CwProfile) :
    (cwDedupTake P L).Nodup ∧
    (cwDedupTake P L).length ≤ P ∧
    (∀ x ∈ cwDedupTake P L, x ∈ L) := by
  have hfold : ∀ (xs acc : List CwProfile),
      acc.Nodup → acc.length ≤ P →
      let res := xs.foldl (fun a x ↦
        if decide (x ∈ a) then a else if decide (a.length < P) then a ++ [x] else a) acc
      res.Nodup ∧ res.length ≤ P ∧ (∀ y ∈ res, y ∈ acc ∨ y ∈ xs) := by
    intro xs; induction xs with
    | nil => intro acc hnd hl; exact ⟨hnd, hl, fun _ h ↦ Or.inl h⟩
    | cons x rest ih =>
      intro acc hnd hl
      simp only [List.foldl_cons]
      by_cases hm : x ∈ acc
      · simp only [decide_eq_true hm, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih acc hnd hl
        exact ⟨h1, h2, fun y hy ↦ (h3 y hy).imp_right (List.mem_cons_of_mem x)⟩
      · simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : acc.length < P
        · simp only [decide_eq_true hlt, ↓reduceIte]
          have hnd' : (acc ++ [x]).Nodup := List.nodup_append.mpr
            ⟨hnd, List.nodup_singleton x, fun a ha b hb heq ↦
              hm (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
          obtain ⟨h1, h2, h3⟩ := ih (acc ++ [x]) hnd' (by simp; omega)
          refine ⟨h1, h2, fun y hy ↦ ?_⟩
          rcases h3 y hy with hy1 | hy2
          · rcases List.mem_append.mp hy1 with ha | hb
            · exact Or.inl ha
            · exact Or.inr (List.mem_singleton.mp hb ▸ List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem x hy2)
        · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih acc hnd hl
          exact ⟨h1, h2, fun y hy ↦ (h3 y hy).imp_right (List.mem_cons_of_mem x)⟩
  obtain ⟨h1, h2, h3⟩ := hfold L [] List.nodup_nil (Nat.zero_le P)
  exact ⟨h1, h2, fun y hy ↦ (h3 y hy).resolve_left (List.not_mem_nil)⟩

private theorem cwDedupTake_mem_iff {m k P : ℕ} (L : List CwProfile)
    (hshape : ∀ p ∈ L, p.length = m ∧ ∀ r ∈ p, r.length = k) (hP : 2 ^ (k * m) ≤ P) :
    ∀ x, x ∈ cwDedupTake P L ↔ x ∈ L := by
  have hfold : ∀ (xs acc : List CwProfile),
      acc.Nodup → (∀ p ∈ acc, p.length = m ∧ ∀ r ∈ p, r.length = k) →
      (∀ p ∈ xs, p.length = m ∧ ∀ r ∈ p, r.length = k) →
      let res := xs.foldl (fun a x ↦
        if decide (x ∈ a) then a else if decide (a.length < P) then a ++ [x] else a) acc
      ∀ y, y ∈ res ↔ y ∈ acc ∨ y ∈ xs := by
    intro xs; induction xs with
    | nil => intro acc _ _ _; dsimp only; intro y; simp
    | cons x rest ih =>
      intro acc hnd hacc hxs; dsimp only; intro y
      simp only [List.foldl_cons]
      have hx_sh := hxs x List.mem_cons_self
      have hrest_sh : ∀ p ∈ rest, p.length = m ∧ ∀ r ∈ p, r.length = k :=
        fun p hp ↦ hxs p (List.mem_cons_of_mem x hp)
      by_cases hm : x ∈ acc
      · simp only [decide_eq_true hm, ↓reduceIte]
        rw [ih acc hnd hacc hrest_sh y]
        constructor
        · exact fun h ↦ h.imp_right (List.mem_cons_of_mem x)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | h'
            · exact Or.inl hm
            · exact Or.inr h'
      · simp only [decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
        have hnd' : (acc ++ [x]).Nodup := List.nodup_append.mpr
          ⟨hnd, List.nodup_singleton x, fun a ha b hb heq ↦
            hm (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
        have hacc' : ∀ p ∈ acc ++ [x], p.length = m ∧ ∀ r ∈ p, r.length = k := fun p hp ↦
          (List.mem_append.mp hp).elim (hacc p) (fun h ↦ List.mem_singleton.mp h ▸ hx_sh)
        have hle := card_distinct_profiles_le m k (acc ++ [x]) hnd' hacc'
        have hlt : acc.length < P := by simp at hle; omega
        simp only [decide_eq_true hlt, ↓reduceIte]
        rw [ih (acc ++ [x]) hnd' hacc' hrest_sh y]
        simp only [List.mem_append, List.mem_cons]
        tauto
  intro x
  unfold cwDedupTake
  simpa using hfold L [] List.nodup_nil (fun _ h ↦ nomatch h) hshape x

/-! ### 3. Exact DP Invariant and Decision Equivalence -/

/-- Valid `k`-coloring of the induced mixed subgraph of `G` on `W`. -/
private def IsValidSubColoring (G : MixedGraphInstance) (W : List ℕ) (k : ℕ)
    (c : {u // u ∈ W} → Fin k) : Prop :=
  (∀ u v : {w // w ∈ W}, mndEdgeBool G u.1 v.1 = true → c u ≠ c v) ∧
  (∀ u v : {w // w ∈ W}, mndArcBool G u.1 v.1 = true → c u < c v)

/-- The canonical color profile on `cwExtReps G V W` realized by coloring `c`. -/
private noncomputable def cwRealizeProf (G : MixedGraphInstance) (V W : List ℕ) (k : ℕ)
    (c : {u // u ∈ W} → Fin k) : CwProfile := by
  classical
  exact (cwExtReps G V W).map fun r ↦
    (List.range k).map fun col ↦
      decide (∃ u : {w // w ∈ W}, cwSameExt G V W r u.1 = true ∧ (c u).1 = col)

private theorem cwRealizeProf_shape (G : MixedGraphInstance) (V W : List ℕ) (k : ℕ)
    (c : {u // u ∈ W} → Fin k) :
    (cwRealizeProf G V W k c).length = (cwExtReps G V W).length ∧
    ∀ m ∈ cwRealizeProf G V W k c, m.length = k := by
  classical
  unfold cwRealizeProf
  refine ⟨by simp, fun m hm ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
  simp

private theorem cwRealizeProf_getD (G : MixedGraphInstance) (V W : List ℕ) (k : ℕ)
    (c : {u // u ∈ W} → Fin k) {i col : ℕ} (hi : i < (cwExtReps G V W).length) (hcol : col < k) :
    ((cwRealizeProf G V W k c).getD i []).getD col false = true ↔
      ∃ u : {w // w ∈ W}, cwSameExt G V W (cwExtReps G V W)[i] u.1 = true ∧ (c u).1 = col := by
  classical
  have h1 : (cwRealizeProf G V W k c).getD i [] =
      (List.range k).map fun col ↦
        decide (∃ u : {w // w ∈ W}, cwSameExt G V W (cwExtReps G V W)[i] u.1 = true ∧
          (c u).1 = col) := by
    unfold cwRealizeProf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
      List.getElem_map]
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hcol]), Option.getD_some,
    List.getElem_map, List.getElem_range, decide_eq_true_eq]

/-- Acyclic mixed graphs have `mndEdgeBool`/`mndArcBool` invariance across external-equivalent
vertices when the opposite endpoint lies outside `W`. -/
private theorem adj_iff_of_cwSameExt {G : MixedGraphInstance} (hacyc : G.toMixedGraph.IsAcyclic)
    {V W : List ℕ} (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices) (hW_sub : List.Sublist W V)
    {u₁ u₂ v : ℕ} (hu₁ : u₁ ∈ W) (hu₂ : u₂ ∈ W) (hvV : v ∈ V) (hvW : v ∉ W)
    (hsame : cwSameExt G V W u₁ u₂ = true) :
    (mndEdgeBool G u₁ v = mndEdgeBool G u₂ v) ∧
    (mndArcBool G u₁ v = mndArcBool G u₂ v) ∧
    (mndArcBool G v u₁ = mndArcBool G v u₂) := by
  have heq : gf4Entry G u₁ v = gf4Entry G u₂ v := by
    simp only [cwSameExt, List.all_eq_true, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hsame
    exact hsame v ⟨hvV, hvW⟩
  let u1g : {w // w ∈ G.vertices} := ⟨u₁, (hV_mem u₁).mp (hW_sub.subset hu₁)⟩
  let u2g : {w // w ∈ G.vertices} := ⟨u₂, (hV_mem u₂).mp (hW_sub.subset hu₂)⟩
  let vg : {w // w ∈ G.vertices} := ⟨v, (hV_mem v).mp hvV⟩
  rw [gf4Entry_eq_mixedGF4Matrix G u1g vg, gf4Entry_eq_mixedGF4Matrix G u2g vg] at heq
  obtain ⟨he, ha1, ha2⟩ := (mixedGF4Matrix_eq_iff_inc hacyc).mp heq
  have hedge_iff : ∀ a b : {w // w ∈ G.vertices},
      mndEdgeBool G a.1 b.1 = true ↔ G.toMixedGraph.Edge a b := fun a b ↦ by
    rw [MixedGraphInstance.toMixedGraph_edge_iff, mndEdgeBool_eq_true_iff_mem]
    simp [Subtype.ext_iff]
  have harc_iff : ∀ a b : {w // w ∈ G.vertices},
      mndArcBool G a.1 b.1 = true ↔ G.toMixedGraph.Arc a b := fun a b ↦ by
    rw [MixedGraphInstance.toMixedGraph_arc_iff, mndArcBool_eq_true_iff_mem]
    simp [Subtype.ext_iff]
  refine ⟨Bool.eq_iff_iff.mpr ((hedge_iff u1g vg).trans (he.trans (hedge_iff u2g vg).symm)),
    Bool.eq_iff_iff.mpr ((harc_iff u1g vg).trans (ha1.trans (harc_iff u2g vg).symm)),
    Bool.eq_iff_iff.mpr ((harc_iff vg u1g).trans (ha2.trans (harc_iff vg u2g).symm))⟩

/-- Exact join-table characterization for an internal node `W = Wl ⊔ Wr`. -/
private theorem cwJoinTables_mem_iff {G : MixedGraphInstance} (hacyc : G.toMixedGraph.IsAcyclic)
    {V W Wl Wr : List ℕ} (hV_nd : V.Nodup) (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices)
    (hW_sub : List.Sublist W V) (hWl_sub : List.Sublist Wl V) (hWr_sub : List.Sublist Wr V)
    (hcov : ∀ v, v ∈ W ↔ v ∈ Wl ∨ v ∈ Wr) (hdisj : ∀ v, v ∈ Wl → v ∉ Wr)
    {R k P : ℕ} (hW_rk : cwCutRank G V W ≤ R) (hP : 2 ^ (k * 4 ^ R) ≤ P)
    {tL tR : List CwProfile}
    (htL : ∀ p, p ∈ tL ↔ ∃ c, IsValidSubColoring G Wl k c ∧ p = cwRealizeProf G V Wl k c)
    (htR : ∀ p, p ∈ tR ↔ ∃ c, IsValidSubColoring G Wr k c ∧ p = cwRealizeProf G V Wr k c) :
    ∀ p, p ∈ cwJoinTables G V W Wl Wr k P tL tR ↔
      ∃ c, IsValidSubColoring G W k c ∧ p = cwRealizeProf G V W k c := by
  classical
  set repsL := cwExtReps G V Wl
  set repsR := cwExtReps G V Wr
  set repsW := cwExtReps G V W
  have hrepsW_len : repsW.length ≤ 4 ^ R :=
    cwExtReps_length_le_four_pow G V hV_nd hV_mem W hW_sub hW_rk
  have hP' : 2 ^ (k * repsW.length) ≤ P :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hrepsW_len)).trans hP
  have hcomb_shape : ∀ pL pR,
      (cwCombineProf G V W repsL repsR repsW k pL pR).length = repsW.length ∧
      ∀ m ∈ cwCombineProf G V W repsL repsR repsW k pL pR, m.length = k := fun pL pR ↦ by
    unfold cwCombineProf
    refine ⟨by simp, fun m hm ↦ ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; simp
  have hraw_shape : ∀ p ∈ (tL.flatMap fun pL ↦
        (tR.filter fun pR ↦ cwProfCompat G repsL repsR k pL pR).map fun pR ↦
          cwCombineProf G V W repsL repsR repsW k pL pR),
      p.length = repsW.length ∧ ∀ m ∈ p, m.length = k := by
    intro p hp
    obtain ⟨pL, _, hp2⟩ := List.mem_flatMap.mp hp
    obtain ⟨pR, _, rfl⟩ := List.mem_map.mp hp2
    exact hcomb_shape pL pR
  obtain ⟨hL_sub, hL_cov, _⟩ := cwExtReps_props G V Wl
  obtain ⟨hR_sub, hR_cov, _⟩ := cwExtReps_props G V Wr
  obtain ⟨hW_sub_reps, _, _⟩ := cwExtReps_props G V W
  -- Pairwise adjacency between `u ∈ Wl` and `v ∈ Wr` equals adjacency of their representatives:
  have hadj_rep : ∀ (u v : ℕ) (hu : u ∈ Wl) (hv : v ∈ Wr) (i : ℕ) (hi : i < repsL.length)
      (j : ℕ) (hj : j < repsR.length),
      cwSameExt G V Wl repsL[i] u = true → cwSameExt G V Wr repsR[j] v = true →
      mndEdgeBool G u v = mndEdgeBool G repsL[i] repsR[j] ∧
      mndArcBool G u v = mndArcBool G repsL[i] repsR[j] ∧
      mndArcBool G v u = mndArcBool G repsR[j] repsL[i] := by
    intro u v hu hv i hi j hj hsu hsv
    have hri_Wl : repsL[i] ∈ Wl := hL_sub _ (List.getElem_mem hi)
    have hrj_Wr : repsR[j] ∈ Wr := hR_sub _ (List.getElem_mem hj)
    have hv_notL : v ∉ Wl := fun h ↦ hdisj v h hv
    have hri_notR : repsL[i] ∉ Wr := hdisj _ hri_Wl
    obtain ⟨h1e, h1a, h1b⟩ := adj_iff_of_cwSameExt hacyc hV_mem hWl_sub hri_Wl hu
      (hWr_sub.subset hv) hv_notL hsu
    obtain ⟨h2e, h2a, h2b⟩ := adj_iff_of_cwSameExt hacyc hV_mem hWr_sub hrj_Wr hv
      (hWl_sub.subset hri_Wl) hri_notR hsv
    refine ⟨by rw [← h1e, mndEdgeBool_symm, ← h2e, mndEdgeBool_symm],
      by rw [← h1a, ← h2b],
      by rw [← h1b, ← h2a]⟩
  -- Compatibility iff cross-edges/arcs between `cL` and `cR` are valid:
  have hcompat_iff : ∀ (cL : {u // u ∈ Wl} → Fin k) (cR : {u // u ∈ Wr} → Fin k),
      cwProfCompat G repsL repsR k (cwRealizeProf G V Wl k cL) (cwRealizeProf G V Wr k cR) = true ↔
        (∀ (u : {w // w ∈ Wl}) (v : {w // w ∈ Wr}),
          (mndEdgeBool G u.1 v.1 = true → cL u ≠ cR v) ∧
          (mndArcBool G u.1 v.1 = true → cL u < cR v) ∧
          (mndArcBool G v.1 u.1 = true → cR v < cL u)) := by
    intro cL cR
    unfold cwProfCompat
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · intro hcomp u v
      obtain ⟨rL, hrL, hsL⟩ := hL_cov u.1 u.2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
      obtain ⟨rR, hrR, hsR⟩ := hR_cov v.1 v.2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrR
      obtain ⟨he_eq, ha1_eq, ha2_eq⟩ := hadj_rep u.1 v.1 u.2 v.2 i hi j hj hsL hsR
      have hij := hcomp i hi j hj
      have hgetL : repsL.getD i 0 = repsL[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hgetR : repsR.getD j 0 = repsR[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hgetL, hgetR] at hij
      have hmL : ((cwRealizeProf G V Wl k cL).getD i []).getD (cL u).1 false = true :=
        (cwRealizeProf_getD G V Wl k cL hi (cL u).2).mpr ⟨u, hsL, rfl⟩
      have hmR : ((cwRealizeProf G V Wr k cR).getD j []).getD (cR v).1 false = true :=
        (cwRealizeProf_getD G V Wr k cR hj (cR v).2).mpr ⟨v, hsR, rfl⟩
      refine ⟨fun he hceq ↦ ?_, fun ha ↦ ?_, fun hb ↦ ?_⟩
      · rcases hij.1.1 with hno | hall
        · rw [he_eq] at he; exact Bool.false_ne_true (hno.symm.trans he)
        · have h1 := hall (cL u).1 (cL u).2
          rw [← hceq] at hmR; rw [hmL, hmR] at h1; exact Bool.false_ne_true h1.symm
      · rcases hij.1.2 with hno | hall
        · rw [ha1_eq] at ha; exact (Bool.false_ne_true (hno.symm.trans ha)).elim
        · rcases hall (cL u).1 (cL u).2 (cR v).1 (cR v).2 with hno2 | hlt
          · rw [hmL, hmR] at hno2; exact (Bool.false_ne_true hno2.symm).elim
          · exact hlt
      · rcases hij.2 with hno | hall
        · rw [ha2_eq] at hb; exact (Bool.false_ne_true (hno.symm.trans hb)).elim
        · rcases hall (cL u).1 (cL u).2 (cR v).1 (cR v).2 with hno2 | hlt
          · rw [hmL, hmR] at hno2; exact (Bool.false_ne_true hno2.symm).elim
          · exact hlt
    · intro hvalid i hi j hj
      have hgetL : repsL.getD i 0 = repsL[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hgetR : repsR.getD j 0 = repsR[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hgetL, hgetR]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases he : mndEdgeBool G repsL[i] repsR[j] = true
        · right; intro col hcol
          by_contra hboth
          have hb' : (((cwRealizeProf G V Wl k cL).getD i []).getD col false &&
              ((cwRealizeProf G V Wr k cR).getD j []).getD col false) = true :=
            Bool.eq_true_of_not_eq_false hboth
          rw [Bool.and_eq_true] at hb'
          obtain ⟨u, hsu, hcu⟩ := (cwRealizeProf_getD G V Wl k cL hi hcol).mp hb'.1
          obtain ⟨v, hsv, hcv⟩ := (cwRealizeProf_getD G V Wr k cR hj hcol).mp hb'.2
          obtain ⟨he_eq, _, _⟩ := hadj_rep u.1 v.1 u.2 v.2 i hi j hj hsu hsv
          exact (hvalid u v).1 (he_eq.trans he) (Fin.ext (hcu.trans hcv.symm))
        · exact Or.inl (Bool.eq_false_iff.mpr he)
      · by_cases ha : mndArcBool G repsL[i] repsR[j] = true
        · right; intro c₁ hc₁ c₂ hc₂
          by_cases hboth : (((cwRealizeProf G V Wl k cL).getD i []).getD c₁ false &&
              ((cwRealizeProf G V Wr k cR).getD j []).getD c₂ false) = true
          · right
            rw [Bool.and_eq_true] at hboth
            obtain ⟨u, hsu, hcu⟩ := (cwRealizeProf_getD G V Wl k cL hi hc₁).mp hboth.1
            obtain ⟨v, hsv, hcv⟩ := (cwRealizeProf_getD G V Wr k cR hj hc₂).mp hboth.2
            obtain ⟨_, ha_eq, _⟩ := hadj_rep u.1 v.1 u.2 v.2 i hi j hj hsu hsv
            have hlt := (hvalid u v).2.1 (ha_eq.trans ha)
            change (cL u).1 < (cR v).1 at hlt
            omega
          · exact Or.inl (Bool.eq_false_iff.mpr hboth)
        · exact Or.inl (Bool.eq_false_iff.mpr ha)
      · by_cases hb : mndArcBool G repsR[j] repsL[i] = true
        · right; intro c₁ hc₁ c₂ hc₂
          by_cases hboth : (((cwRealizeProf G V Wl k cL).getD i []).getD c₁ false &&
              ((cwRealizeProf G V Wr k cR).getD j []).getD c₂ false) = true
          · right
            rw [Bool.and_eq_true] at hboth
            obtain ⟨u, hsu, hcu⟩ := (cwRealizeProf_getD G V Wl k cL hi hc₁).mp hboth.1
            obtain ⟨v, hsv, hcv⟩ := (cwRealizeProf_getD G V Wr k cR hj hc₂).mp hboth.2
            obtain ⟨_, _, hb_eq⟩ := hadj_rep u.1 v.1 u.2 v.2 i hi j hj hsu hsv
            have hlt := (hvalid u v).2.2 (hb_eq.trans hb)
            change (cR v).1 < (cL u).1 at hlt
            omega
          · exact Or.inl (Bool.eq_false_iff.mpr hboth)
        · exact Or.inl (Bool.eq_false_iff.mpr hb)
  -- Combining realized profiles yields the parent coloring's realized profile:
  have hcombine_eq : ∀ (c : {u // u ∈ W} → Fin k),
      let cL : {u // u ∈ Wl} → Fin k := fun u ↦ c ⟨u.1, (hcov u.1).mpr (Or.inl u.2)⟩
      let cR : {u // u ∈ Wr} → Fin k := fun u ↦ c ⟨u.1, (hcov u.1).mpr (Or.inr u.2)⟩
      cwCombineProf G V W repsL repsR repsW k
        (cwRealizeProf G V Wl k cL) (cwRealizeProf G V Wr k cR) = cwRealizeProf G V W k c := by
    intro c cL cR
    unfold cwCombineProf cwRealizeProf
    refine List.ext_getElem (by simp [repsW]) fun t ht₁ ht₂ ↦ ?_
    have ht : t < repsW.length := by simpa using ht₁
    simp only [List.getElem_map]
    refine List.ext_getElem (by simp) fun col hcol₁ hcol₂ ↦ ?_
    have hcol : col < k := by simpa using hcol₁
    simp only [List.getElem_map, List.getElem_range]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, hcond⟩ | ⟨j, hj, hcond⟩)
      · have hi' : i < repsL.length := List.mem_range.mp hi
        rw [Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
          Option.getD_some] at hcond
        obtain ⟨u, hsu, hcu⟩ := (cwRealizeProf_getD G V Wl k cL hi' hcol).mp hcond.2
        have hsuW : cwSameExt G V W repsL[i] u.1 = true :=
          cwSameExt_mono (fun v hv ↦ (hcov v).mpr (Or.inl hv)) hsu
        exact ⟨⟨u.1, (hcov u.1).mpr (Or.inl u.2)⟩, cwSameExt_trans G V W hcond.1 hsuW, hcu⟩
      · have hj' : j < repsR.length := List.mem_range.mp hj
        rw [Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
          Option.getD_some] at hcond
        obtain ⟨v, hsv, hcv⟩ := (cwRealizeProf_getD G V Wr k cR hj' hcol).mp hcond.2
        have hsvW : cwSameExt G V W repsR[j] v.1 = true :=
          cwSameExt_mono (fun x hx ↦ (hcov x).mpr (Or.inr hx)) hsv
        exact ⟨⟨v.1, (hcov v.1).mpr (Or.inr v.2)⟩, cwSameExt_trans G V W hcond.1 hsvW, hcv⟩
    · rintro ⟨u, hsu, hcu⟩
      rcases (hcov u.1).mp u.2 with huL | huR
      · left
        obtain ⟨rL, hrL, hsrL⟩ := hL_cov u.1 huL
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrL
        refine ⟨i, List.mem_range.mpr hi, ?_⟩
        rw [Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some]
        have hsrLW : cwSameExt G V W u.1 repsL[i] = true :=
          cwSameExt_symm G V W (cwSameExt_mono (fun v hv ↦ (hcov v).mpr (Or.inl hv)) hsrL)
        exact ⟨cwSameExt_trans G V W hsu hsrLW,
          (cwRealizeProf_getD G V Wl k cL hi hcol).mpr ⟨⟨u.1, huL⟩, hsrL, hcu⟩⟩
      · right
        obtain ⟨rR, hrR, hsrR⟩ := hR_cov u.1 huR
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrR
        refine ⟨j, List.mem_range.mpr hj, ?_⟩
        rw [Bool.and_eq_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          Option.getD_some]
        have hsrRW : cwSameExt G V W u.1 repsR[j] = true :=
          cwSameExt_symm G V W (cwSameExt_mono (fun v hv ↦ (hcov v).mpr (Or.inr hv)) hsrR)
        exact ⟨cwSameExt_trans G V W hsu hsrRW,
          (cwRealizeProf_getD G V Wr k cR hj hcol).mpr ⟨⟨u.1, huR⟩, hsrR, hcu⟩⟩
  -- Put everything together via `cwDedupTake_mem_iff`:
  intro p
  unfold cwJoinTables
  rw [cwDedupTake_mem_iff _ hraw_shape hP', List.mem_flatMap]
  constructor
  · rintro ⟨pL, hpL, hp2⟩
    obtain ⟨pR, hpR_f, rfl⟩ := List.mem_map.mp hp2
    obtain ⟨hpR, hcomp⟩ := List.mem_filter.mp hpR_f
    obtain ⟨cL, hcL, rfl⟩ := (htL pL).mp hpL
    obtain ⟨cR, hcR, rfl⟩ := (htR pR).mp hpR
    have hcross := (hcompat_iff cL cR).mp hcomp
    let c : {u // u ∈ W} → Fin k := fun u ↦
      if h : u.1 ∈ Wl then cL ⟨u.1, h⟩ else cR ⟨u.1, ((hcov u.1).mp u.2).resolve_left h⟩
    have hc_val : IsValidSubColoring G W k c := by
      constructor
      · intro u v he
        dsimp only [c]
        by_cases hu : u.1 ∈ Wl <;> by_cases hv : v.1 ∈ Wl
        · simp only [hu, hv, ↓reduceDIte]; exact hcL.1 ⟨u.1, hu⟩ ⟨v.1, hv⟩ he
        · simp only [hu, hv, ↓reduceDIte]
          exact (hcross ⟨u.1, hu⟩ ⟨v.1, ((hcov v.1).mp v.2).resolve_left hv⟩).1 he
        · simp only [hu, hv, ↓reduceDIte]
          exact Ne.symm ((hcross ⟨v.1, hv⟩ ⟨u.1, ((hcov u.1).mp u.2).resolve_left hu⟩).1
            (mndEdgeBool_symm G u.1 v.1 ▸ he))
        · simp only [hu, hv, ↓reduceDIte]
          exact hcR.1 ⟨u.1, ((hcov u.1).mp u.2).resolve_left hu⟩
            ⟨v.1, ((hcov v.1).mp v.2).resolve_left hv⟩ he
      · intro u v ha
        dsimp only [c]
        by_cases hu : u.1 ∈ Wl <;> by_cases hv : v.1 ∈ Wl
        · simp only [hu, hv, ↓reduceDIte]; exact hcL.2 ⟨u.1, hu⟩ ⟨v.1, hv⟩ ha
        · simp only [hu, hv, ↓reduceDIte]
          exact (hcross ⟨u.1, hu⟩ ⟨v.1, ((hcov v.1).mp v.2).resolve_left hv⟩).2.1 ha
        · simp only [hu, hv, ↓reduceDIte]
          exact (hcross ⟨v.1, hv⟩ ⟨u.1, ((hcov u.1).mp u.2).resolve_left hu⟩).2.2 ha
        · simp only [hu, hv, ↓reduceDIte]
          exact hcR.2 ⟨u.1, ((hcov u.1).mp u.2).resolve_left hu⟩
            ⟨v.1, ((hcov v.1).mp v.2).resolve_left hv⟩ ha
    have hc_eqL : (fun u : {w // w ∈ Wl} ↦ c ⟨u.1, (hcov u.1).mpr (Or.inl u.2)⟩) = cL :=
      funext fun u ↦ by simp [c, u.2]
    have hc_eqR : (fun u : {w // w ∈ Wr} ↦ c ⟨u.1, (hcov u.1).mpr (Or.inr u.2)⟩) = cR :=
      funext fun u ↦ by
        have hnot : u.1 ∉ Wl := fun h ↦ hdisj u.1 h u.2
        simp [c, hnot]
    refine ⟨c, hc_val, ?_⟩
    have hcomb := hcombine_eq c
    dsimp only at hcomb
    rw [hc_eqL, hc_eqR] at hcomb
    exact hcomb
  · rintro ⟨c, hc, rfl⟩
    let cL : {u // u ∈ Wl} → Fin k := fun u ↦ c ⟨u.1, (hcov u.1).mpr (Or.inl u.2)⟩
    let cR : {u // u ∈ Wr} → Fin k := fun u ↦ c ⟨u.1, (hcov u.1).mpr (Or.inr u.2)⟩
    have hcL : IsValidSubColoring G Wl k cL :=
      ⟨fun u v he ↦ hc.1 _ _ he, fun u v ha ↦ hc.2 _ _ ha⟩
    have hcR : IsValidSubColoring G Wr k cR :=
      ⟨fun u v he ↦ hc.1 _ _ he, fun u v ha ↦ hc.2 _ _ ha⟩
    have hcomp : cwProfCompat G repsL repsR k (cwRealizeProf G V Wl k cL)
        (cwRealizeProf G V Wr k cR) = true :=
      (hcompat_iff cL cR).mpr fun u v ↦ ⟨fun he ↦ hc.1 _ _ he, fun ha ↦ hc.2 _ _ ha,
        fun hb ↦ hc.2 _ _ hb⟩
    refine ⟨cwRealizeProf G V Wl k cL, (htL _).mpr ⟨cL, hcL, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨cwRealizeProf G V Wr k cR,
      List.mem_filter.mpr ⟨(htR _).mpr ⟨cR, hcR, rfl⟩, hcomp⟩, hcombine_eq c⟩

/-- **Exact decision equivalence of `cwColorDP`**: on any acyclic `G` with a valid width-`R`
cut-rank decomposition `nodes` and `2 ^ (k * 4 ^ R) ≤ P`, `cwColorDP G V k P nodes = true` iff
`G.toMixedGraph.Colorable k`. -/
theorem cwColorDP_eq_true_iff (G : MixedGraphInstance) (hacyc : G.toMixedGraph.IsAcyclic)
    (V : List ℕ) (hV_nd : V.Nodup) (hV_mem : ∀ v, v ∈ V ↔ v ∈ G.vertices)
    {R k P : ℕ} (nodes : List CwNode) (hvalid : IsValidCwDecomp G V R nodes)
    (hP : 2 ^ (k * 4 ^ R) ≤ P) :
    cwColorDP G V k P nodes = true ↔ G.toMixedGraph.Colorable k := by
  classical
  unfold cwColorDP
  by_cases hV : V.isEmpty = true
  · simp only [hV, ↓reduceIte, true_iff]
    have hVnil : V = [] := List.isEmpty_iff.mp hV
    refine ⟨{ color := fun v ↦ absurd ((hV_mem v.1).mpr v.2) (by simp [hVnil])
              valid_edge := fun {u} _ ↦ absurd ((hV_mem u.1).mpr u.2) (by simp [hVnil])
              valid_arc := fun {u} _ ↦ absurd ((hV_mem u.1).mpr u.2) (by simp [hVnil]) }⟩
  · have hVf : V.isEmpty = false := Bool.eq_false_iff.mpr hV
    have hV_ne : V ≠ [] := fun h ↦ hV (by simp [h])
    simp only [hVf, Bool.false_eq_true, ↓reduceIte]
    set n := nodes.length
    set par : CwDPPar := (((G, V), (k, P)), nodes)
    have hfold_inv : ∀ t ≤ n,
        let revTbl := (List.range t).foldl (cwDPStep par) []
        revTbl.length = t ∧
        ∀ s (hs : s < t),
          ∀ p, p ∈ revTbl.getD s [] ↔
            ∃ c, IsValidSubColoring G (nodes.getD (n - 1 - s) ([], (0, 0))).1 k c ∧
              p = cwRealizeProf G V (nodes.getD (n - 1 - s) ([], (0, 0))).1 k c := by
      intro t ht; induction t with
      | zero => exact ⟨rfl, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
      | succ t ih =>
        obtain ⟨hlen_t, hspec_t⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set revTbl := (List.range t).foldl (cwDPStep par) []
        have hlen_next : (cwDPStep par revTbl t).length = t + 1 := by
          unfold cwDPStep; simp [hlen_t]
        refine ⟨hlen_next, fun s hs p ↦ ?_⟩
        by_cases hst : s < t
        · have hget : (cwDPStep par revTbl t).getD s [] = revTbl.getD s [] := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
              Option.getD_some, Option.getD_some]
            unfold cwDPStep; dsimp only
            exact List.getElem_append_left (by omega)
          rw [hget]; exact hspec_t s hst p
        · have hseq : s = t := by omega
          subst s
          have hidx_lt : n - 1 - t < n := by omega
          set idx := n - 1 - t
          have hnd_eq : nodes.getD idx ([], (0, 0)) = nodes[idx] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          rw [hnd_eq]
          have hget : (cwDPStep par revTbl t).getD t [] =
              if decide (nodes[idx].1.length ≤ 1) then cwLeafProfs k P
              else cwJoinTables G V nodes[idx].1
                (nodes.getD nodes[idx].2.1 ([], (0, 0))).1
                (nodes.getD nodes[idx].2.2 ([], (0, 0))).1 k P
                (revTbl.getD (n - 1 - nodes[idx].2.1) [])
                (revTbl.getD (n - 1 - nodes[idx].2.2) []) := by
            unfold cwDPStep; dsimp only
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [hlen_t]), Option.getD_some,
              List.getElem_append_right (by omega)]
            simp only [hlen_t, Nat.sub_self, List.getElem_singleton]
            simp only [par, n, idx, hnd_eq]
          rw [hget]
          obtain ⟨hW_sub, hW_ge1, hW_rk, hW_int⟩ := hvalid.2 idx hidx_lt
          by_cases hleaf : nodes[idx].1.length ≤ 1
          · simp only [decide_eq_true hleaf, ↓reduceIte]
            have hlen1 : nodes[idx].1.length = 1 := by omega
            obtain ⟨v, hv_eq⟩ : ∃ v, nodes[idx].1 = [v] := by
              cases h : nodes[idx].1 with
              | nil => simp [h] at hlen1
              | cons a xs =>
                cases xs with
                | nil => exact ⟨a, rfl⟩
                | cons _ _ => simp [h] at hlen1
            have hk_le_P : k ≤ P := by
              have h1 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
              have h4 : 1 ≤ 4 ^ R := Nat.one_le_pow R 4 (by decide)
              have h2 : 2 ^ k ≤ 2 ^ (k * 4 ^ R) :=
                Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right k h4)
              omega
            have htake : ((List.range k).map fun c ↦
                [(List.range k).map fun j ↦ decide (j = c)]).take P =
                (List.range k).map fun c ↦ [(List.range k).map fun j ↦ decide (j = c)] :=
              List.take_of_length_le (by simp [hk_le_P])
            unfold cwLeafProfs; rw [htake]
            have hreps1 : cwExtReps G V [v] = [v] := by simp [cwExtReps]
            have hno_loop_e : mndEdgeBool G v v = false := mndEdgeBool_self G v
            have hno_loop_a : mndArcBool G v v = false := mndArcBool_self G v
            rw [hv_eq, List.mem_map]
            constructor
            · rintro ⟨col, hcol, rfl⟩
              have hcol' : col < k := List.mem_range.mp hcol
              let c : {u // u ∈ ([v] : List ℕ)} → Fin k := fun _ ↦ ⟨col, hcol'⟩
              refine ⟨c, ⟨fun u₁ u₂ he ↦ ?_, fun u₁ u₂ ha ↦ ?_⟩, ?_⟩
              · rw [List.mem_singleton.mp u₁.2, List.mem_singleton.mp u₂.2, hno_loop_e] at he
                exact absurd he Bool.false_ne_true
              · rw [List.mem_singleton.mp u₁.2, List.mem_singleton.mp u₂.2, hno_loop_a] at ha
                exact absurd ha Bool.false_ne_true
              · unfold cwRealizeProf; rw [hreps1]
                simp only [List.map_singleton, List.cons.injEq, and_true]
                refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
                simp only [List.getElem_map, List.getElem_range]
                rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
                constructor
                · rintro rfl; exact ⟨⟨v, List.mem_singleton.mpr rfl⟩, cwSameExt_refl G V [v] v, rfl⟩
                · rintro ⟨_, _, h⟩; exact h.symm
            · rintro ⟨c, _, rfl⟩
              refine ⟨(c ⟨v, List.mem_singleton.mpr rfl⟩).1,
                List.mem_range.mpr (c ⟨v, List.mem_singleton.mpr rfl⟩).2, ?_⟩
              unfold cwRealizeProf; rw [hreps1]
              simp only [List.map_singleton, List.cons.injEq, and_true]
              refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
              simp only [List.getElem_map, List.getElem_range]
              rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              constructor
              · rintro rfl; exact ⟨⟨v, List.mem_singleton.mpr rfl⟩, cwSameExt_refl G V [v] v, rfl⟩
              · rintro ⟨u, _, h⟩
                have hu : u = ⟨v, List.mem_singleton.mpr rfl⟩ :=
                  Subtype.ext (List.mem_singleton.mp u.2)
                rw [hu] at h; exact h.symm
          · simp only [decide_eq_false hleaf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hl_lt, hr_lt, hidx_l, hidx_r, hcov, hdisj⟩ := hW_int (by omega)
            have hWl_eq : (nodes.getD nodes[idx].2.1 ([], (0, 0))).1 = nodes[nodes[idx].2.1].1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl_lt, Option.getD_some]
            have hWr_eq : (nodes.getD nodes[idx].2.2 ([], (0, 0))).1 = nodes[nodes[idx].2.2].1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
            have hsl_lt : n - 1 - nodes[idx].2.1 < t := by omega
            have hsr_lt : n - 1 - nodes[idx].2.2 < t := by omega
            have hl_back : n - 1 - (n - 1 - nodes[idx].2.1) = nodes[idx].2.1 := by omega
            have hr_back : n - 1 - (n - 1 - nodes[idx].2.2) = nodes[idx].2.2 := by omega
            have hspecL := hspec_t (n - 1 - nodes[idx].2.1) hsl_lt
            have hspecR := hspec_t (n - 1 - nodes[idx].2.2) hsr_lt
            rw [hl_back, hWl_eq] at hspecL
            rw [hr_back, hWr_eq] at hspecR
            rw [hWl_eq, hWr_eq]
            exact cwJoinTables_mem_iff hacyc hV_nd hV_mem hW_sub
              (hvalid.2 _ hl_lt).1 (hvalid.2 _ hr_lt).1 hcov hdisj hW_rk hP hspecL hspecR p
    -- Specialize to root `s = n - 1` (`idx = 0`, `(nodes.getD 0 _).1 = V`):
    obtain ⟨hn_pos, hroot_eq⟩ := hvalid.1 hV_ne
    obtain ⟨_, hspec_n⟩ := hfold_inv n le_rfl
    set revTbl := (List.range n).foldl (cwDPStep par) []
    have hroot_spec := hspec_n (n - 1) (by omega)
    have hsub0 : n - 1 - (n - 1) = 0 := by omega
    rw [hsub0, hroot_eq] at hroot_spec
    have hnonempty_iff : (!(revTbl.getD (n - 1) []).isEmpty) = true ↔
        ∃ p, p ∈ revTbl.getD (n - 1) [] := by
      cases revTbl.getD (n - 1) [] with
      | nil => simp
      | cons a xs => simp
    rw [hnonempty_iff]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨c, hc, _⟩ := (hroot_spec p).mp hp
      refine ⟨{
        color := fun v ↦ c ⟨v.1, (hV_mem v.1).mpr v.2⟩
        valid_edge := fun {u v} he ↦ hc.1 _ _ (by
          rw [MixedGraphInstance.toMixedGraph_edge_iff] at he
          rw [mndEdgeBool_eq_true_iff_mem]; simpa [Subtype.ext_iff] using he)
        valid_arc := fun {u v} ha ↦ hc.2 _ _ (by
          rw [MixedGraphInstance.toMixedGraph_arc_iff] at ha
          rw [mndArcBool_eq_true_iff_mem]; simpa [Subtype.ext_iff] using ha) }⟩
    · rintro ⟨col⟩
      let c : {u // u ∈ V} → Fin k := fun u ↦ col.color ⟨u.1, (hV_mem u.1).mp u.2⟩
      have hc : IsValidSubColoring G V k c := ⟨fun u v he ↦ col.valid_edge (by
          rw [MixedGraphInstance.toMixedGraph_edge_iff]
          rw [mndEdgeBool_eq_true_iff_mem] at he; simpa [Subtype.ext_iff] using he),
        fun u v ha ↦ col.valid_arc (by
          rw [MixedGraphInstance.toMixedGraph_arc_iff]
          rw [mndArcBool_eq_true_iff_mem] at ha; simpa [Subtype.ext_iff] using ha)⟩
      exact ⟨cwRealizeProf G V V k c, (hroot_spec _).mpr ⟨c, hc, rfl⟩⟩

/-- Length bound on `cwExtReps`. -/
theorem length_cwExtReps_le (G : MixedGraphInstance) (V W : List ℕ) :
    (cwExtReps G V W).length ≤ W.length := by
  have hfold_l : ∀ (xs acc : List ℕ),
      (xs.foldl (fun reps u ↦
        if reps.any (cwSameExt G V W · u) then reps else reps ++ [u])
        acc).length ≤ acc.length + xs.length := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons u rest ih =>
      intro acc; simp only [List.foldl_cons, List.length_cons]
      split_ifs
      · exact (ih acc).trans (by omega)
      · exact (ih (acc ++ [u])).trans (by simp; omega)
  simpa [cwExtReps] using hfold_l W []

/-- Bounded-growth invariant for `cwDPStep` used in polynomial-time complexity bounds. -/
theorem cwDPStep_foldl_bounds (p : CwDPPar) {L : ℕ} (hP_le : p.1.2.2 ≤ L)
    (hnode_W_le : ∀ nd ∈ p.2, nd.1.length ≤ L) (t : ℕ) (ht : t ≤ p.2.length) :
    let tbl := (List.range t).foldl (cwDPStep p) []
    tbl.length = t ∧
    ∀ tab ∈ tbl, tab.length ≤ L ∧
      ∀ prof ∈ tab, prof.length ≤ L + 1 ∧ ∀ m ∈ prof, m.length = p.1.2.1 := by
  induction t with
  | zero => exact ⟨rfl, fun _ h ↦ nomatch h⟩
  | succ t iht =>
    obtain ⟨hl, hall⟩ := iht (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range t).foldl (cwDPStep p) []
    unfold cwDPStep; dsimp only
    refine ⟨by simp [hl], fun tab htab ↦ ?_⟩
    rcases List.mem_append.mp htab with h1 | h2
    · exact hall tab h1
    · rw [List.mem_singleton.mp h2]
      split_ifs with hleaf
      · refine ⟨(List.length_take_le p.1.2.2 _).trans hP_le, fun prof hp ↦ ?_⟩
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hp)
        exact ⟨by simp, fun m hm ↦ by rw [List.mem_singleton.mp hm]; simp⟩
      · obtain ⟨_, hlenP, hsubraw⟩ := cwDedupTake_props p.1.2.2 _
        refine ⟨hlenP.trans hP_le, fun prof hp ↦ ?_⟩
        obtain ⟨pL, _, hp2⟩ := List.mem_flatMap.mp (hsubraw prof hp)
        obtain ⟨pR, _, rfl⟩ := List.mem_map.mp hp2
        unfold cwCombineProf
        have hidx_lt : p.2.length - 1 - t < p.2.length := by omega
        have hW_len : ((p.2.getD (p.2.length - 1 - t) ([], (0, 0))).1).length ≤ L := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact hnode_W_le _ (List.getElem_mem hidx_lt)
        refine ⟨by simp only [List.length_map]
                   exact (length_cwExtReps_le p.1.1.1 p.1.1.2 _).trans (by omega),
          fun m hm ↦ ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; simp

end Papers.arxiv_2604_15274
