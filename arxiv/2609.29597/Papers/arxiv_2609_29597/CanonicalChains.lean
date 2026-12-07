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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2609_29597.Defs

/-!
# Breakpoint-Chain NDLCF Selection and Canonical Chain Representation

Proofs that every breakpoint chain selects a non-decreasing left-continuous piecewise-linear
function (`IsNDLCF`, and `IsNDCPWLF` when free of vertical runs), and conversely that every
`IsNDLCF` function is represented by its canonical chain over its finite set of cut abscissae,
for Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon, *KAYROS: An Anytime and
Exact Solver for the Time-Dependent Vehicle Routing Problem with Time Windows - Extended Version*
(`arXiv:2609.29597v3`).

## Main declarations

- `evalTotal_selectedFun_le_of_mem`, `exists_abscissa_subdivision`: breakpoint-ordinate upper bound
  and strict abscissa subdivision of `selectedFun β`.
- `isNDLCF_selectedFun`, `isNDCPWLF_selectedFun_of_hasNoVerticalRun`: every breakpoint chain
  selects an `IsNDLCF` (and jump-free chains select an `IsNDCPWLF`).
- `IsLocallyAffineAt`, `cutAbscissae`, `canonicalChain`: local affinity predicate, finite cut
  abscissae, and canonical breakpoint chain of an `IsNDLCF`.
- `representsChain_canonicalChain`, `canonicalChain_eq_nil_iff`,
  `hasNoVerticalRun_canonicalChain_of_isNDCPWLF`: exact representation and jump-free canonical
  characterization.

## Source correspondence

- `main.tex` (`arXiv:2609.29597v3`):
  - `lemma:chains` (`app:taxonomy-proofs`): `isNDLCF_selectedFun`,
    `isNDCPWLF_selectedFun_of_hasNoVerticalRun`, `IsLocallyAffineAt`, `cutAbscissae`,
    `canonicalChain`, `representsChain_canonicalChain`, `canonicalChain_eq_nil_iff`,
    `hasNoVerticalRun_canonicalChain_of_isNDCPWLF`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2609_29597

private lemma mem_takeWhile_true {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with hy
    · rcases List.mem_cons.1 hx with rfl | hxs
      · exact hy
      · exact ih hxs
    · simp at hx

private lemma affine_unique_of_two_pts {c₁ d₁ c₂ d₂ x₁ x₂ : ℝ} (hne : x₁ ≠ x₂)
    (h₁ : c₁ * x₁ + d₁ = c₂ * x₁ + d₂) (h₂ : c₁ * x₂ + d₁ = c₂ * x₂ + d₂) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  have hsub : (c₁ - c₂) * (x₁ - x₂) = 0 := by linarith
  rcases mul_eq_zero.1 hsub with hc | hx
  · have hc' : c₁ = c₂ := sub_eq_zero.1 hc
    exact ⟨hc', by subst hc'; linarith⟩
  · exact False.elim (hne (sub_eq_zero.1 hx))

private lemma linearInterp_eq_affine (p q : ℝ × ℝ) :
    ∃ c d : ℝ, ∀ t : ℝ, linearInterp p q t = c * t + d := by
  refine ⟨(q.2 - p.2) / (q.1 - p.1), p.2 - p.1 * ((q.2 - p.2) / (q.1 - p.1)), fun t ↦ ?_⟩
  rw [linearInterp_def]
  ring

private lemma linearInterp_eq_of_affine {p q : ℝ × ℝ} {c d : ℝ} (hne : p.1 ≠ q.1)
    (hp : p.2 = c * p.1 + d) (hq : q.2 = c * q.1 + d) (t : ℝ) :
    linearInterp p q t = c * t + d := by
  obtain ⟨c', d', hcd'⟩ := linearInterp_eq_affine p q
  have h₁ : c' * p.1 + d' = c * p.1 + d := by rw [← hcd', linearInterp_self_left, hp]
  have h₂ : c' * q.1 + d' = c * q.1 + d := by rw [← hcd', linearInterp_self_right hne, hq]
  obtain ⟨rfl, rfl⟩ := affine_unique_of_two_pts hne h₁ h₂
  exact hcd' t

private lemma continuous_linearInterp (p q : ℝ × ℝ) : Continuous (linearInterp p q) := by
  obtain ⟨c, d, hcd⟩ := linearInterp_eq_affine p q
  have hfun : linearInterp p q = fun t ↦ c * t + d := funext hcd
  rw [hfun]
  exact (continuous_const.mul continuous_id).add continuous_const

private lemma linearInterp_monotone {p q : ℝ × ℝ} (hpq₁ : p.1 < q.1) (hpq₂ : p.2 ≤ q.2) :
    Monotone (linearInterp p q) := by
  intro x y hxy
  rw [linearInterp_def, linearInterp_def]
  have hpos : 0 < q.1 - p.1 := sub_pos.2 hpq₁
  have hnonneg : 0 ≤ q.2 - p.2 := sub_nonneg.2 hpq₂
  have hdiv : (x - p.1) / (q.1 - p.1) ≤ (y - p.1) / (q.1 - p.1) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxy p.1) hpos.le
  linarith [mul_le_mul_of_nonneg_right hdiv hnonneg]

private lemma exists_first_at_abscissa {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {x : ℝ} (hx : ∃ p ∈ β, p.1 = x) :
    ∃ (β₁ β₂ : List (ℝ × ℝ)) (p : ℝ × ℝ),
      β = β₁ ++ p :: β₂ ∧ p.1 = x ∧ (∀ r ∈ β₁, r.1 < x) ∧
      ∀ r ∈ p :: β₂, x ≤ r.1 ∧ p.2 ≤ r.2 := by
  classical
  let P : ℝ × ℝ → Bool := fun r ↦ decide (r.1 < x)
  let β₁ := β.takeWhile P
  let R := β.dropWhile P
  have hsplit : β = β₁ ++ R := (List.takeWhile_append_dropWhile).symm
  have hR_ne : R ≠ [] := by
    intro hR
    have hβ_eq : β = β.takeWhile P := by simpa [β₁, hR] using hsplit
    obtain ⟨p₀, hp₀, hp₀x⟩ := hx
    have hP : P p₀ = true := mem_takeWhile_true (hβ_eq ▸ hp₀)
    exact (by simpa [P] using hP : p₀.1 < x).ne hp₀x
  let p := R.head hR_ne
  let β₂ := R.tail
  have hR_cons : R = p :: β₂ := (List.cons_head_tail hR_ne).symm
  have hsplit' : β = β₁ ++ p :: β₂ := hR_cons ▸ hsplit
  have hxp : x ≤ p.1 := by
    have hpP : P p = false := List.head_dropWhile_not P hR_ne
    exact not_lt.1 (decide_eq_false_iff_not.1 hpP)
  have hpw := hsplit' ▸ hβ.pairwise_le
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  have hp_le_tail : ∀ r ∈ β₂, p.1 ≤ r.1 ∧ p.2 ≤ r.2 := hpw.2.1.1
  have hpx : p.1 = x := by
    obtain ⟨q, hq, hqx⟩ := hx
    rw [hsplit', List.mem_append, List.mem_cons] at hq
    rcases hq with hq₁ | rfl | hq₂
    · have hPq : P q = true := mem_takeWhile_true hq₁
      exact False.elim ((by simpa [P] using hPq : q.1 < x).ne hqx)
    · exact hqx
    · exact le_antisymm (hqx ▸ (hp_le_tail q hq₂).1) hxp
  refine ⟨β₁, β₂, p, hsplit', hpx, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hPr : P r = true := mem_takeWhile_true hr
    simpa [P] using hPr
  rcases List.mem_cons.1 hr with rfl | hr₂
  · exact ⟨hpx.symm.le, le_rfl⟩
  · exact ⟨hpx ▸ (hp_le_tail r hr₂).1, (hp_le_tail r hr₂).2⟩

/-- At every point `p ∈ β` of a breakpoint chain, `selectedFun β` evaluates to at most `p.2`. -/
theorem evalTotal_selectedFun_le_of_mem {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    {p : ℝ × ℝ} (hp : p ∈ β) :
    evalTotal (selectedFun β) p.1 ≤ p.2 := by
  obtain ⟨β₁, β₂, p₀, hsplit, hp₀x, hfirst, hrest⟩ :=
    exists_first_at_abscissa hβ ⟨p, hp, rfl⟩
  have heval := evalTotal_selectedFun_at_first hβ hsplit (hp₀x.symm ▸ hfirst)
  rw [hp₀x] at heval
  rw [heval]
  rw [hsplit, List.mem_append] at hp
  rcases hp with hp₁ | hp₂
  · exact False.elim ((hfirst p hp₁).ne rfl)
  · exact (hrest p hp₂).2

/-- Strict interval subdivision of `(selectedFun β).Dom` induced by the distinct abscissae of a
non-empty breakpoint chain `β`, with linear interpolation on every half-open cell. -/
theorem exists_abscissa_subdivision {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β)
    (hne : β ≠ []) :
    ∃ (N : ℕ) (s : Fin (N + 1) → ℝ),
      Order.IsStrictIntervalSubdivision s (β.head hne).1 (β.getLast hne).1 ∧
      Set.range s = { x : ℝ | ∃ p ∈ β, p.1 = x } ∧
      ∀ k : Fin N, ∃ (β₁ β₂ : List (ℝ × ℝ)) (p q : ℝ × ℝ),
        β = β₁ ++ p :: q :: β₂ ∧ p.1 = s k.castSucc ∧ q.1 = s k.succ ∧ p.2 ≤ q.2 ∧
        (∀ r ∈ β₁ ++ [p], r.1 ≤ s k.castSucc) ∧ (∀ r ∈ q :: β₂, s k.succ ≤ r.1) ∧
        (∀ t ∈ Set.Ioc (s k.castSucc) (s k.succ),
          evalTotal (selectedFun β) t = linearInterp p q t) ∧
        evalTotal (selectedFun β) (s k.succ) = q.2 ∧
        rightLim (selectedFun β) (s k.castSucc) = p.2 := by
  classical
  let a := (β.head hne).1; let u := (β.getLast hne).1
  let X : Finset ℝ := (β.map Prod.fst).toFinset
  have haX : a ∈ X :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨β.head hne, List.head_mem hne, rfl⟩)
  have huX : u ∈ X :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨β.getLast hne, List.getLast_mem hne, rfl⟩)
  have hX_bounds : ∀ x ∈ X, a ≤ x ∧ x ≤ u := by
    rintro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact hβ.fst_mem_Icc hne hp
  have hpos_card : 0 < X.card := Finset.card_pos.2 ⟨a, haX⟩
  let N : ℕ := X.card - 1
  have hXN : X.card = N + 1 := by omega
  let s : Fin (N + 1) → ℝ := X.orderEmbOfFin hXN
  have hs0 : s 0 = a :=
    (Finset.orderEmbOfFin_zero hXN (Nat.succ_pos N)).trans
      (le_antisymm (X.min'_le a haX) (X.le_min' ⟨a, haX⟩ a fun x hx ↦ (hX_bounds x hx).1))
  have hslast : s (Fin.last N) = u :=
    (Finset.orderEmbOfFin_last hXN (Nat.succ_pos N)).trans
      (le_antisymm (X.max'_le ⟨u, huX⟩ u fun x hx ↦ (hX_bounds x hx).2) (X.le_max' u huX))
  have hs : Order.IsStrictIntervalSubdivision s a u :=
    Order.isStrictIntervalSubdivision_iff.2 ⟨(X.orderEmbOfFin hXN).strictMono, hs0, hslast⟩
  have hrange : Set.range s = { x : ℝ | ∃ p ∈ β, p.1 = x } := by
    rw [Finset.range_orderEmbOfFin X hXN]; ext x; simp [X]
  refine ⟨N, s, hs, hrange, fun k ↦ ?_⟩
  have hlt_cell : s k.castSucc < s k.succ := hs.apply_castSucc_lt_succ k
  let P : ℝ × ℝ → Bool := fun r ↦ decide (r.1 ≤ s k.castSucc)
  let L := β.takeWhile P; let R := β.dropWhile P
  have hLR : β = L ++ R := (List.takeWhile_append_dropWhile).symm
  have hL_ne : L ≠ [] := by
    intro hL
    have ha_le : a ≤ s k.castSucc := hs0 ▸ hs.isIntervalSubdivision.monotone (Fin.zero_le _)
    have hheadP : P (β.head hne) = true := decide_eq_true ha_le
    have hL_cons : L = β.head hne :: (β.tail.takeWhile P) := by
      dsimp only [L]; conv_lhs => rw [← List.cons_head_tail hne]
      rw [List.takeWhile_cons, ite_eq_left_iff.2 fun h ↦ absurd hheadP h]
    exact List.cons_ne_nil _ _ (hL_cons.symm.trans hL)
  have hR_ne : R ≠ [] := by
    intro hR
    have hβ_eq_L : β = β.takeWhile P := by simpa [L, hR] using hLR
    have hu_mem : β.getLast hne ∈ β.takeWhile P := by rw [← hβ_eq_L]; exact List.getLast_mem hne
    have hPu : P (β.getLast hne) = true := mem_takeWhile_true hu_mem
    have hu_le : u ≤ s k.castSucc := by simpa [P, u] using hPu
    have hsk_lt_u : s k.castSucc < u := by
      rw [← hslast]
      exact hlt_cell.trans_le (hs.isIntervalSubdivision.monotone (Fin.le_last k.succ))
    exact hsk_lt_u.not_ge hu_le
  let p := L.getLast hL_ne; let β₁ := L.dropLast
  let q := R.head hR_ne; let β₂ := R.tail
  have hL_eq : L = β₁ ++ [p] := (List.dropLast_append_getLast hL_ne).symm
  have hR_eq : R = q :: β₂ := (List.cons_head_tail hR_ne).symm
  have hsplit : β = β₁ ++ p :: q :: β₂ := by simpa [hL_eq, hR_eq] using hLR
  have hL_le : ∀ r ∈ β₁ ++ [p], r.1 ≤ s k.castSucc := fun r hr ↦ by
    have hr_tw : r ∈ β.takeWhile P := by change r ∈ L; rw [hL_eq]; exact hr
    have hPr : P r = true := mem_takeWhile_true hr_tw
    simpa [P] using hPr
  have hq_gt : s k.castSucc < q.1 :=
    not_le.1 (decide_eq_false_iff_not.1 (List.head_dropWhile_not P hR_ne))
  have hpw := (by simpa [hL_eq, hR_eq] using hLR : β = (β₁ ++ [p]) ++ (q :: β₂)) ▸ hβ.pairwise_le
  rw [List.pairwise_append] at hpw
  have hp_eq : p.1 = s k.castSucc := by
    have hex_lo : s k.castSucc ∈ { x : ℝ | ∃ r ∈ β, r.1 = x } := hrange ▸ ⟨k.castSucc, rfl⟩
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := hex_lo
    rw [hLR, List.mem_append] at hr₀
    rcases hr₀ with hrL | hrR
    · have hp_le : p.1 ≤ s k.castSucc := hL_le p (by simp)
      rw [hL_eq, List.mem_append, List.mem_singleton] at hrL
      rcases hrL with hr₁ | rfl
      · have hpwL := hpw.1; rw [List.pairwise_append] at hpwL
        linarith [(hpwL.2.2 r₀ hr₁ p (List.mem_singleton_self p)).1]
      · exact hr₀_eq
    · rw [hR_eq, List.mem_cons] at hrR; have hpwR := hpw.2.1; rw [List.pairwise_cons] at hpwR
      rcases hrR with rfl | hr₂
      · exact False.elim (hq_gt.ne hr₀_eq.symm)
      · exact False.elim ((hq_gt.trans_le (hpwR.1 r₀ hr₂).1).ne hr₀_eq.symm)
  have hq_eq : q.1 = s k.succ := by
    have hex_hi : s k.succ ∈ { x : ℝ | ∃ r ∈ β, r.1 = x } := hrange ▸ ⟨k.succ, rfl⟩
    obtain ⟨r₁, hr₁, hr₁_eq⟩ := hex_hi
    rw [hLR, List.mem_append] at hr₁
    have hq_le_succ : q.1 ≤ s k.succ := by
      rcases hr₁ with hrL | hrR
      · exact False.elim ((hlt_cell.trans_le (hr₁_eq ▸ hL_le r₁ (hL_eq ▸ hrL))).false)
      · rw [hR_eq, List.mem_cons] at hrR; have hpwR := hpw.2.1; rw [List.pairwise_cons] at hpwR
        rcases hrR with rfl | hr₂
        · exact hr₁_eq.le
        · exact hr₁_eq ▸ (hpwR.1 r₁ hr₂).1
    have hq_ran : q.1 ∈ Set.range s := by rw [hrange]; exact ⟨q, by simp [hsplit], rfl⟩
    obtain ⟨m, hm⟩ := hq_ran
    have hkm : k.castSucc < m := hs.strictMono.lt_iff_lt.1 (hm ▸ hq_gt)
    have hmk : m ≤ k.succ := hs.strictMono.le_iff_le.1 (hm ▸ hq_le_succ)
    have hm_eq : m = k.succ := by
      apply Fin.ext; change m.val = k.val + 1
      have hkm' : k.val < m.val := hkm; have hmk' : m.val ≤ k.val + 1 := hmk; omega
    exact hm.symm.trans (congrArg s hm_eq)
  have hR_ge : ∀ r ∈ q :: β₂, s k.succ ≤ r.1 := by
    have hpwR := hpw.2.1; rw [List.pairwise_cons] at hpwR
    rintro r hr; rcases List.mem_cons.1 hr with rfl | hr₂
    · exact hq_eq.symm.le
    · exact hq_eq ▸ (hpwR.1 r hr₂).1
  have hpq_snd : p.2 ≤ q.2 := (hpw.2.2 p (by simp) q List.mem_cons_self).2
  have hq_val : evalTotal (selectedFun β) (s k.succ) = q.2 :=
    hq_eq ▸ evalTotal_selectedFun_at_first hβ (by simp [hsplit] : β = (β₁ ++ [p]) ++ q :: β₂)
      fun r hr ↦ (hL_le r hr).trans_lt (hq_eq ▸ hlt_cell)
  have hp_rlim : rightLim (selectedFun β) (s k.castSucc) = p.2 :=
    hp_eq ▸ rightLim_selectedFun_at_last hβ hsplit (hp_eq ▸ hq_eq ▸ hlt_cell)
  refine ⟨β₁, β₂, p, q, hsplit, hp_eq, hq_eq, hpq_snd, hL_le, hR_ge, fun t ht ↦ ?_,
    hq_val, hp_rlim⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [hq_val, ← hq_eq, linearInterp_self_right (hp_eq ▸ hq_eq ▸ hlt_cell.ne)]
  · exact evalTotal_selectedFun_between hβ hsplit ⟨hp_eq ▸ ht.1, hq_eq ▸ ht_lt⟩

/-- Every breakpoint chain selects a non-decreasing left-continuous piecewise-linear partial
function (`IsNDLCF`). -/
theorem isNDLCF_selectedFun {β : List (ℝ × ℝ)} (hβ : IsBreakpointChain β) :
    IsNDLCF (selectedFun β) := by
  by_cases hne : β = []
  · subst hne; rw [selectedFun_nil]; exact isNDLCF_emptyPFun
  · obtain ⟨N, s, hs, _, hcells⟩ := exists_abscissa_subdivision hβ hne
    let a := (β.head hne).1; let u := (β.getLast hne).1
    have hdom : (selectedFun β).Dom = Set.Icc a u := dom_selectedFun_of_ne_nil hne
    have hleft :
        ∀ t ∈ Set.Ioc a u, ContinuousWithinAt (evalTotal (selectedFun β)) (Set.Iio t) t := by
      intro t ht; obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ioc ht
      obtain ⟨_, _, p, q, _, _, _, _, _, _, hIoc, _, _⟩ := hcells k
      have heq : evalTotal (selectedFun β) =ᶠ[nhdsWithin t (Set.Iio t)] linearInterp p q := by
        filter_upwards [Ioo_mem_nhdsLT hk.1] with x hx; exact hIoc x ⟨hx.1, hx.2.le.trans hk.2⟩
      exact ((continuous_linearInterp p q).continuousWithinAt).congr_of_eventuallyEq heq (hIoc t hk)
    have hpieces : ∀ k : Fin N, ∃ c d : ℝ,
        ∀ t ∈ Set.Ioo (s k.castSucc) (s k.succ), evalTotal (selectedFun β) t = c * t + d := by
      intro k; obtain ⟨_, _, p, q, _, _, _, _, _, _, hIoc, _, _⟩ := hcells k
      obtain ⟨c, d, hcd⟩ := linearInterp_eq_affine p q
      exact ⟨c, d, fun t ht ↦ (hIoc t (Set.Ioo_subset_Ioc_self ht)).trans (hcd t)⟩
    have hnode_mono : Monotone (fun i : Fin (N + 1) ↦ evalTotal (selectedFun β) (s i)) := by
      refine Fin.monotone_iff_le_succ.2 fun k ↦ ?_
      obtain ⟨_, _, p, q, hsplit, hp_eq, _, hpq_snd, _, _, _, hq_val, _⟩ := hcells k
      exact (hp_eq ▸ evalTotal_selectedFun_le_of_mem hβ (by simp [hsplit])).trans
        (hpq_snd.trans hq_val.symm.le)
    have hmono : MonotoneOn (evalTotal (selectedFun β)) (selectedFun β).Dom := by
      rw [hdom]; intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt_xy
      · exact le_rfl
      · obtain ⟨j, hj, _⟩ :=
          hs.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hx.1.trans_lt hlt_xy, hy.2⟩
        obtain ⟨_, _, pj, qj, hsplit_j, hpj_eq, hqj_eq, hpqj_snd, _, _, hIoc_j, _, _⟩ := hcells j
        have hpj_lt_qj : pj.1 < qj.1 := hpj_eq ▸ hqj_eq ▸ hs.apply_castSucc_lt_succ j
        have hy_ge_pj : pj.2 ≤ evalTotal (selectedFun β) y := by
          rw [hIoc_j y hj, ← linearInterp_self_left pj qj]
          exact linearInterp_monotone hpj_lt_qj hpqj_snd (hpj_eq ▸ hj.1.le)
        have hpj_ge_s : evalTotal (selectedFun β) (s j.castSucc) ≤ pj.2 :=
          hpj_eq ▸ evalTotal_selectedFun_le_of_mem hβ (by simp [hsplit_j])
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · have hs0 : evalTotal (selectedFun β) a ≤ evalTotal (selectedFun β) (s j.castSucc) := by
            have h0 : s 0 = a := hs.isIntervalSubdivision.apply_zero
            rw [← h0]; exact hnode_mono (Fin.zero_le j.castSucc)
          exact hs0.trans (hpj_ge_s.trans hy_ge_pj)
        · obtain ⟨i, hi, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hax, hx.2⟩
          obtain ⟨_, _, pi, qi, _, hpi_eq, hqi_eq, hpqi_snd, _, _, hIoc_i, hqi_val, _⟩ := hcells i
          have hpi_lt_qi : pi.1 < qi.1 := hpi_eq ▸ hqi_eq ▸ hs.apply_castSucc_lt_succ i
          have hij : i ≤ j := by
            by_contra hji
            have hlt_ji : j < i := not_le.1 hji
            have hle_ji : j.succ ≤ i.castSucc := by
              rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
              rw [Fin.lt_def] at hlt_ji; omega
            exact hlt_xy.not_ge
              ((hj.2.trans (hs.isIntervalSubdivision.monotone hle_ji)).trans hi.1.le)
          rcases eq_or_lt_of_le hij with rfl | hlt_ij
          · rw [hIoc_i x hi, hIoc_i y hj]
            exact linearInterp_monotone hpi_lt_qi hpqi_snd hlt_xy.le
          · have hx_le_qi : evalTotal (selectedFun β) x ≤ evalTotal (selectedFun β) (s i.succ) := by
              rw [hIoc_i x hi, hqi_val, ← linearInterp_self_right hpi_lt_qi.ne]
              exact linearInterp_monotone hpi_lt_qi hpqi_snd (hqi_eq ▸ hi.2)
            have hle_ij : i.succ ≤ j.castSucc := by
              rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
              rw [Fin.lt_def] at hlt_ij; omega
            exact (hx_le_qi.trans (hnode_mono hle_ij)).trans (hpj_ge_s.trans hy_ge_pj)
    exact ⟨Or.inr ⟨a, u, hs.isIntervalSubdivision.le, hdom, hleft, N, s, hs, hpieces⟩, hmono⟩

/-- Every breakpoint chain with strictly increasing abscissae (`HasNoVerticalRun`) selects a
continuous NDCPWLF (`IsNDCPWLF`). -/
theorem isNDCPWLF_selectedFun_of_hasNoVerticalRun {β : List (ℝ × ℝ)}
    (hβ : IsBreakpointChain β) (hnv : HasNoVerticalRun β) :
    IsNDCPWLF (selectedFun β) := by
  refine ⟨isNDLCF_selectedFun hβ, ?_⟩
  by_cases hne : β = []
  · subst hne; simp
  · obtain ⟨N, s, hs, _, hcells⟩ := exists_abscissa_subdivision hβ hne
    rw [dom_selectedFun_of_ne_nil hne]
    rcases Nat.eq_zero_or_pos N with hN0 | hN
    · rw [hs.eq_of_zero hN0, Set.Icc_self]; exact continuousOn_singleton _ _
    · have hcell_cont : ∀ k : Fin N,
          ContinuousOn (evalTotal (selectedFun β)) (Set.Icc (s k.castSucc) (s k.succ)) := by
        intro k
        obtain ⟨_, _, p, q, hsplit, hp_eq, _, _, _, _, hIoc, _, _⟩ := hcells k
        have hp_val : evalTotal (selectedFun β) (s k.castSucc) = p.2 := by
          have hpw := hsplit ▸ (hasNoVerticalRun_iff.1 hnv)
          rw [List.pairwise_append] at hpw
          exact hp_eq ▸ evalTotal_selectedFun_at_first hβ hsplit
            (fun r hr ↦ hpw.2.2 r hr p List.mem_cons_self)
        refine (continuous_linearInterp p q).continuousOn.congr fun t ht ↦ ?_
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · rw [hp_val, ← hp_eq, linearInterp_self_left]
        · exact hIoc t ⟨hlt, ht.2⟩
      rw [← hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ hN]
      intro x _; rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]; intro k
      by_cases hxk : x ∈ Set.Icc (s k.castSucc) (s k.succ)
      · exact hcell_cont k x hxk
      · have hnot_mem : x ∉ closure (Set.Icc (s k.castSucc) (s k.succ)) := by
          rwa [isClosed_Icc.closure_eq]
        exact @continuousWithinAt_of_notMem_closure ℝ ℝ _ _ (evalTotal (selectedFun β))
          (Set.Icc (s k.castSucc) (s k.succ)) x hnot_mem

/-- Predicate asserting that `f : ℝ → ℝ` is affine on an open neighborhood `(t - δ, t + δ)` of `t`.
-/
def IsLocallyAffineAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ δ > 0, ∃ c d : ℝ, ∀ x ∈ Set.Ioo (t - δ) (t + δ), f x = c * x + d

theorem isLocallyAffineAt_def (f : ℝ → ℝ) (t : ℝ) :
    IsLocallyAffineAt f t = (∃ δ > 0, ∃ c d : ℝ, ∀ x ∈ Set.Ioo (t - δ) (t + δ), f x = c * x + d) :=
  rfl

@[grind =]
theorem isLocallyAffineAt_iff {f : ℝ → ℝ} {t : ℝ} :
    IsLocallyAffineAt f t ↔ ∃ δ > 0, ∃ c d : ℝ, ∀ x ∈ Set.Ioo (t - δ) (t + δ), f x = c * x + d :=
  Iff.rfl

/-- Intrinsic cut-abscissa set of a non-empty `IsLCPWL` partial function `h`: endpoints `domLower h`
and `domUpper h` together with interior points where `evalTotal h` is not locally affine. -/
noncomputable def cutAbscissae (h : ℝ →. ℝ) : Set ℝ :=
  {domLower h, domUpper h} ∪
    { t ∈ Set.Ioo (domLower h) (domUpper h) | ¬ IsLocallyAffineAt (evalTotal h) t }

theorem cutAbscissae_def (h : ℝ →. ℝ) :
    cutAbscissae h =
      {domLower h, domUpper h} ∪
        { t ∈ Set.Ioo (domLower h) (domUpper h) | ¬ IsLocallyAffineAt (evalTotal h) t } := rfl

/-- For any non-empty `IsLCPWL` partial function `h`, `cutAbscissae h` is finite because every
interior non-locally-affine point must belong to the node set of any strict subdivision for `h`. -/
theorem IsLCPWL.finite_cutAbscissae {h : ℝ →. ℝ} (hh : IsLCPWL h) (hne : h.Dom.Nonempty) :
    (cutAbscissae h).Finite := by
  obtain ⟨m, s, hs, hpieces⟩ := hh.exists_subdivision_Ioc hne
  refine ((Set.finite_singleton _).insert _).union ((Set.finite_range s).subset ?_)
  intro t ⟨htIoo, hnot_aff⟩
  obtain ⟨k, hk, _⟩ :=
    hs.isIntervalSubdivision.existsUnique_mem_Ioc (Set.Ioo_subset_Ioc_self htIoo)
  rcases eq_or_lt_of_le hk.2 with rfl | hlt_hi
  · exact ⟨k.succ, rfl⟩
  · exfalso; apply hnot_aff
    obtain ⟨c, d, hIoc, _, _⟩ := hpieces k
    let δ := min (t - s k.castSucc) (s k.succ - t)
    refine ⟨δ, lt_min (sub_pos.2 hk.1) (sub_pos.2 hlt_hi), c, d, fun x hx ↦ hIoc x ⟨?_, ?_⟩⟩
    · linarith [min_le_left (t - s k.castSucc) (s k.succ - t), hx.1]
    · linarith [min_le_right (t - s k.castSucc) (s k.succ - t), hx.2]

private noncomputable def canonicalBlock (h : ℝ →. ℝ) (t : ℝ) : List (ℝ × ℝ) := by
  classical
  exact if evalTotal h t < rightLim h t ∧ t < domUpper h then
    [(t, evalTotal h t), (t, rightLim h t)]
  else
    [(t, evalTotal h t)]

/-- Canonical breakpoint chain of a partial real function `h`: returns `[]` unless `IsNDLCF h` and
`h.Dom.Nonempty`, and otherwise lists in increasing order over `cutAbscissae h` the point
`(t, evalTotal h t)`, followed by `(t, rightLim h t)` when `evalTotal h t < rightLim h t` and
`t < domUpper h`. -/
noncomputable def canonicalChain (h : ℝ →. ℝ) : List (ℝ × ℝ) := by
  classical
  exact if hh : IsNDLCF h ∧ h.Dom.Nonempty then
    (((hh.1.isLCPWL.finite_cutAbscissae hh.2).toFinset).sort (· ≤ ·)).flatMap fun t ↦
      if evalTotal h t < rightLim h t ∧ t < domUpper h then
        [(t, evalTotal h t), (t, rightLim h t)]
      else
        [(t, evalTotal h t)]
  else
    []

theorem canonicalChain_def (h : ℝ →. ℝ) :
    canonicalChain h =
      @dite (List (ℝ × ℝ)) (IsNDLCF h ∧ h.Dom.Nonempty) (Classical.propDecidable _)
        (fun hh ↦
          (((hh.1.isLCPWL.finite_cutAbscissae hh.2).toFinset).sort (· ≤ ·)).flatMap fun t ↦
            @ite (List (ℝ × ℝ)) (evalTotal h t < rightLim h t ∧ t < domUpper h)
              (Classical.propDecidable _)
              [(t, evalTotal h t), (t, rightLim h t)]
              [(t, evalTotal h t)])
        (fun _ ↦ []) := by
  unfold canonicalChain; congr 1; funext hh; congr 1; funext t; congr

@[simp, grind =]
theorem canonicalChain_emptyPFun : canonicalChain emptyPFun = [] := by
  classical simp [canonicalChain_def]

private lemma evalTotal_le_rightLim_of_isNDLCF {h : ℝ →. ℝ} (hh : IsNDLCF h)
    (hne : h.Dom.Nonempty) {t : ℝ} (ht : t ∈ Set.Icc (domLower h) (domUpper h)) :
    evalTotal h t ≤ rightLim h t := by
  obtain ⟨hdom, _⟩ := hh.isLCPWL.dom_eq_Icc_of_nonempty hne
  rcases eq_or_lt_of_le ht.2 with rfl | hlt_up
  · rw [rightLim_domUpper]
  · obtain ⟨m, s, hs, hpieces⟩ := hh.isLCPWL.exists_subdivision_Ioc hne
    obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico ⟨ht.1, hlt_up⟩
    obtain ⟨c, d, hIoc, _, _⟩ := hpieces k
    have hcont : Continuous (fun x : ℝ ↦ c * x + d) :=
      (continuous_const.mul continuous_id).add continuous_const
    have heq : (fun x ↦ c * x + d) =ᶠ[nhdsWithin t (Set.Ioi t)] evalTotal h := by
      filter_upwards [Ioo_mem_nhdsGT hk.2] with x hx
      exact (hIoc x ⟨hk.1.trans_lt hx.1, hx.2.le⟩).symm
    have htend : Tendsto (evalTotal h) (nhdsWithin t (Set.Ioi t)) (nhds (c * t + d)) :=
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq
    rw [rightLim_eq_of_tendsto hne hlt_up htend]
    have hnt : (nhdsWithin t (Set.Ioi t)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hk.2] with x hx
    exact hh.monotoneOn (hdom ▸ ht)
      (hdom ▸ ⟨ht.1.trans hx.1.le, hx.2.le.trans (hs.isIntervalSubdivision.mem_Icc k.succ).2⟩)
      hx.1.le

private lemma affine_on_Ioc_of_forall_locallyAffine {h : ℝ →. ℝ} (hh : IsLCPWL h)
    (hne : h.Dom.Nonempty) {t₁ t₂ : ℝ} (ht₁ : domLower h ≤ t₁) (hlt : t₁ < t₂)
    (ht₂ : t₂ ≤ domUpper h) (hloc : ∀ z ∈ Set.Ioo t₁ t₂, IsLocallyAffineAt (evalTotal h) z) :
    ∃ c d : ℝ, (∀ x ∈ Set.Ioc t₁ t₂, evalTotal h x = c * x + d) ∧
      rightLim h t₁ = c * t₁ + d := by
  obtain ⟨m, s, hs, hpieces⟩ := hh.exists_subdivision_Ioc hne
  let P : Finset ℝ := Finset.univ.image s
  obtain ⟨K, w, hK, hw, _, hdisj⟩ := Order.exists_strictIntervalSubdivision_disjoint_finset hlt P
  have hcell_aff : ∀ j : Fin K, ∃ c d : ℝ,
      ∀ x ∈ Set.Ioc (w j.castSucc) (w j.succ), evalTotal h x = c * x + d := by
    intro j; have hw_lt := hw.apply_castSucc_lt_succ j
    let mid := (w j.castSucc + w j.succ) / 2
    have hmid : mid ∈ Set.Ioo (w j.castSucc) (w j.succ) := by
      dsimp only [mid]; exact ⟨by linarith, by linarith⟩
    have hmid_dom : mid ∈ Set.Ioc (domLower h) (domUpper h) :=
      ⟨(ht₁.trans (hw.isIntervalSubdivision.mem_Icc j.castSucc).1).trans_lt hmid.1,
        hmid.2.le.trans ((hw.isIntervalSubdivision.mem_Icc j.succ).2.trans ht₂)⟩
    obtain ⟨k, hk, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ioc hmid_dom
    obtain ⟨c, d, hIoc_k, _, _⟩ := hpieces k
    have hlo_le : s k.castSucc ≤ w j.castSucc := by
      by_contra hlt_lo
      exact Set.disjoint_left.1 (hdisj j)
        (Finset.mem_coe.2 (Finset.mem_image_of_mem s (Finset.mem_univ k.castSucc)))
        ⟨not_le.1 hlt_lo, hk.1.trans hmid.2⟩
    have hhi_ge : w j.succ ≤ s k.succ := by
      by_contra hlt_hi
      exact Set.disjoint_left.1 (hdisj j)
        (Finset.mem_coe.2 (Finset.mem_image_of_mem s (Finset.mem_univ k.succ)))
        ⟨hmid.1.trans_le hk.2, not_le.1 hlt_hi⟩
    exact ⟨c, d, fun x hx ↦ hIoc_k x ⟨hlo_le.trans_lt hx.1, hx.2.trans hhi_ge⟩⟩
  choose cf df hcf using hcell_aff
  let j₀ : Fin K := ⟨0, hK⟩
  have hsame : ∀ n : ℕ, (hn : n < K) → cf ⟨n, hn⟩ = cf j₀ ∧ df ⟨n, hn⟩ = df j₀ := by
    intro n; induction n with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn_succ; have hn := Nat.lt_of_succ_lt hn_succ; obtain ⟨ihc, ihd⟩ := ih hn
      let j₁ : Fin K := ⟨n, hn⟩; let j₂ : Fin K := ⟨n + 1, hn_succ⟩
      have hsucc_eq : j₁.succ = j₂.castSucc := Fin.ext rfl
      let z := w j₁.succ
      have hz_Ioo : z ∈ Set.Ioo t₁ t₂ := by
        have hlo : t₁ < z :=
          (hw.isIntervalSubdivision.mem_Icc j₁.castSucc).1.trans_lt (hw.apply_castSucc_lt_succ j₁)
        have hhi : z < t₂ := by
          have hz_eq : z = w j₂.castSucc := congrArg w hsucc_eq
          rw [hz_eq]
          exact (hw.apply_castSucc_lt_succ j₂).trans_le
            (hw.isIntervalSubdivision.mem_Icc j₂.succ).2
        exact ⟨hlo, hhi⟩
      obtain ⟨δ, hδ, c, d, hcd⟩ := hloc z hz_Ioo
      let L := max (w j₁.castSucc) (z - δ)
      have hLz : L < z := max_lt (hw.apply_castSucc_lt_succ j₁) (by linarith)
      let x₁ := (2 * L + z) / 3; let x₂ := (L + 2 * z) / 3
      have hx₁_Ioo : x₁ ∈ Set.Ioo L z := by dsimp only [x₁]; exact ⟨by linarith, by linarith⟩
      have hx₂_Ioo : x₂ ∈ Set.Ioo L z := by dsimp only [x₂]; exact ⟨by linarith, by linarith⟩
      have heq₁ := affine_unique_of_two_pts (x₁ := x₁) (x₂ := x₂)
        (by dsimp only [x₁, x₂]; linarith)
        ((hcf j₁ x₁ ⟨(le_max_left _ _).trans_lt hx₁_Ioo.1, hx₁_Ioo.2.le⟩).symm.trans
          (hcd x₁ ⟨(le_max_right _ _).trans_lt hx₁_Ioo.1, by linarith [hx₁_Ioo.2]⟩))
        ((hcf j₁ x₂ ⟨(le_max_left _ _).trans_lt hx₂_Ioo.1, hx₂_Ioo.2.le⟩).symm.trans
          (hcd x₂ ⟨(le_max_right _ _).trans_lt hx₂_Ioo.1, by linarith [hx₂_Ioo.2]⟩))
      let U := min (w j₂.succ) (z + δ)
      have hzU : z < U := by
        have hz_eq : z = w j₂.castSucc := congrArg w hsucc_eq
        exact lt_min (hz_eq ▸ hw.apply_castSucc_lt_succ j₂) (by linarith)
      let y₁ := (2 * z + U) / 3; let y₂ := (z + 2 * U) / 3
      have hy₁_Ioo : y₁ ∈ Set.Ioo z U := by dsimp only [y₁]; exact ⟨by linarith, by linarith⟩
      have hy₂_Ioo : y₂ ∈ Set.Ioo z U := by dsimp only [y₂]; exact ⟨by linarith, by linarith⟩
      have heq₂ := affine_unique_of_two_pts (x₁ := y₁) (x₂ := y₂)
        (by dsimp only [y₁, y₂]; linarith)
        ((hcf j₂ y₁ ⟨(congrArg w hsucc_eq) ▸ hy₁_Ioo.1,
          hy₁_Ioo.2.le.trans (min_le_left _ _)⟩).symm.trans
          (hcd y₁ ⟨by linarith [hy₁_Ioo.1], hy₁_Ioo.2.trans_le (min_le_right _ _)⟩))
        ((hcf j₂ y₂ ⟨(congrArg w hsucc_eq) ▸ hy₂_Ioo.1,
          hy₂_Ioo.2.le.trans (min_le_left _ _)⟩).symm.trans
          (hcd y₂ ⟨by linarith [hy₂_Ioo.1], hy₂_Ioo.2.trans_le (min_le_right _ _)⟩))
      exact ⟨heq₂.1.trans (heq₁.1.symm.trans ihc), heq₂.2.trans (heq₁.2.symm.trans ihd)⟩
  have hIoc_all : ∀ x ∈ Set.Ioc t₁ t₂, evalTotal h x = cf j₀ * x + df j₀ := by
    intro x hx; obtain ⟨j, hj, _⟩ := hw.isIntervalSubdivision.existsUnique_mem_Ioc hx
    obtain ⟨hcj, hdj⟩ := hsame j.val j.isLt; exact (hcf j x hj).trans (by rw [hcj, hdj])
  have hcont : Continuous (fun x : ℝ ↦ cf j₀ * x + df j₀) :=
    (continuous_const.mul continuous_id).add continuous_const
  have heq_rlim : (fun x ↦ cf j₀ * x + df j₀) =ᶠ[nhdsWithin t₁ (Set.Ioi t₁)] evalTotal h := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
    exact (hIoc_all x (Set.Ioo_subset_Ioc_self hx)).symm
  have htend : Tendsto (evalTotal h) (nhdsWithin t₁ (Set.Ioi t₁)) (nhds (cf j₀ * t₁ + df j₀)) :=
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_rlim
  exact ⟨cf j₀, df j₀, hIoc_all, rightLim_eq_of_tendsto hne (hlt.trans_le ht₂) htend⟩

private lemma isBreakpointChain_append_of_link {L₁ L₂ : List (ℝ × ℝ)}
    (h₁ : IsBreakpointChain L₁) (h₂ : IsBreakpointChain L₂)
    (hlink : ∀ (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []),
      let p := L₁.getLast hne₁; let q := L₂.head hne₂; p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q) :
    IsBreakpointChain (L₁ ++ L₂) := by
  by_cases hne₁ : L₁ = []
  · subst hne₁; simpa using h₂
  · by_cases hne₂ : L₂ = []
    · subst hne₂; simpa using h₁
    · have h₁_eq : L₁ = L₁.dropLast ++ [L₁.getLast hne₁] := (List.dropLast_append_getLast hne₁).symm
      have h₂_eq : L₂ = L₂.head hne₂ :: L₂.tail := (List.cons_head_tail hne₂).symm
      rw [isBreakpointChain_iff] at h₁ h₂ ⊢
      rw [h₁_eq, h₂_eq, List.append_assoc, List.singleton_append, List.isChain_append_cons_cons]
      exact ⟨by simpa only [List.singleton_append] using h₁_eq ▸ h₁, hlink hne₁ hne₂,
        by simpa only using h₂_eq ▸ h₂⟩

private lemma head_flatMap_cons_canonicalBlock {h : ℝ →. ℝ} (t₂ : ℝ) (tail : List ℝ)
    (hne : ((t₂ :: tail).flatMap (canonicalBlock h)) ≠ []) :
    ((t₂ :: tail).flatMap (canonicalBlock h)).head hne = (t₂, evalTotal h t₂) := by
  classical
  have hcons : ((t₂ :: tail).flatMap (canonicalBlock h)) =
      (t₂, evalTotal h t₂) :: ((canonicalBlock h t₂).tail ++ tail.flatMap (canonicalBlock h)) := by
    rw [List.flatMap_cons]; dsimp only [canonicalBlock]; split_ifs <;> rfl
  rw [List.head_eq_getElem]; simp [hcons]

private lemma flatMap_canonicalBlock_isChain {h : ℝ →. ℝ} (hh : IsNDLCF h)
    (hne : h.Dom.Nonempty) :
    ∀ {ts : List ℝ}, ts.Pairwise (· < ·) →
      (∀ t ∈ ts, t ∈ Set.Icc (domLower h) (domUpper h)) →
      (∀ ts₁ t₁ t₂ ts₂, ts = ts₁ ++ t₁ :: t₂ :: ts₂ → rightLim h t₁ ≤ evalTotal h t₂) →
      IsBreakpointChain (ts.flatMap (canonicalBlock h)) := by
  intro ts hpw hbounds hstep
  induction ts with
  | nil => exact isBreakpointChain_nil
  | cons t rest ih =>
    rw [List.flatMap_cons]
    have ht_Icc := hbounds t List.mem_cons_self
    have hblock : IsBreakpointChain (canonicalBlock h t) := by
      classical
      dsimp only [canonicalBlock]
      split_ifs with hj
      · exact List.isChain_pair.2 ⟨le_rfl, hj.1.le, fun heq ↦ hj.1.ne (congrArg Prod.snd heq)⟩
      · exact isBreakpointChain_singleton _
    rcases rest with _ | ⟨t₂, tail⟩
    · simpa using hblock
    · rw [List.pairwise_cons] at hpw
      have ht_lt_t₂ : t < t₂ := hpw.1 t₂ List.mem_cons_self
      have ht_lt_up : t < domUpper h :=
        ht_lt_t₂.trans_le (hbounds t₂ (List.mem_cons_of_mem t List.mem_cons_self)).2
      have hrest_chain := ih hpw.2 (fun x hx ↦ hbounds x (List.mem_cons_of_mem t hx))
        (fun ts₁ x₁ x₂ ts₂ hts ↦ hstep (t :: ts₁) x₁ x₂ ts₂ (by simp [hts]))
      refine isBreakpointChain_append_of_link hblock hrest_chain fun hne₁ hne₂ ↦ ?_
      have hlast : (canonicalBlock h t).getLast hne₁ = (t, rightLim h t) := by
        classical
        dsimp only [canonicalBlock]
        split_ifs with hj
        · rfl
        · have hle := evalTotal_le_rightLim_of_isNDLCF hh hne ht_Icc
          have heq : evalTotal h t = rightLim h t :=
            le_antisymm hle (not_lt.1 fun hlt ↦ hj ⟨hlt, ht_lt_up⟩)
          simp [heq]
      rw [hlast, head_flatMap_cons_canonicalBlock t₂ tail hne₂]
      exact ⟨ht_lt_t₂.le, hstep [] t t₂ tail rfl, fun heq ↦ ht_lt_t₂.ne (congrArg Prod.fst heq)⟩

/-- Every `IsNDLCF` partial function `h` is represented by its `canonicalChain h`. -/
theorem representsChain_canonicalChain {h : ℝ →. ℝ} (hh : IsNDLCF h) :
    RepresentsChain (canonicalChain h) h := by
  classical
  by_cases hne : h.Dom.Nonempty
  · have hcond : IsNDLCF h ∧ h.Dom.Nonempty := ⟨hh, hne⟩
    have hcanon : canonicalChain h =
        (((hh.isLCPWL.finite_cutAbscissae hne).toFinset).sort (· ≤ ·)).flatMap
          (canonicalBlock h) := by
      rw [canonicalChain_def, dite_eq_left_of_eq_true (eq_true hcond)]
      congr 1; funext t; dsimp only [canonicalBlock]; congr
    rw [hcanon]
    obtain ⟨hdom, hau⟩ := hh.isLCPWL.dom_eq_Icc_of_nonempty hne
    let a := domLower h; let u := domUpper h
    let C := (hh.isLCPWL.finite_cutAbscissae hne).toFinset; let ts := C.sort (· ≤ ·)
    have hmem_C : ∀ x, x ∈ C ↔ x ∈ cutAbscissae h := fun x ↦ Set.Finite.mem_toFinset _
    have haC : a ∈ C := (hmem_C a).2 (Or.inl (Set.mem_insert a _))
    have huC : u ∈ C :=
      (hmem_C u).2 (Or.inl (Set.mem_insert_of_mem a (Set.mem_singleton u)))
    have hC_bounds : ∀ x ∈ C, x ∈ Set.Icc a u := by
      intro x hx; rcases (hmem_C x).1 hx with hpair | ⟨hIoo, _⟩
      · rcases hpair with rfl | rfl; exacts [⟨le_rfl, hau⟩, ⟨hau, le_rfl⟩]
      · exact Set.Ioo_subset_Icc_self hIoo
    have hts_mem : ∀ x, x ∈ ts ↔ x ∈ C := fun x ↦ Finset.mem_sort (· ≤ ·)
    have hts_pw : ts.Pairwise (· < ·) :=
      (C.pairwise_sort (· ≤ ·)).imp₂ (fun _ _ hle hne' ↦ lt_of_le_of_ne hle hne')
        (C.sort_nodup (· ≤ ·))
    have hts_ne : ts ≠ [] := fun hnil ↦ List.not_mem_nil (hnil ▸ (hts_mem a).2 haC)
    have hts_bounds : ∀ x ∈ ts, x ∈ Set.Icc a u := fun x hx ↦ hC_bounds x ((hts_mem x).1 hx)
    have hgap_aff : ∀ ts₁ t₁ t₂ ts₂, ts = ts₁ ++ t₁ :: t₂ :: ts₂ →
        ∃ c d : ℝ, (∀ x ∈ Set.Ioc t₁ t₂, evalTotal h x = c * x + d) ∧
          rightLim h t₁ = c * t₁ + d := by
      intro ts₁ t₁ t₂ ts₂ hsplit; have hpw_split := hsplit ▸ hts_pw
      rw [List.pairwise_append, List.pairwise_cons] at hpw_split
      have ht₁₂ : t₁ < t₂ := hpw_split.2.1.1 t₂ List.mem_cons_self
      have ht₁_b := hts_bounds t₁ (by simp [hsplit])
      have ht₂_b := hts_bounds t₂ (by simp [hsplit])
      refine affine_on_Ioc_of_forall_locallyAffine hh.isLCPWL hne ht₁_b.1 ht₁₂ ht₂_b.2 fun z hz ↦ ?_
      by_contra hnot
      have hz_ts := (hts_mem z).2 ((hmem_C z).2
        (Or.inr ⟨⟨ht₁_b.1.trans_lt hz.1, hz.2.trans_le ht₂_b.2⟩, hnot⟩))
      rw [hsplit, List.mem_append, List.mem_cons, List.mem_cons] at hz_ts
      rcases hz_ts with hz₁ | rfl | rfl | hz₂
      · exact (hpw_split.2.2 z hz₁ t₁ List.mem_cons_self).not_gt hz.1
      · exact hz.1.ne rfl
      · exact hz.2.ne rfl
      · have hpw₂ := hpw_split.2.1.2; rw [List.pairwise_cons] at hpw₂
        exact (hpw₂.1 z hz₂).not_gt hz.2
    have hstep : ∀ ts₁ t₁ t₂ ts₂, ts = ts₁ ++ t₁ :: t₂ :: ts₂ →
        rightLim h t₁ ≤ evalTotal h t₂ := by
      intro ts₁ t₁ t₂ ts₂ hsplit; obtain ⟨c, d, hIoc, hrlim⟩ := hgap_aff ts₁ t₁ t₂ ts₂ hsplit
      have hpw_split := hsplit ▸ hts_pw; rw [List.pairwise_append, List.pairwise_cons] at hpw_split
      have ht₁₂ : t₁ < t₂ := hpw_split.2.1.1 t₂ List.mem_cons_self
      have ht₁_b := hts_bounds t₁ (by simp [hsplit]); have ht₂_b := hts_bounds t₂ (by simp [hsplit])
      let mid := (t₁ + t₂) / 2
      have hmid_mem : mid ∈ Set.Ioc t₁ t₂ := by
        dsimp only [mid]; exact ⟨by linarith, by linarith⟩
      have hmid_le := hh.monotoneOn
        (hdom ▸ ⟨ht₁_b.1.trans hmid_mem.1.le, hmid_mem.2.trans ht₂_b.2⟩)
        (hdom ▸ ht₂_b) hmid_mem.2
      rw [hIoc mid hmid_mem, hIoc t₂ ⟨ht₁₂, le_rfl⟩] at hmid_le
      have hc_nonneg : 0 ≤ c := by
        have hmul : 0 ≤ c * (t₂ - mid) := by linarith
        have hpos : 0 < t₂ - mid := by dsimp only [mid]; linarith
        exact nonneg_of_mul_nonneg_left hmul hpos
      rw [hrlim, hIoc t₂ ⟨ht₁₂, le_rfl⟩]
      linarith [mul_nonneg hc_nonneg (sub_nonneg.2 ht₁₂.le)]
    have hchain := flatMap_canonicalBlock_isChain hh hne hts_pw hts_bounds hstep
    have hblock_ne : ∀ t, canonicalBlock h t ≠ [] := fun t ↦ by
      dsimp only [canonicalBlock]; split_ifs <;> simp
    have hblock_fst : ∀ t p, p ∈ canonicalBlock h t → p.1 = t := by
      intro t p hp; dsimp only [canonicalBlock] at hp; split_ifs at hp
      · rcases List.mem_cons.1 hp with rfl | hp'
        · rfl
        · rw [List.mem_singleton.1 hp']
      · rw [List.mem_singleton.1 hp]
    have hflat_ne : ts.flatMap (canonicalBlock h) ≠ [] := fun hnil ↦
      hblock_ne a ((List.flatMap_eq_nil_iff.1 hnil) a ((hts_mem a).2 haC))
    have hts_head : ts.head hts_ne = a := by
      have hmem_head := hts_bounds (ts.head hts_ne) (List.head_mem hts_ne)
      have hcons := (List.cons_head_tail hts_ne).symm ▸ hts_pw; rw [List.pairwise_cons] at hcons
      rcases List.mem_cons.1 ((List.cons_head_tail hts_ne).symm ▸ (hts_mem a).2 haC) with heq | htl
      · exact heq.symm
      · exact False.elim ((hcons.1 a htl).not_ge hmem_head.1)
    have hts_last : ts.getLast hts_ne = u := by
      have hmem_last := hts_bounds (ts.getLast hts_ne) (List.getLast_mem hts_ne)
      have hdrop := (List.dropLast_append_getLast hts_ne).symm ▸ hts_pw
      rw [List.pairwise_append] at hdrop
      rcases List.mem_append.1 ((List.dropLast_append_getLast hts_ne).symm ▸ (hts_mem u).2 huC)
        with hdl | hsg
      · exact False.elim
          ((hdrop.2.2 u hdl (ts.getLast hts_ne) (List.mem_singleton_self _)).not_ge hmem_last.2)
      · exact (List.mem_singleton.1 hsg).symm
    have hflat_head : ((ts.flatMap (canonicalBlock h)).head hflat_ne).1 = a := by
      have hcons : ts = ts.head hts_ne :: ts.tail := (List.cons_head_tail hts_ne).symm
      have hhead_mem : (ts.flatMap (canonicalBlock h)).head hflat_ne ∈
          canonicalBlock h (ts.head hts_ne) := by
        have hfn : ts.flatMap (canonicalBlock h) =
            canonicalBlock h (ts.head hts_ne) ++ ts.tail.flatMap (canonicalBlock h) := by
          conv_lhs => rw [hcons, List.flatMap_cons]
        have hhe : (canonicalBlock h (ts.head hts_ne) ++
            ts.tail.flatMap (canonicalBlock h)).head
              (List.append_ne_nil_of_left_ne_nil (hblock_ne (ts.head hts_ne)) _) =
            (canonicalBlock h (ts.head hts_ne)).head (hblock_ne (ts.head hts_ne)) :=
          List.head_append_of_ne_nil (hblock_ne (ts.head hts_ne))
        have hmem_l : (canonicalBlock h (ts.head hts_ne) ++
            ts.tail.flatMap (canonicalBlock h)).head
              (List.append_ne_nil_of_left_ne_nil (hblock_ne (ts.head hts_ne)) _) ∈
            canonicalBlock h (ts.head hts_ne) :=
          hhe ▸ List.head_mem (hblock_ne (ts.head hts_ne))
        simpa only [← hfn] using hmem_l
      exact (hblock_fst _ _ hhead_mem).trans hts_head
    have hflat_last : ((ts.flatMap (canonicalBlock h)).getLast hflat_ne).1 = u := by
      have hdrop : ts = ts.dropLast ++ [ts.getLast hts_ne] :=
        (List.dropLast_append_getLast hts_ne).symm
      have hfn : ts.flatMap (canonicalBlock h) =
          ts.dropLast.flatMap (canonicalBlock h) ++ canonicalBlock h (ts.getLast hts_ne) := by
        conv_lhs => rw [hdrop, List.flatMap_append, List.flatMap_singleton]
      have hlast_mem : (ts.flatMap (canonicalBlock h)).getLast hflat_ne ∈
          canonicalBlock h (ts.getLast hts_ne) := by
        have hle : (ts.dropLast.flatMap (canonicalBlock h) ++
            canonicalBlock h (ts.getLast hts_ne)).getLast
              (List.append_ne_nil_of_right_ne_nil _ (hblock_ne (ts.getLast hts_ne))) =
            (canonicalBlock h (ts.getLast hts_ne)).getLast (hblock_ne (ts.getLast hts_ne)) :=
          List.getLast_append_of_right_ne_nil _ _ (hblock_ne (ts.getLast hts_ne))
        have hmem_r : (ts.dropLast.flatMap (canonicalBlock h) ++
            canonicalBlock h (ts.getLast hts_ne)).getLast
              (List.append_ne_nil_of_right_ne_nil _ (hblock_ne (ts.getLast hts_ne))) ∈
            canonicalBlock h (ts.getLast hts_ne) :=
          hle ▸ List.getLast_mem (hblock_ne (ts.getLast hts_ne))
        simpa only [← hfn] using hmem_r
      exact (hblock_fst _ _ hlast_mem).trans hts_last
    have hdom_sel : (selectedFun (ts.flatMap (canonicalBlock h))).Dom = h.Dom := by
      rw [dom_selectedFun_of_ne_nil hflat_ne, hflat_head, hflat_last, hdom]
    refine ⟨hchain, ext_dom_evalTotal.2 ⟨hdom_sel, fun x hx ↦ ?_⟩⟩
    have hx_Icc : x ∈ Set.Icc a u := hdom ▸ hdom_sel ▸ hx
    by_cases hx_ts : x ∈ ts
    · obtain ⟨ts₁, ts₂, hts_eq⟩ := List.append_of_mem hx_ts
      have hpw_sp := hts_eq ▸ hts_pw; rw [List.pairwise_append, List.pairwise_cons] at hpw_sp
      have hfn : ts.flatMap (canonicalBlock h) =
          ts₁.flatMap (canonicalBlock h) ++
            ((x, evalTotal h x) :: ((canonicalBlock h x).tail ++
              ts₂.flatMap (canonicalBlock h))) := by
        conv_lhs => rw [hts_eq, List.flatMap_append, List.flatMap_cons]
        have hb_cons : canonicalBlock h x = (x, evalTotal h x) :: (canonicalBlock h x).tail := by
          dsimp only [canonicalBlock]; split_ifs <;> rfl
        conv_lhs => rw [hb_cons]; simp [List.cons_append]
      refine evalTotal_selectedFun_at_first hchain hfn fun r hr ↦ ?_
      obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.1 hr
      rw [hblock_fst t r hrt]; exact hpw_sp.2.2 t ht x List.mem_cons_self
    · let P : ℝ → Bool := fun t ↦ decide (t < x)
      let ts₁ := ts.takeWhile P; let ts₂ := ts.dropWhile P
      have hts_sp : ts = ts₁ ++ ts₂ := (List.takeWhile_append_dropWhile).symm
      have hax : a < x := lt_of_le_of_ne hx_Icc.1 fun heq ↦ hx_ts (heq ▸ (hts_mem a).2 haC)
      have hxu : x < u := lt_of_le_of_ne hx_Icc.2 fun heq ↦ hx_ts (heq.symm ▸ (hts_mem u).2 huC)
      have hts₁_ne : ts₁ ≠ [] := by
        intro hnil; have hcons := (List.cons_head_tail hts_ne).symm
        have hPhead : P (ts.head hts_ne) = true := decide_eq_true (hts_head ▸ hax)
        have hts₁_c : ts₁ = ts.head hts_ne :: ts.tail.takeWhile P := by
          dsimp only [ts₁]; conv_lhs => rw [hcons]
          rw [List.takeWhile_cons, ite_eq_left_iff.2 fun h ↦ absurd hPhead h]
        exact List.cons_ne_nil _ _ (hts₁_c.symm.trans hnil)
      have hts₂_ne : ts₂ ≠ [] := by
        intro hnil
        have hts_eq_1 : ts = ts.takeWhile P := by simpa [ts₁, ts₂, hnil] using hts_sp
        have hu_mem : u ∈ ts.takeWhile P := hts_eq_1 ▸ (hts_mem u).2 huC
        have hPu : P u = true := mem_takeWhile_true hu_mem
        exact hxu.not_gt (by simpa [P] using hPu)
      let t₁ := ts₁.getLast hts₁_ne; let t₂ := ts₂.head hts₂_ne
      have hts₁_eq : ts₁ = ts₁.dropLast ++ [t₁] := (List.dropLast_append_getLast hts₁_ne).symm
      have hts₂_eq : ts₂ = t₂ :: ts₂.tail := (List.cons_head_tail hts₂_ne).symm
      have hts_full : ts = ts₁.dropLast ++ t₁ :: t₂ :: ts₂.tail := by
        conv_lhs => rw [hts_sp, hts₁_eq, hts₂_eq]
        rw [List.append_assoc, List.singleton_append]
      have ht₁_lt_x : t₁ < x := by
        have hP : P t₁ = true := mem_takeWhile_true (List.getLast_mem hts₁_ne)
        simpa [P] using hP
      have hx_lt_t₂ : x < t₂ :=
        lt_of_le_of_ne (not_lt.1 (decide_eq_false_iff_not.1 (List.head_dropWhile_not P hts₂_ne)))
          fun heq ↦ hx_ts (heq ▸ (hts_sp ▸ List.mem_append_right _ (List.head_mem hts₂_ne)))
      have hb₁_last : canonicalBlock h t₁ =
          (canonicalBlock h t₁).dropLast ++ [(t₁, rightLim h t₁)] := by
        have hb₁_eq : (canonicalBlock h t₁).getLast (hblock_ne t₁) = (t₁, rightLim h t₁) := by
          dsimp only [canonicalBlock]; split_ifs with hj
          · rfl
          · have hle := evalTotal_le_rightLim_of_isNDLCF hh hne
              (hts_bounds t₁ (by simp [hts_full]))
            simp [le_antisymm hle (not_lt.1 fun hlt ↦ hj ⟨hlt, ht₁_lt_x.trans hxu⟩)]
        exact hb₁_eq ▸ (List.dropLast_append_getLast (hblock_ne t₁)).symm
      have hb₂_head : canonicalBlock h t₂ = (t₂, evalTotal h t₂) :: (canonicalBlock h t₂).tail := by
        dsimp only [canonicalBlock]; split_ifs <;> rfl
      have hfn_between : ts.flatMap (canonicalBlock h) =
          (ts₁.dropLast.flatMap (canonicalBlock h) ++ (canonicalBlock h t₁).dropLast) ++
            (t₁, rightLim h t₁) :: (t₂, evalTotal h t₂) ::
              ((canonicalBlock h t₂).tail ++ ts₂.tail.flatMap (canonicalBlock h)) := by
        conv_lhs => rw [hts_full, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
          hb₁_last, hb₂_head]
        simp [List.append_assoc]
      obtain ⟨c, d, hIoc, hrlim⟩ := hgap_aff ts₁.dropLast t₁ t₂ ts₂.tail hts_full
      rw [evalTotal_selectedFun_between hchain hfn_between ⟨ht₁_lt_x, hx_lt_t₂⟩,
        hIoc x ⟨ht₁_lt_x, hx_lt_t₂.le⟩]
      exact linearInterp_eq_of_affine (ht₁_lt_x.trans hx_lt_t₂).ne hrlim
        (hIoc t₂ ⟨ht₁_lt_x.trans hx_lt_t₂, le_rfl⟩) x
  · have h_eq : h = emptyPFun :=
      eq_emptyPFun_iff_dom_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne)
    subst h_eq; simp

/-- For `h` in `IsNDLCF`, `canonicalChain h = []` if and only if `h = emptyPFun`. -/
theorem canonicalChain_eq_nil_iff {h : ℝ →. ℝ} (hh : IsNDLCF h) :
    canonicalChain h = [] ↔ h = emptyPFun := by
  refine ⟨fun hnil ↦ ?_, by rintro rfl; exact canonicalChain_emptyPFun⟩
  have hrep := representsChain_canonicalChain hh; rwa [hnil, representsChain_nil_iff] at hrep

/-- Every continuous NDCPWLF has a canonical chain with strictly increasing abscissae
(`HasNoVerticalRun`). -/
theorem hasNoVerticalRun_canonicalChain_of_isNDCPWLF {h : ℝ →. ℝ} (hh : IsNDCPWLF h) :
    HasNoVerticalRun (canonicalChain h) := by
  classical
  by_cases hne : h.Dom.Nonempty
  · have hcond : IsNDLCF h ∧ h.Dom.Nonempty := ⟨hh.isNDLCF, hne⟩
    obtain ⟨hdom, hau⟩ := hh.isNDLCF.isLCPWL.dom_eq_Icc_of_nonempty hne
    let C := (hh.isNDLCF.isLCPWL.finite_cutAbscissae hne).toFinset; let ts := C.sort (· ≤ ·)
    have hno_jump : ∀ t ∈ ts, ¬ (evalTotal h t < rightLim h t ∧ t < domUpper h) := by
      intro t ht ⟨hlt_lim, hlt_up⟩
      have ht_Icc : t ∈ Set.Icc (domLower h) (domUpper h) := by
        rcases (Set.Finite.mem_toFinset _).1 ((Finset.mem_sort (· ≤ ·)).1 ht) with hpair | ⟨hIoo, _⟩
        · rcases hpair with rfl | rfl; exacts [⟨le_rfl, hau⟩, False.elim (hlt_up.ne rfl)]
        · exact Set.Ioo_subset_Icc_self hIoo
      have hdom_mem : h.Dom ∈ nhdsWithin t (Set.Ioi t) := by
        filter_upwards [Ioo_mem_nhdsGT hlt_up] with x hx
        exact hdom ▸ ⟨ht_Icc.1.trans hx.1.le, hx.2.le⟩
      have htend : Tendsto (evalTotal h) (nhdsWithin t (Set.Ioi t)) (nhds (evalTotal h t)) :=
        (hh.continuousOn t (hdom ▸ ht_Icc)).tendsto.mono_left (nhdsWithin_le_iff.2 hdom_mem)
      rw [rightLim_eq_of_tendsto hne hlt_up htend] at hlt_lim; exact lt_irrefl _ hlt_lim
    have hcanon : canonicalChain h = ts.map fun t ↦ (t, evalTotal h t) := by
      rw [canonicalChain_def, dite_eq_left_of_eq_true (eq_true hcond)]
      have hsub : ∀ t ∈ C.sort (· ≤ ·), canonicalBlock h t = [(t, evalTotal h t)] := by
        intro t ht; dsimp only [canonicalBlock]
        exact ite_eq_right_iff.2 fun hbad ↦ False.elim (hno_jump t ht hbad)
      have hflat : (C.sort (· ≤ ·)).flatMap (canonicalBlock h) =
          (C.sort (· ≤ ·)).map fun t ↦ (t, evalTotal h t) := by
        rw [List.flatMap_congr hsub]; generalize C.sort (· ≤ ·) = l
        induction l with | nil => rfl | cons t rest ih =>
          rw [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
      refine Eq.trans ?_ hflat; congr 1; funext t; dsimp only [canonicalBlock]; congr
    rw [hcanon, hasNoVerticalRun_iff, List.pairwise_map]
    exact (C.pairwise_sort (· ≤ ·)).imp₂ (fun _ _ hle hne' ↦ lt_of_le_of_ne hle hne')
      (C.sort_nodup (· ≤ ·))
  · rw [canonicalChain_def, dite_eq_right_of_eq_false (eq_false fun hc ↦ hne hc.2)]
    exact hasNoVerticalRun_nil


end Papers.arxiv_2609_29597
