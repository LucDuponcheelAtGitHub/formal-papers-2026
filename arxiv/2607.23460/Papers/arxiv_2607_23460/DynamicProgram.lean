module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuwei Xie, "A Linear-Time Residue Bound for
   a One-Dimensional (L,V,W) Block-Cover Problem, and a Sharp Heavy-Base Threshold for its
   Exactness", arXiv:2607.23460, https://arxiv.org/abs/2607.23460. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23460.LowerBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Branch-Cut Dynamic Program and Exchange Reductions (Lemmas 3–5)

This module formalizes Section 5.1 and Lemma 5 of `arXiv:2607.23460`: the horizontal-to-vertical
exchange (Lemma 3), vertical period reduction (Lemma 4), exactness of the branch-cut column
dynamic program, and the `B₁` horizontal-exchange reserve (Lemma 5).

## Main definitions

* `Papers.arxiv_2607_23460.BlockCover.horizExchange`: horizontal-to-vertical exchange (Lemma 3).
* `Papers.arxiv_2607_23460.dpShift`, `Papers.arxiv_2607_23460.dpAux`,
  `Papers.arxiv_2607_23460.dpCost`: exact branch-cut column dynamic program of Section 5.1.

## Main results

* `Papers.arxiv_2607_23460.BlockCover.horizExchange_wCost`,
  `Papers.arxiv_2607_23460.exists_reduced_blockCover`: Lemma 3 (`lem:exchange`).
* `Papers.arxiv_2607_23460.colCost_attained_lt_wPeriod`,
  `Papers.arxiv_2607_23460.colCost_eq_iInf_lt_wPeriod`,
  `Papers.arxiv_2607_23460.exists_reduced_blockCover_wCount`,
  `Papers.arxiv_2607_23460.lemma4_vertical_bound_counterexample`: Lemma 4 (`lem:vred`) and
  counterexample to the literal vertical-count bound printed in Eq. (4) / Lemma 4.
* `Papers.arxiv_2607_23460.dpCost_eq_optCost`: exactness of the branch-cut DP (Section 5.1).
* `Papers.arxiv_2607_23460.horizCover_prev_le_B1`,
  `Papers.arxiv_2607_23460.horizCover_le_of_modEq`,
  `Papers.arxiv_2607_23460.lemma_B1_guard`: Lemma 5 (`lem:B1`).
-/

public section

namespace Papers.arxiv_2607_23460

/-! ### Lemma 3 (`lem:exchange`, horizontal-to-vertical exchange modulo `V`) -/

/-- **Lemma 3 (`lem:exchange`)**: replacing `V` horizontal starts at column `c₀` (with
`V ≤ cov.t c₀` and `c₀ + L ≤ n`) by one vertical block on each of `c₀, ..., c₀ + L - 1`
produces another feasible block cover with the same `W`-blocks and `t c₀` decreased by `V`. -/
def BlockCover.horizExchange {L V W n : ℕ} {a : Fin n → ℕ} (cov : BlockCover L V W a)
    (c₀ : Fin n) (ht : V ≤ cov.t c₀) (hc₀ : c₀.1 + L ≤ n) : BlockCover L V W a where
  t := fun j ↦ if j = c₀ then cov.t j - V else cov.t j
  s := fun j ↦ if c₀.1 ≤ j.1 ∧ j.1 < c₀.1 + L then cov.s j + 1 else cov.s j
  f := cov.f
  t_support := fun j hj ↦ by
    have hne : j ≠ c₀ := by
      intro h
      subst h
      omega
    simp only [hne, ↓reduceIte]
    exact cov.t_support j hj
  cover := fun c ↦ by
    have hcov := cov.cover c
    set S := Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L)
    by_cases hmem : c₀.1 ≤ c.1 ∧ c.1 < c₀.1 + L
    · have hc₀S : c₀ ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc₀, hmem.1, hmem.2⟩
      have hH : horizCover L (fun j ↦ if j = c₀ then cov.t j - V else cov.t j) c + V =
          horizCover L cov.t c := by
        rw [horizCover_eq_sum, horizCover_eq_sum]
        rw [← Finset.add_sum_erase _ _ hc₀S, ← Finset.add_sum_erase _ cov.t hc₀S]
        have herase :
            ∑ j ∈ S.erase c₀, (if j = c₀ then cov.t j - V else cov.t j) =
              ∑ j ∈ S.erase c₀, cov.t j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ c₀ := Finset.ne_of_mem_erase hj
          simp only [hne, ↓reduceIte]
        simp only [↓reduceIte, herase]
        omega
      simp only [hmem, and_self, ↓reduceIte]
      have hmul : V * (cov.s c + 1) = V * cov.s c + V := by ring
      omega
    · have hc₀S : c₀ ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        exact hmem ⟨h.2.1, h.2.2⟩
      have hH : horizCover L (fun j ↦ if j = c₀ then cov.t j - V else cov.t j) c =
          horizCover L cov.t c := by
        rw [horizCover_eq_sum, horizCover_eq_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ c₀ := fun h ↦ hc₀S (h ▸ hj)
        simp only [hne, ↓reduceIte]
      simp only [hmem, ↓reduceIte, hH]
      exact hcov

/-- Lemma 3 preserves the total `W`-block cost. -/
theorem BlockCover.horizExchange_wCost {L V W n : ℕ} {a : Fin n → ℕ}
    (cov : BlockCover L V W a) (c₀ : Fin n) (ht : V ≤ cov.t c₀) (hc₀ : c₀.1 + L ≤ n) :
    (cov.horizExchange c₀ ht hc₀).wCost = cov.wCost := by
  rw [BlockCover.wCost_eq_sum, BlockCover.wCost_eq_sum]
  rfl

/-- Lemma 3 decreases `t c₀` by `V`. -/
theorem BlockCover.horizExchange_t_self {L V W n : ℕ} {a : Fin n → ℕ}
    (cov : BlockCover L V W a) (c₀ : Fin n) (ht : V ≤ cov.t c₀) (hc₀ : c₀.1 + L ≤ n) :
    (cov.horizExchange c₀ ht hc₀).t c₀ = cov.t c₀ - V := by
  simp [BlockCover.horizExchange]

/-- Lemma 3 decreases the total horizontal count by `V`. -/
theorem BlockCover.horizExchange_totalHoriz {L V W n : ℕ} {a : Fin n → ℕ}
    (cov : BlockCover L V W a) (c₀ : Fin n) (ht : V ≤ cov.t c₀) (hc₀ : c₀.1 + L ≤ n) :
    (cov.horizExchange c₀ ht hc₀).totalHoriz + V = cov.totalHoriz := by
  rw [BlockCover.totalHoriz_eq_sum, BlockCover.totalHoriz_eq_sum]
  unfold BlockCover.horizExchange
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
    ← Finset.add_sum_erase _ cov.t (Finset.mem_univ c₀)]
  have herase :
      ∑ j ∈ Finset.univ.erase c₀, (if j = c₀ then cov.t j - V else cov.t j) =
        ∑ j ∈ Finset.univ.erase c₀, cov.t j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
  simp only [↓reduceIte, herase]
  omega

/-- Iterating Lemma 3 drives every horizontal count `t_c` into `{0, ..., V - 1}` while
preserving the total `W`-block count `wCost`. -/
theorem exists_reduced_blockCover {L V W n : ℕ} (hV : 1 ≤ V) {a : Fin n → ℕ}
    (cov : BlockCover L V W a) :
    ∃ cov' : BlockCover L V W a, (∀ c : Fin n, cov'.t c < V) ∧ cov'.wCost = cov.wCost := by
  suffices h : ∀ m : ℕ, ∀ cov : BlockCover L V W a, cov.totalHoriz ≤ m →
      ∃ cov' : BlockCover L V W a, (∀ c : Fin n, cov'.t c < V) ∧ cov'.wCost = cov.wCost by
    exact h cov.totalHoriz cov le_rfl
  intro m
  induction m with
  | zero =>
    intro cov hm
    refine ⟨cov, fun c ↦ ?_, rfl⟩
    have hc : cov.t c ≤ cov.totalHoriz := by
      rw [BlockCover.totalHoriz_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    omega
  | succ m ih =>
    intro cov hm
    by_cases hall : ∀ c : Fin n, cov.t c < V
    · exact ⟨cov, hall, rfl⟩
    · push Not at hall
      rcases hall with ⟨c₀, hc₀⟩
      have hsupp : c₀.1 + L ≤ n := by
        by_contra hgt
        have hzero : cov.t c₀ = 0 := cov.t_support c₀ (by omega)
        omega
      let cov₁ := cov.horizExchange c₀ hc₀ hsupp
      have htot : cov₁.totalHoriz ≤ m := by
        have hdec := cov.horizExchange_totalHoriz c₀ hc₀ hsupp
        dsimp only [cov₁]
        omega
      obtain ⟨cov', hlt, hw⟩ := ih cov₁ htot
      exact ⟨cov', hlt, hw.trans (cov.horizExchange_wCost c₀ hc₀ hsupp)⟩

/-! ### Lemma 4 (`lem:vred`, vertical reduction modulo `lcm(V, W) / W`) -/

/-- **Lemma 4 (`lem:vred`)**: if a residual `R` is feasible (`colCost V W R ≠ ⊤`), its minimum
`W`-block cost is attained by some `f ∈ {0, ..., lcm(V, W) / W - 1}`. -/
theorem colCost_attained_lt_wPeriod {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) {R : ℤ}
    (h : colCost V W R ≠ ⊤) :
    ∃ s f : ℕ, f < wPeriod V W ∧ R = (V : ℤ) * s + (W : ℤ) * f ∧
      (f : ENat) = colCost V W R := by
  obtain ⟨s, f, hEq, hcost⟩ := exists_eq_of_colCost_ne_top h
  refine ⟨s, f, ?_, hEq, hcost⟩
  by_contra hge
  push Not at hge
  set p := wPeriod V W
  set q := Nat.lcm V W / V
  have hp1 : 1 ≤ p := wPeriod_pos hV hW
  have hmul : V * q = W * p := by
    calc V * q = Nat.lcm V W := Nat.mul_div_cancel' (Nat.dvd_lcm_left V W)
      _ = W * p := (mul_wPeriod_eq_lcm V W).symm
  have hEq' : R = (V : ℤ) * ((s + q : ℕ) : ℤ) + (W : ℤ) * ((f - p : ℕ) : ℤ) := by
    have hmulZ : (V : ℤ) * (q : ℤ) = (W : ℤ) * (p : ℤ) := by exact_mod_cast hmul
    rw [Nat.cast_add, Nat.cast_sub hge]
    linarith
  have hle : colCost V W R ≤ ((f - p : ℕ) : ENat) := colCost_le_of_eq hEq'
  rw [← hcost] at hle
  have hfle : f ≤ f - p := Nat.cast_le.1 hle
  omega

/-- Combining Lemmas 3 and 4: every feasible block cover can be reduced to one with
`t_c < V` and `f_c < lcm(V, W) / W` at every column without increasing the total `W`-block cost. -/
theorem exists_reduced_blockCover_wCount {L V W n : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W)
    {a : Fin n → ℕ} (cov : BlockCover L V W a) :
    ∃ cov' : BlockCover L V W a,
      (∀ c : Fin n, cov'.t c < V) ∧
      (∀ c : Fin n, cov'.f c < wPeriod V W) ∧
      cov'.wCost ≤ cov.wCost := by
  obtain ⟨cov₁, ht₁, hw₁⟩ := exists_reduced_blockCover hV cov
  have hfeas : ∀ c : Fin n, colCost V W ((a c : ℤ) - (horizCover L cov₁.t c : ℤ)) ≠ ⊤ := by
    intro c hc
    have hle : colCost V W ((a c : ℤ) - (horizCover L cov₁.t c : ℤ)) ≤ (cov₁.f c : ENat) := by
      refine colCost_le_of_eq (s := cov₁.s c) ?_
      have h := cov₁.cover c
      zify at h
      linarith
    rw [hc] at hle
    exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
  choose s' f' hf'lt hEq' hcost' using fun c ↦ colCost_attained_lt_wPeriod hV hW (hfeas c)
  let cov₂ : BlockCover L V W a :=
    { t := cov₁.t
      s := s'
      f := f'
      t_support := cov₁.t_support
      cover := fun c ↦ by
        have h := hEq' c
        zify
        linarith }
  refine ⟨cov₂, ht₁, hf'lt, ?_⟩
  rw [← hw₁, BlockCover.wCost_eq_sum, BlockCover.wCost_eq_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hle : (f' c : ENat) ≤ (cov₁.f c : ENat) := by
    rw [hcost' c]
    refine colCost_le_of_eq (s := cov₁.s c) ?_
    have h := cov₁.cover c
    zify at h
    linarith
  exact Nat.cast_le.1 hle

/-- Equivalent finite-branch characterization of `colCost` over `f ∈ {0, ..., lcm(V, W) / W - 1}`,
making the `V * lcm(V, W) / W` branches per column of Eq. (4) explicit (Lemma 4, `lem:vred`). -/
theorem colCost_eq_iInf_lt_wPeriod {V W : ℕ} (hV : 1 ≤ V) (hW : 1 ≤ W) (R : ℤ) :
    colCost V W R =
      ⨅ (f : Fin (wPeriod V W)) (_ : ∃ s : ℕ, R = (V : ℤ) * s + (W : ℤ) * f.1),
        (f.1 : ENat) := by
  apply le_antisymm
  · refine le_iInf fun f ↦ le_iInf fun h ↦ ?_
    exact colCost_le_of_eq h.choose_spec
  · by_cases htop : colCost V W R = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨s, f, hflt, hEq, hcost⟩ := colCost_attained_lt_wPeriod hV hW htop
      rw [← hcost]
      exact iInf₂_le (⟨f, hflt⟩ : Fin (wPeriod V W)) ⟨s, hEq⟩

/-- Counterexample to the literal vertical-count bound `s < lcm(V, W) / W` printed in Eq. (4)
and the second clause of Lemma 4 (`lem:vred`, `main.tex:299, 322–323`): for `(L, V, W) = (3, 6, 4)`
(`wPeriod 6 4 = 3`), (1) at `R = 18`, `colCost 6 4 18 = 0` is attained only with
`wPeriod 6 4 ≤ s`; (2) at `R = 30`, no pair `(s, f)` with `s < wPeriod 6 4` and `f < wPeriod 6 4`
covers `30`; and (3) on the heavy-base profile `a = (30, 30, 30)` (`optCost = 0`), every optimal
reduced block cover (`cov.t c < 6`, `cov.wCost = 0`) satisfies `wPeriod 6 4 ≤ cov.s 0`. -/
theorem lemma4_vertical_bound_counterexample :
    colCost 6 4 18 = 0 ∧
    (∀ s f : ℕ, (18 : ℤ) = 6 * s + 4 * f → (f : ENat) = colCost 6 4 18 →
      wPeriod 6 4 ≤ s) ∧
    (∀ s f : ℕ, s < wPeriod 6 4 → f < wPeriod 6 4 → (30 : ℤ) ≠ 6 * s + 4 * f) ∧
    optCost 3 6 4 (fun _ : Fin 3 ↦ 30) = 0 ∧
    (∀ cov : BlockCover 3 6 4 (fun _ : Fin 3 ↦ 30),
      (∀ c : Fin 3, cov.t c < 6) → cov.wCost = 0 → wPeriod 6 4 ≤ cov.s 0) := by
  have hw : wPeriod 6 4 = 3 := by
    rw [wPeriod_eq_lcm_div]
    decide
  have h18 : colCost 6 4 18 = 0 := colCost_364_mod0 (by omega) (by decide)
  refine ⟨h18, ?_, ?_, ?_, ?_⟩
  · intro s f hEq hcost
    rw [h18] at hcost
    have hf0 : f = 0 := Nat.cast_inj.1 hcost
    subst hf0
    rw [hw]
    omega
  · intro s f hs hf
    rw [hw] at hs hf
    omega
  · apply le_antisymm _ bot_le
    let cov : BlockCover 3 6 4 (fun _ : Fin 3 ↦ 30) :=
      { t := fun _ ↦ 0
        s := fun _ ↦ 5
        f := fun _ ↦ 0
        t_support := fun _ _ ↦ rfl
        cover := fun c ↦ by
          rw [horizCover_eq_sum]
          simp }
    have hcost : cov.wCost = 0 := by
      rw [BlockCover.wCost_eq_sum]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    exact (optCost_le_wCost cov).trans (by rw [hcost]; rfl)
  · intro cov ht hw0
    have hf0 : cov.f 0 = 0 := Nat.eq_zero_of_le_zero <|
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin 3))).trans_eq
        (by rw [← BlockCover.wCost_eq_sum, hw0])
    have hcov0 := cov.cover 0
    have hT0 : horizCover 3 cov.t 0 ≤ coverCount 3 3 0 * (6 - 1) :=
      horizCover_le_coverCount_mul ht 0
    have hc0 : coverCount 3 3 0 ≤ 0 + 1 := coverCount_le_succ 3 3 0
    have hTle : horizCover 3 cov.t 0 ≤ 5 := by
      calc horizCover 3 cov.t 0 ≤ coverCount 3 3 0 * 5 := hT0
        _ ≤ 1 * 5 := Nat.mul_le_mul_right 5 (by omega)
        _ = 5 := by ring
    rw [hf0] at hcov0
    rw [hw]
    omega

/-! ### Exact Branch-Cut Column Dynamic Program (Section 5.1, Eq. (4)) -/

/-- Transition of the DP state `q = (t_{c-1}, ..., t_{c-L+1})` upon choosing `tc` at column `c`. -/
def dpShift {L : ℕ} (tc : ℕ) (q : Fin (L - 1) → ℕ) : Fin (L - 1) → ℕ :=
  fun j ↦ if h : j.1 = 0 then tc else q ⟨j.1 - 1, by omega⟩

/-- Exact branch-cut dynamic program (Section 5.1, Eq. (4)) over the last `rem` columns,
choosing `tc ∈ {0, ..., V - 1}` at each column and paying `colCost V W R_c`. -/
noncomputable def dpAux (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) :
    (rem : ℕ) → (Fin (L - 1) → ℕ) → ENat
  | 0, _ => 0
  | rem + 1, q =>
    if hc : n - (rem + 1) < n then
      let c : Fin n := ⟨n - (rem + 1), hc⟩
      let prevSum : ℕ := ∑ j : Fin (L - 1), q j
      ⨅ (tc : Fin V) (_ : n < c.1 + L → tc.1 = 0),
        colCost V W ((a c : ℤ) - ((prevSum + tc.1 : ℕ) : ℤ)) +
          dpAux L V W a rem (dpShift tc.1 q)
    else 0

/-- Optimal value computed by the exact branch-cut dynamic program of Section 5.1. -/
noncomputable def dpCost (L V W : ℕ) {n : ℕ} (a : Fin n → ℕ) : ENat :=
  dpAux L V W a n (fun _ ↦ 0)

attribute [nolint defsWithUnderscore] BlockCover.horizExchange dpShift dpAux dpCost

private def dpStateOf {L n : ℕ} (t : Fin n → ℕ) (c : ℕ) : Fin (L - 1) → ℕ :=
  fun j ↦ if h : j.1 + 1 ≤ c ∧ c - (j.1 + 1) < n then t ⟨c - (j.1 + 1), h.2⟩ else 0

private theorem dpStateOf_zero {L n : ℕ} (t : Fin n → ℕ) :
    dpStateOf (L := L) t 0 = fun _ ↦ 0 := by
  funext j
  simp [dpStateOf]

private theorem dpShift_dpStateOf {L n : ℕ} (t : Fin n → ℕ) {c : ℕ} (hc : c < n) :
    dpShift (t ⟨c, hc⟩) (dpStateOf (L := L) t c) = dpStateOf (L := L) t (c + 1) := by
  funext j
  unfold dpShift dpStateOf
  by_cases hj : j.1 = 0
  · simp only [hj, ↓reduceDIte]
    have h1 : 0 + 1 ≤ c + 1 ∧ c + 1 - (0 + 1) < n := ⟨by omega, by omega⟩
    simp only [h1, and_self, ↓reduceDIte]
    congr 1
  · simp only [hj, ↓reduceDIte]
    have hiff : (j.1 - 1 + 1 ≤ c ∧ c - (j.1 - 1 + 1) < n) ↔
        (j.1 + 1 ≤ c + 1 ∧ c + 1 - (j.1 + 1) < n) := by omega
    by_cases hcond : j.1 - 1 + 1 ≤ c ∧ c - (j.1 - 1 + 1) < n
    · have hcond2 := hiff.mp hcond
      simp only [hcond, hcond2, and_self, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
    · have hcond2 : ¬ (j.1 + 1 ≤ c + 1 ∧ c + 1 - (j.1 + 1) < n) := fun h ↦ hcond (hiff.mpr h)
      simp only [hcond, hcond2, ↓reduceDIte]

private theorem dpStateOf_sum_add {L n : ℕ} (hL : 2 ≤ L) {t : Fin n → ℕ}
    (ht : ∀ c : Fin n, n < c.1 + L → t c = 0) (c : Fin n) :
    (∑ j : Fin (L - 1), dpStateOf (L := L) t c.1 j) + t c = horizCover L t c := by
  classical
  set Sprev := Finset.univ.filter (fun k : Fin n ↦ k.1 < c.1 ∧ c.1 < k.1 + L)
  have hprev : ∑ j : Fin (L - 1), dpStateOf (L := L) t c.1 j = ∑ k ∈ Sprev, t k := by
    have h1 : ∑ j : Fin (L - 1), dpStateOf (L := L) t c.1 j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (L - 1) ↦ j.1 + 1 ≤ c.1),
          t ⟨c.1 - (j.1 + 1), by omega⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold dpStateOf
      by_cases h : j.1 + 1 ≤ c.1
      · have hlt : c.1 - (j.1 + 1) < n := by omega
        simp only [h, hlt, and_self, ↓reduceDIte, ↓reduceIte]
      · simp only [h, false_and, ↓reduceDIte, ↓reduceIte]
    rw [h1]
    refine Finset.sum_nbij (fun j ↦ (⟨c.1 - (j.1 + 1), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sprev] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hval : c.1 - (j₁.1 + 1) = c.1 - (j₂.1 + 1) := congrArg Fin.val heq
      ext
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Sprev] at hk
      refine ⟨⟨c.1 - k.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext
        dsimp only
        omega
    · intro j _
      rfl
  rw [hprev, horizCover_eq_sum]
  have hsplit :
      (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ c.1 ∧ c.1 < k.1 + L)) = insert c Sprev := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Sprev]
    constructor
    · rintro ⟨hkc, hck⟩
      rcases eq_or_lt_of_le hkc with heq | hlt
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr ⟨hlt, hck⟩
    · rintro (rfl | ⟨hlt, hck⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨le_of_lt hlt, hck⟩
  have hcnot : c ∉ Sprev := by
    simp [Sprev]
  have hfilt_eq :
      ∑ k ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 ≤ c.1 ∧ c.1 < j.1 + L), t k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ c.1 ∧ c.1 < k.1 + L), t k := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k.1 ≤ c.1 ∧ c.1 < k.1 + L
    · by_cases h2 : k.1 + L ≤ n
      · simp only [h1, h2, and_self, ↓reduceIte]
      · have htk : t k = 0 := ht k (by omega)
        simp only [h1, h2, false_and, ↓reduceIte, htk, and_self]
    · simp only [h1, and_false, ↓reduceIte]
  rw [hfilt_eq, hsplit, Finset.sum_insert hcnot, add_comm]

private theorem dpAux_le_blockCover {L V W n : ℕ} (hL : 2 ≤ L) {a : Fin n → ℕ}
    (cov : BlockCover L V W a) (htlt : ∀ c : Fin n, cov.t c < V) :
    ∀ rem : ℕ, rem ≤ n →
      dpAux L V W a rem (dpStateOf (L := L) cov.t (n - rem)) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - rem ≤ i.1), (cov.f i : ENat) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp [dpAux]
  | succ rem ih =>
    intro hrem
    have hc : n - (rem + 1) < n := by omega
    let c : Fin n := ⟨n - (rem + 1), hc⟩
    rw [dpAux, dite_eq_left hc]
    let tc : Fin V := ⟨cov.t c, htlt c⟩
    have htc_supp : n < c.1 + L → tc.1 = 0 := fun h ↦ cov.t_support c h
    refine le_trans (iInf₂_le tc htc_supp) ?_
    have hsum_cov : (∑ j : Fin (L - 1), dpStateOf (L := L) cov.t c.1 j) + tc.1 =
        horizCover L cov.t c := dpStateOf_sum_add hL cov.t_support c
    have hshift : dpShift tc.1 (dpStateOf (L := L) cov.t c.1) =
        dpStateOf (L := L) cov.t (n - rem) := by
      have h1 := dpShift_dpStateOf (L := L) cov.t hc
      have hidx : c.1 + 1 = n - rem := by simp [c]; omega
      rw [hidx] at h1
      exact h1
    have hcol : colCost V W ((a c : ℤ) - ((horizCover L cov.t c : ℕ) : ℤ)) ≤ (cov.f c : ENat) := by
      refine colCost_le_of_eq (s := cov.s c) ?_
      have h := cov.cover c
      zify at h
      linarith
    have htail := ih (by omega)
    have hpart :
        Finset.univ.filter (fun i : Fin n ↦ n - (rem + 1) ≤ i.1) =
          insert c (Finset.univ.filter (fun i : Fin n ↦ n - rem ≤ i.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c]
      omega
    have hcnot : c ∉ Finset.univ.filter (fun i : Fin n ↦ n - rem ≤ i.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      omega
    rw [hsum_cov, hshift, hpart, Finset.sum_insert hcnot]
    exact add_le_add hcol htail

private theorem exists_t_of_dpAux_ne_top {L V W n : ℕ} (hL : 2 ≤ L) {a : Fin n → ℕ} :
    ∀ rem : ℕ, rem ≤ n →
      ∀ t₀ : Fin n → ℕ,
        (∀ c : Fin n, n < c.1 + L → t₀ c = 0) →
        dpAux L V W a rem (dpStateOf (L := L) t₀ (n - rem)) ≠ ⊤ →
        ∃ t : Fin n → ℕ,
          (∀ c : Fin n, c.1 < n - rem → t c = t₀ c) ∧
          (∀ c : Fin n, n < c.1 + L → t c = 0) ∧
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - rem ≤ i.1),
            colCost V W ((a i : ℤ) - (horizCover L t i : ℤ)) ≤
              dpAux L V W a rem (dpStateOf (L := L) t₀ (n - rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ t₀ ht₀ _
    refine ⟨t₀, fun _ _ ↦ rfl, ht₀, ?_⟩
    have hempty : Finset.univ.filter (fun i : Fin n ↦ n - 0 ≤ i.1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    exact bot_le
  | succ rem ih =>
    intro hrem t₀ ht₀ hne
    have hc : n - (rem + 1) < n := by omega
    let c : Fin n := ⟨n - (rem + 1), hc⟩
    rw [dpAux, dite_eq_left hc] at hne ⊢
    let val : Fin V → ENat := fun tc ↦
      if n < c.1 + L → tc.1 = 0 then
        colCost V W
          ((a c : ℤ) - (((∑ j : Fin (L - 1), dpStateOf (L := L) t₀ c.1 j) + tc.1 : ℕ) : ℤ)) +
          dpAux L V W a rem (dpShift tc.1 (dpStateOf (L := L) t₀ c.1))
      else ⊤
    have hEq_iInf :
        (⨅ (tc : Fin V) (_ : n < c.1 + L → tc.1 = 0),
          colCost V W
            ((a c : ℤ) - (((∑ j : Fin (L - 1), dpStateOf (L := L) t₀ c.1 j) + tc.1 : ℕ) : ℤ)) +
            dpAux L V W a rem (dpShift tc.1 (dpStateOf (L := L) t₀ c.1))) =
          ⨅ tc : Fin V, val tc := by
      refine iInf_congr fun tc ↦ ?_
      dsimp only [val]
      by_cases h : n < c.1 + L → tc.1 = 0
      · rw [ite_eq_left h, iInf_pos h]
      · rw [ite_eq_right h, iInf_neg h]
    rw [hEq_iInf] at hne ⊢
    have hVne : Nonempty (Fin V) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hne (by simp)
    have hmem : (⨅ tc : Fin V, val tc) ∈ Set.range val := by
      have : (⨅ tc : Fin V, val tc) = sInf (Set.range val) := rfl
      rw [this]
      exact enat_sInf_mem (Set.range_nonempty val)
    rcases hmem with ⟨tc, htc_min⟩
    have htc_ne : val tc ≠ ⊤ := htc_min.symm ▸ hne
    have htc_ok : n < c.1 + L → tc.1 = 0 := by
      by_contra hnot
      have htop : val tc = ⊤ := by dsimp only [val]; exact ite_eq_right hnot
      exact htc_ne htop
    have hval_tc : val tc =
        colCost V W
          ((a c : ℤ) - (((∑ j : Fin (L - 1), dpStateOf (L := L) t₀ c.1 j) + tc.1 : ℕ) : ℤ)) +
          dpAux L V W a rem (dpShift tc.1 (dpStateOf (L := L) t₀ c.1)) := by
      dsimp only [val]
      exact ite_eq_left htc_ok
    rw [hval_tc] at htc_min htc_ne
    have htail_ne : dpAux L V W a rem (dpShift tc.1 (dpStateOf (L := L) t₀ c.1)) ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at htc_ne
      exact htc_ne rfl
    let t₁ : Fin n → ℕ := fun i ↦ if i = c then tc.1 else t₀ i
    have ht₁_supp : ∀ i : Fin n, n < i.1 + L → t₁ i = 0 := by
      intro i hi
      dsimp only [t₁]
      by_cases hic : i = c
      · subst hic
        simp only [↓reduceIte]
        exact htc_ok hi
      · simp only [hic, ↓reduceIte]
        exact ht₀ i hi
    have hstate_eq : dpStateOf (L := L) t₁ (n - rem) =
        dpShift tc.1 (dpStateOf (L := L) t₀ c.1) := by
      have h1 : dpStateOf (L := L) t₁ c.1 = dpStateOf (L := L) t₀ c.1 := by
        funext j
        unfold dpStateOf
        by_cases h : j.1 + 1 ≤ c.1 ∧ c.1 - (j.1 + 1) < n
        · simp only [h, and_self, ↓reduceDIte, t₁]
          have hne' : (⟨c.1 - (j.1 + 1), h.2⟩ : Fin n) ≠ c := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          simp only [hne', ↓reduceIte]
        · simp only [h, ↓reduceDIte]
      have h2 := dpShift_dpStateOf (L := L) t₁ hc
      have ht₁c : t₁ c = tc.1 := by simp [t₁]
      have hidx : c.1 + 1 = n - rem := by simp [c]; omega
      rw [← hidx, ← h2, ht₁c, h1]
    rw [← hstate_eq] at htail_ne htc_min
    obtain ⟨t, ht_pref, ht_supp, ht_sum⟩ := ih (by omega) t₁ ht₁_supp htail_ne
    refine ⟨t, ?_, ht_supp, ?_⟩
    · intro i hi
      have hi' : i.1 < n - rem := by omega
      rw [ht_pref i hi']
      have hne' : i ≠ c := by
        intro heq
        subst heq
        simp [c] at hi
      simp [t₁, hne']
    · have hpart :
          Finset.univ.filter (fun i : Fin n ↦ n - (rem + 1) ≤ i.1) =
            insert c (Finset.univ.filter (fun i : Fin n ↦ n - rem ≤ i.1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c]
        omega
      have hcnot : c ∉ Finset.univ.filter (fun i : Fin n ↦ n - rem ≤ i.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        omega
      rw [hpart, Finset.sum_insert hcnot, ← htc_min]
      have htc_eq : t c = tc.1 := by
        have hlt : c.1 < n - rem := by simp [c]; omega
        rw [ht_pref c hlt]
        simp [t₁]
      have hst_eq : dpStateOf (L := L) t c.1 = dpStateOf (L := L) t₀ c.1 := by
        funext j
        unfold dpStateOf
        by_cases h : j.1 + 1 ≤ c.1 ∧ c.1 - (j.1 + 1) < n
        · simp only [h, and_self, ↓reduceDIte]
          have hlt : c.1 - (j.1 + 1) < n - rem := by simp [c]; omega
          rw [ht_pref ⟨c.1 - (j.1 + 1), h.2⟩ hlt]
          have hne' : (⟨c.1 - (j.1 + 1), h.2⟩ : Fin n) ≠ c := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          simp only [t₁, hne', ↓reduceIte]
        · simp only [h, ↓reduceDIte]
      have hcov_eq : horizCover L t c =
          (∑ j : Fin (L - 1), dpStateOf (L := L) t₀ c.1 j) + tc.1 := by
        rw [← hst_eq, ← htc_eq]
        exact (dpStateOf_sum_add hL ht_supp c).symm
      rw [hcov_eq]
      exact add_le_add le_rfl ht_sum

/-- **Section 5.1 (Exactness of the branch-cut dynamic program)**:
the dynamic program restricting `t_c ∈ {0, ..., V - 1}` computes the exact optimum `K⋆`. -/
theorem dpCost_eq_optCost {L V W n : ℕ} (hL : 2 ≤ L) (hV : 1 ≤ V) (a : Fin n → ℕ) :
    dpCost L V W a = optCost L V W a := by
  apply le_antisymm
  · rw [le_optCost_iff]
    intro cov
    obtain ⟨cov', ht', hw'⟩ := exists_reduced_blockCover hV cov
    rw [← hw']
    unfold dpCost
    have h0 : dpStateOf (L := L) cov'.t (n - n) = fun _ ↦ 0 := by
      rw [Nat.sub_self]
      exact dpStateOf_zero cov'.t
    rw [← h0]
    refine le_trans (dpAux_le_blockCover hL cov' ht' n le_rfl) ?_
    rw [Nat.sub_self]
    have hall : Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.1) = Finset.univ := by
      ext i; simp
    rw [hall, BlockCover.wCost_eq_sum, enat_cast_sum]
  · by_cases htop : dpCost L V W a = ⊤
    · rw [htop]; exact le_top
    · unfold dpCost at htop ⊢
      have h0 : dpStateOf (L := L) (fun _ : Fin n ↦ 0) (n - n) = fun _ ↦ 0 := by
        rw [Nat.sub_self]
        exact dpStateOf_zero _
      rw [← h0] at htop ⊢
      obtain ⟨t, _, ht_supp, ht_le⟩ :=
        exists_t_of_dpAux_ne_top hL n le_rfl (fun _ ↦ 0) (fun _ _ ↦ rfl) htop
      rw [optCost_eq_iInf_colCost]
      refine le_trans (iInf₂_le t ht_supp) ?_
      rw [Nat.sub_self] at ht_le ⊢
      have hall : Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.1) = Finset.univ := by
        ext i; simp
      rw [hall] at ht_le
      exact ht_le

/-! ### Lemma 5 (`lem:B1`, horizontal-exchange reserve `B₁`) -/

/-- Strictly preceding horizontal starts covering column `c` sum to at most
`B₁(L, V) = (L - 1) * (V - 1)` when every `t_j < V` (Lemma 5, `lem:B1`). -/
theorem horizCover_prev_le_B1 {L V n : ℕ} {t : Fin n → ℕ} (ht : ∀ j : Fin n, t j < V)
    (c : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 < c.1 ∧ c.1 < j.1 + L), t j ≤
      heavyBaseB1 L V := by
  rw [heavyBaseB1_eq]
  let S := Finset.univ.filter (fun j : Fin n ↦ j.1 + L ≤ n ∧ j.1 < c.1 ∧ c.1 < j.1 + L)
  have hcard : S.card ≤ L - 1 := by
    have hsub : S.image Fin.val ⊆ Finset.Ico (c.1 + 1 - L) c.1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Ico]
      omega
    calc S.card = (S.image Fin.val).card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.Ico (c.1 + 1 - L) c.1).card := Finset.card_le_card hsub
      _ = c.1 - (c.1 + 1 - L) := Nat.card_Ico _ _
      _ ≤ L - 1 := by omega
  calc ∑ j ∈ S, t j ≤ ∑ _j ∈ S, (V - 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have := ht j
        omega
    _ = S.card * (V - 1) := Finset.sum_const_nat fun _ _ ↦ rfl
    _ ≤ (L - 1) * (V - 1) := Nat.mul_le_mul_right _ hcard

/-- Congruence-to-feasibility reserve lemma: if every `t_j < V`, `T_c + W * f ≡ a_c (mod V)`,
and `(coverCount L n c - 1) * (V - 1) + W * f ≤ a_c`, then `a_c = T_c + V * s + W * f` for
some `s : ℕ` (so `R_c = a_c - T_c ≥ W * f ≥ 0` and `V ∣ R_c - W * f`). -/
theorem horizCover_le_of_modEq {L V W n : ℕ} (hV : 1 ≤ V) {a t : Fin n → ℕ}
    (ht : ∀ j : Fin n, t j < V) (c : Fin n) (hm : 1 ≤ coverCount L n c) (f : ℕ)
    (hmod : ((horizCover L t c + W * f : ℕ) : ZMod V) = (a c : ZMod V))
    (hbase : (coverCount L n c - 1) * (V - 1) + W * f ≤ a c) :
    ∃ s : ℕ, a c = horizCover L t c + V * s + W * f := by
  have hTle : horizCover L t c ≤ coverCount L n c * (V - 1) :=
    horizCover_le_coverCount_mul ht c
  have hmul : coverCount L n c * (V - 1) = (coverCount L n c - 1) * (V - 1) + (V - 1) := by
    have : coverCount L n c = (coverCount L n c - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hlt : horizCover L t c + W * f < a c + V := by omega
  have hmodN : (horizCover L t c + W * f) ≡ a c [MOD V] :=
    (ZMod.natCast_eq_natCast_iff _ _ V).1 hmod
  have hle : horizCover L t c + W * f ≤ a c := by
    by_contra hgt
    push Not at hgt
    have hdvd : V ∣ (horizCover L t c + W * f - a c) := by
      have := (Nat.modEq_iff_dvd' (le_of_lt hgt)).1 hmodN.symm
      exact this
    have hpos : 0 < horizCover L t c + W * f - a c := by omega
    have hVle := Nat.le_of_dvd hpos hdvd
    omega
  have hdvd : V ∣ (a c - (horizCover L t c + W * f)) :=
    (Nat.modEq_iff_dvd' hle).1 hmodN
  rcases hdvd with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  omega

/-- **Lemma 5 (`lem:B1`, reserve form)**: when `B₁(L, V) + W * f ≤ a_c` and
`T_c + W * f ≡ a_c (mod V)` with reduced `t_j < V`, the residual `R_c = a_c - T_c` is
nonnegative and feasible with vertical count `s : ℕ` (in particular, for `f = 0`, `B₁ ≤ a_c`
and `T_c ≡ a_c (mod V)` give `colCost V W (a_c - T_c) = 0`). -/
theorem lemma_B1_guard {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V) (hn : L ≤ n)
    {a t : Fin n → ℕ} (ht : ∀ j : Fin n, t j < V) (c : Fin n) (f : ℕ)
    (hmod : ((horizCover L t c + W * f : ℕ) : ZMod V) = (a c : ZMod V))
    (hbase : heavyBaseB1 L V + W * f ≤ a c) :
    ∃ s : ℕ, a c = horizCover L t c + V * s + W * f := by
  refine horizCover_le_of_modEq hV ht c (one_le_coverCount hL hn c) f hmod ?_
  have hcL : coverCount L n c ≤ L := coverCount_le_L L n c
  have h1 : (coverCount L n c - 1) * (V - 1) ≤ (L - 1) * (V - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [heavyBaseB1_eq] at hbase
  omega

end Papers.arxiv_2607_23460
