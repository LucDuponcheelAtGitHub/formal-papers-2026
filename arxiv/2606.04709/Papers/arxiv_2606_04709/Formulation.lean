module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.Defs

/-!
# Boolean-to-Logistic Consistency and Weighted Embedding (§§2.2, 2.4)

Formalization of the structural properties in Sections 2.2 and 2.4 of Ismail Belgacem,
*A Bias-Corrected Weighted Logistic Model for Gene Regulatory Networks: Functional Equivalence with
the Product-of-Logistics and Comparison with Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- **Boolean-to-logistic consistency & product baseline (§2.2)**:
  `RegExpr.eval_disj_eq_not_conj_not`, `RegExpr.eval_mem_Icc`, `RegExpr.eval_mem_Ioo`,
  `RegExpr.tendsto_eval_atTop_of_matchesBoolState`, `deMorganOr_mem_Icc`, `deMorganOr_mem_Ioo`,
  `RegulatoryNetwork.prodReg_pos`, `RegulatoryNetwork.prodReg_le_one`,
  `RegulatoryNetwork.prodReg_eq_prod_sigmoid_sign`,
  `RegulatoryNetwork.prodReg_eq_prod_sigmoid_scaledInput`,
  `RegulatoryNetwork.prodReg_at_criticalPoint`, `RegulatoryNetwork.prodReg_eq_indexed_prod`.
- **Signed weighted embedding & magnitude split (§2.4)**:
  `RegulatoryNetwork.weightedSum_eq_sum_regulators`,
  `RegulatoryNetwork.lam_mul_weightedSum_eq_sum_scaledInput`,
  `RegulatoryNetwork.weightedSum_at_criticalPoint`,
  `RegulatoryNetwork.weighted_displacement_split_pos`,
  `RegulatoryNetwork.weighted_displacement_split_neg`,
  `RegulatoryNetwork.lam_mul_weightedSum_eq_sum_regulators_abs`,
  `RegulatoryNetwork.wgtReg_single_activator`, `RegulatoryNetwork.wgtReg_single_repressor`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 2.2, Remark 2, Eq. (8) (`journal_paper.tex:518–607`):
  `RegExpr.eval_disj_eq_not_conj_not`, `RegExpr.eval_mem_Icc`, `RegExpr.eval_mem_Ioo`,
  `RegExpr.tendsto_eval_atTop_of_matchesBoolState`, `deMorganOr_mem_Icc`, `deMorganOr_mem_Ioo`,
  `RegulatoryNetwork.prodReg_eq_prod_sigmoid_sign`,
  `RegulatoryNetwork.prodReg_eq_prod_sigmoid_scaledInput`,
  `RegulatoryNetwork.prodReg_at_criticalPoint`, `RegulatoryNetwork.prodReg_eq_indexed_prod`.
- Proposition 1, Eq. (11), Remark 3 (`journal_paper.tex:674–715`):
  `RegulatoryNetwork.weighted_displacement_split_pos`,
  `RegulatoryNetwork.weighted_displacement_split_neg`,
  `RegulatoryNetwork.lam_mul_weightedSum_eq_sum_regulators_abs`,
  `RegulatoryNetwork.wgtReg_single_activator`, `RegulatoryNetwork.wgtReg_single_repressor`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_04709

/-! ### 1. Boolean-to-Logistic Consistency and Product Baseline (§2.2) -/

namespace RegExpr

section Consistency

variable {n : ℕ}

/-- Recursive De Morgan equivalence `Φ(⋁_l C_l) = Φ(¬ ⋀_l ¬ C_l)`. -/
theorem eval_disj_eq_not_conj_not (lam : ℝ) (x : Fin n → ℝ) (es : List (RegExpr n)) :
    (disj es).eval lam x = (not (conj (es.map not))).eval lam x := by
  simp [List.map_map, Function.comp_def]

private def size : RegExpr n → ℕ
  | posLit _ _ => 1
  | not e => e.size + 1
  | conj es => (es.map size).sum + 1
  | disj es => (es.map size).sum + 1

@[simp] private lemma size_not (e : RegExpr n) : (not e).size = e.size + 1 := by simp [size]
@[simp] private lemma size_conj (es : List (RegExpr n)) :
    (conj es).size = (es.map size).sum + 1 := by simp [size]
@[simp] private lemma size_disj (es : List (RegExpr n)) :
    (disj es).size = (es.map size).sum + 1 := by simp [size]

private lemma list_prod_mem_Icc {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u ∧ u ≤ 1) :
    0 ≤ l.prod ∧ l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a s ih =>
    obtain ⟨ha0, ha1⟩ := hl a List.mem_cons_self
    obtain ⟨hs0, hs1⟩ := ih fun u hu ↦ hl u (List.mem_cons_of_mem a hu)
    simp only [List.prod_cons]; exact ⟨mul_nonneg ha0 hs0, by nlinarith⟩

private lemma list_prod_mem_Ioo {l : List ℝ} (hne : l ≠ []) (hl : ∀ u ∈ l, 0 < u ∧ u < 1) :
    0 < l.prod ∧ l.prod < 1 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a s ih =>
    obtain ⟨ha0, ha1⟩ := hl a List.mem_cons_self
    cases s with
    | nil => simpa using ⟨ha0, ha1⟩
    | cons b t =>
      obtain ⟨hs0, hs1⟩ := ih (List.cons_ne_nil b t) fun u hu ↦ hl u (List.mem_cons_of_mem a hu)
      have hmul : a * (b :: t).prod < 1 := by nlinarith
      exact ⟨by simpa only [List.prod_cons] using mul_pos ha0 hs0,
        by simpa only [List.prod_cons] using hmul⟩

/-- For every regulatory expression `e`, `0 ≤ e.eval lam x ≤ 1`. -/
theorem eval_mem_Icc (lam : ℝ) (x : Fin n → ℝ) (e : RegExpr n) :
    0 ≤ e.eval lam x ∧ e.eval lam x ≤ 1 := by
  cases e with
  | posLit j θ =>
    rw [eval_posLit]
    exact ⟨(logisticAct_pos _ _ _).le, (logisticAct_lt_one _ _ _).le⟩
  | not e' =>
    have ⟨h0, h1⟩ := eval_mem_Icc lam x e'
    rw [eval_not]; exact ⟨by linarith, by linarith⟩
  | conj es =>
    rw [eval_conj]
    refine list_prod_mem_Icc fun u hu ↦ ?_
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hu
    exact eval_mem_Icc lam x e'
  | disj es =>
    rw [eval_disj]
    have ⟨hp0, hp1⟩ : 0 ≤ (es.map fun e' ↦ 1 - e'.eval lam x).prod ∧
        (es.map fun e' ↦ 1 - e'.eval lam x).prod ≤ 1 := by
      refine list_prod_mem_Icc fun u hu ↦ ?_
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hu
      obtain ⟨h0, h1⟩ := eval_mem_Icc lam x e'
      exact ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
termination_by e.size
decreasing_by
  all_goals
    simp only [size_not, size_conj, size_disj, Nat.lt_add_one_iff]
    first | omega | exact List.le_sum_of_mem (List.mem_map_of_mem (by assumption))

/-- Every proper regulatory expression evaluates strictly inside `(0, 1)`. -/
theorem eval_mem_Ioo (lam : ℝ) (x : Fin n → ℝ) (e : RegExpr n) :
    e.IsProper → 0 < e.eval lam x ∧ e.eval lam x < 1 := by
  cases e with
  | posLit j θ =>
    intro _
    rw [eval_posLit]; exact ⟨logisticAct_pos _ _ _, logisticAct_lt_one _ _ _⟩
  | not e' =>
    intro he
    rw [isProper_not] at he
    have ⟨h0, h1⟩ := eval_mem_Ioo lam x e' he
    rw [eval_not]; exact ⟨by linarith, by linarith⟩
  | conj es =>
    intro he
    rw [isProper_conj] at he
    obtain ⟨hne, hall⟩ := he
    rw [eval_conj]
    refine list_prod_mem_Ioo (by simpa using hne) fun u hu ↦ ?_
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hu
    exact eval_mem_Ioo lam x e' (hall e' he')
  | disj es =>
    intro he
    rw [isProper_disj] at he
    obtain ⟨hne, hall⟩ := he
    rw [eval_disj]
    have ⟨hp0, hp1⟩ : 0 < (es.map fun e' ↦ 1 - e'.eval lam x).prod ∧
        (es.map fun e' ↦ 1 - e'.eval lam x).prod < 1 := by
      refine list_prod_mem_Ioo (by simpa using hne) fun u hu ↦ ?_
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hu
      obtain ⟨h0, h1⟩ := eval_mem_Ioo lam x e' (hall e' he')
      exact ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
termination_by e.size
decreasing_by
  all_goals
    simp only [size_not, size_conj, size_disj, Nat.lt_add_one_iff]
    first | omega | exact List.le_sum_of_mem (List.mem_map_of_mem (by assumption))

private lemma tendsto_list_prod {α : Type*} {l : Filter α} {es : List (RegExpr n)}
    {F : RegExpr n → α → ℝ} {g : RegExpr n → ℝ}
    (h : ∀ e ∈ es, Tendsto (F e) l (𝓝 (g e))) :
    Tendsto (fun a ↦ (es.map fun e ↦ F e a).prod) l (𝓝 (es.map g).prod) := by
  induction es with
  | nil => simpa using tendsto_const_nhds (x := (1 : ℝ))
  | cons e s ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h e List.mem_cons_self).mul (ih fun e' he' ↦ h e' (List.mem_cons_of_mem e he'))

private lemma list_prod_bool_conj (b : Fin n → Bool) (es : List (RegExpr n)) :
    (es.map fun e ↦ if e.evalBool b then (1 : ℝ) else 0).prod =
      if es.all (evalBool b) then 1 else 0 := by
  induction es with
  | nil => simp
  | cons e s ih =>
    simp only [List.map_cons, List.prod_cons, List.all_cons, ih, Bool.and_eq_true]
    split_ifs <;> norm_num <;> tauto

private lemma list_prod_bool_disj (b : Fin n → Bool) (es : List (RegExpr n)) :
    1 - (es.map fun e ↦ 1 - if e.evalBool b then (1 : ℝ) else 0).prod =
      if es.any (evalBool b) then 1 else 0 := by
  induction es with
  | nil => simp
  | cons e s ih =>
    simp only [List.map_cons, List.prod_cons, List.any_cons, Bool.or_eq_true]
    have htail : (s.map fun e' ↦ 1 - if e'.evalBool b then (1 : ℝ) else 0).prod =
        1 - if s.any (evalBool b) then 1 else 0 := by linarith
    rw [htail]
    split_ifs <;> norm_num <;> tauto

/-- High-steepness saturation limit (`λ → +∞`): when `x` satisfies `MatchesBoolState x b e`,
`e.eval λ x` converges to `1` if `e.evalBool b = true` and to `0` if `e.evalBool b = false`. -/
theorem tendsto_eval_atTop_of_matchesBoolState {x : Fin n → ℝ} {b : Fin n → Bool}
    (e : RegExpr n) :
    e.MatchesBoolState x b →
      Tendsto (fun lam ↦ e.eval lam x) atTop (𝓝 (if e.evalBool b then (1 : ℝ) else 0)) := by
  cases e with
  | posLit j θ =>
    intro hm
    rw [matchesBoolState_posLit] at hm
    simp only [eval_posLit, evalBool_posLit, logisticAct_def]
    cases hbj : b j
    · simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      exact Real.tendsto_sigmoid_atBot.comp
        (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.mpr hm) tendsto_id)
    · simp only [hbj, ↓reduceIte] at hm ⊢
      exact Real.tendsto_sigmoid_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hm))
  | not e' =>
    intro hm
    rw [matchesBoolState_not] at hm
    have ih := tendsto_eval_atTop_of_matchesBoolState e' hm
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub ih
    have hlim : (1 : ℝ) - (if e'.evalBool b then 1 else 0) =
        if (not e').evalBool b then 1 else 0 := by
      rw [evalBool_not]; cases e'.evalBool b <;> norm_num
    rw [hlim] at hsub
    exact hsub.congr fun lam ↦ (eval_not lam x e').symm
  | conj es =>
    intro hm
    rw [matchesBoolState_conj] at hm
    have hp := tendsto_list_prod (l := atTop) (es := es)
      (F := fun e' lam ↦ e'.eval lam x)
      (g := fun e' ↦ if e'.evalBool b then (1 : ℝ) else 0) fun e' he' ↦
        tendsto_eval_atTop_of_matchesBoolState e' (hm e' he')
    rw [list_prod_bool_conj, ← evalBool_conj] at hp
    exact hp.congr fun lam ↦ (eval_conj lam x es).symm
  | disj es =>
    intro hm
    rw [matchesBoolState_disj] at hm
    have hp := tendsto_list_prod (l := atTop) (es := es)
      (F := fun e' lam ↦ 1 - e'.eval lam x)
      (g := fun e' ↦ 1 - if e'.evalBool b then (1 : ℝ) else 0) fun e' he' ↦
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_eval_atTop_of_matchesBoolState e' (hm e' he'))
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    rw [list_prod_bool_disj, ← evalBool_disj] at hsub
    exact hsub.congr fun lam ↦ (eval_disj lam x es).symm
termination_by e.size
decreasing_by
  all_goals
    simp only [size_not, size_conj, size_disj, Nat.lt_add_one_iff]
    first | omega | exact List.le_sum_of_mem (List.mem_map_of_mem (by assumption))

end Consistency

end RegExpr

/-- `deMorganOr s p` stays in `[0, 1]` for any `s` whenever `p l ∈ [0, 1]` on `s`. -/
theorem deMorganOr_mem_Icc {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ l ∈ s, 0 ≤ p l ∧ p l ≤ 1) :
    0 ≤ deMorganOr s p ∧ deMorganOr s p ≤ 1 := by
  rw [deMorganOr_def]
  have hp0 : 0 ≤ ∏ l ∈ s, (1 - p l) := Finset.prod_nonneg fun l hl ↦ sub_nonneg.mpr (hp l hl).2
  have hp1 : ∏ l ∈ s, (1 - p l) ≤ 1 :=
    Finset.prod_le_one₀ (fun l hl ↦ sub_nonneg.mpr (hp l hl).2) fun l hl ↦ sub_le_self 1 (hp l hl).1
  exact ⟨by linarith, by linarith⟩

/-- `deMorganOr s p` lies strictly in `(0, 1)` when `s` is nonempty and `p l ∈ (0, 1)` on `s`. -/
theorem deMorganOr_mem_Ioo {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {p : ι → ℝ}
    (hp : ∀ l ∈ s, 0 < p l ∧ p l < 1) :
    0 < deMorganOr s p ∧ deMorganOr s p < 1 := by
  classical
  rw [deMorganOr_def]
  have hp0 : 0 < ∏ l ∈ s, (1 - p l) := Finset.prod_pos fun l hl ↦ sub_pos.mpr (hp l hl).2
  obtain ⟨l₀, hl₀⟩ := hs
  have hrest : ∏ l ∈ s.erase l₀, (1 - p l) ≤ 1 :=
    Finset.prod_le_one₀ (fun l hl ↦ sub_nonneg.mpr (hp l (Finset.mem_of_mem_erase hl)).2.le)
      fun l hl ↦ sub_le_self 1 (hp l (Finset.mem_of_mem_erase hl)).1.le
  have hp1 : ∏ l ∈ s, (1 - p l) < 1 := by
    rw [← Finset.mul_prod_erase s _ hl₀]
    have hrest_pos : 0 < ∏ l ∈ s.erase l₀, (1 - p l) :=
      Finset.prod_pos fun l hl ↦ sub_pos.mpr (hp l (Finset.mem_of_mem_erase hl)).2
    nlinarith [sub_pos.mpr (hp l₀ hl₀).2, sub_lt_self 1 (hp l₀ hl₀).1]
  exact ⟨by linarith, by linarith⟩

namespace RegulatoryNetwork

section ProductModel

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Strict positivity `0 < G.prodReg i x` on all states `x`. -/
theorem prodReg_pos (i : Fin n) (x : Fin n → ℝ) : 0 < G.prodReg i x :=
  mul_pos (Finset.prod_pos fun _ _ ↦ logisticAct_pos _ _ _)
    (Finset.prod_pos fun _ _ ↦ logisticRep_pos _ _ _)

/-- Upper bound `G.prodReg i x ≤ 1` on all states `x`. -/
theorem prodReg_le_one (i : Fin n) (x : Fin n → ℝ) : G.prodReg i x ≤ 1 := by
  rw [prodReg_def]
  nlinarith [Finset.prod_le_one₀ (s := G.activators i) (fun _ _ ↦ (logisticAct_pos _ _ _).le)
      (fun j _ ↦ (logisticAct_lt_one (x j) (G.θ i j) G.lam).le),
    Finset.prod_nonneg (s := G.repressors i) fun k _ ↦ (logisticRep_pos (x k) (G.θ i k) G.lam).le,
    Finset.prod_le_one₀ (s := G.repressors i) (fun _ _ ↦ (logisticRep_pos _ _ _).le)
      (fun k _ ↦ (logisticRep_lt_one (x k) (G.θ i k) G.lam).le)]

/-- Sign-encoded single-product form valid for arbitrary real weights `w_{ij} ∈ ℝ`:
`f_i^{prod}(x) = ∏_{j ∈ regulators i} σ(λ · sign(w_{ij}) · (x_j - θ_{ij}))`. -/
theorem prodReg_eq_prod_sigmoid_sign (i : Fin n) (x : Fin n → ℝ) :
    G.prodReg i x =
      ∏ j ∈ G.regulators i,
        Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) := by
  rw [prodReg_def, ← G.activators_union_repressors_eq_regulators i,
    Finset.prod_union (G.disjoint_activators_repressors i)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [mem_activators_iff] at hj; simp [hj, logisticAct_def]
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hnot : ¬ 0 < G.w i k := not_lt.mpr (G.mem_repressors_iff.mp hk).le
    simp only [hnot, ↓reduceIte, logisticRep_def]; congr 1; ring

/-- Under unit-magnitude weights on gene `i`'s regulators (`|w_{ij}| = 1` for `j ∈ regulators i`),
`f_i^{prod}(x) = ∏_{j ∈ regulators i} σ(u_j)` with `u_j = w_{ij} λ (x_j - θ_{ij})`. -/
theorem prodReg_eq_prod_sigmoid_scaledInput_of_unit (i : Fin n)
    (hw : ∀ j ∈ G.regulators i, |G.w i j| = 1) (x : Fin n → ℝ) :
    G.prodReg i x = ∏ j ∈ G.regulators i, Real.sigmoid (G.scaledInput i j x) := by
  rw [G.prodReg_eq_prod_sigmoid_sign i x]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have habs := hw j hj
  rcases lt_or_gt_of_ne (G.mem_regulators_iff.mp hj) with hneg | hpos
  · have hwj : G.w i j = -1 := by rw [abs_of_neg hneg] at habs; linarith
    have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = -1 := by split_ifs <;> linarith
    rw [hif, scaledInput_apply, hwj]; congr 1; ring
  · have hwj : G.w i j = 1 := by rwa [abs_of_pos hpos] at habs
    have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = 1 := by split_ifs <;> linarith
    rw [hif, scaledInput_apply, hwj]; congr 1; ring

/-- Under `G.IsUnitMagnitude`, `f_i^{prod}(x) = ∏_{j ∈ regulators i} σ(scaledInput G i j x)`. -/
theorem prodReg_eq_prod_sigmoid_scaledInput (hG : G.IsUnitMagnitude) (i : Fin n)
    (x : Fin n → ℝ) :
    G.prodReg i x = ∏ j ∈ G.regulators i, Real.sigmoid (G.scaledInput i j x) :=
  G.prodReg_eq_prod_sigmoid_scaledInput_of_unit i
    (fun j hj ↦ hG i j (G.mem_regulators_iff.mp hj)) x

/-- Critical-point value of the product-of-logistics: when every regulator of gene `i` sits at its
threshold `θ_{ij}`, `f_i^{prod}(x) = (1 / 2)^{m_i}`. -/
theorem prodReg_at_criticalPoint {i : Fin n} {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    G.prodReg i x = (1 / 2 : ℝ) ^ G.inDegree i := by
  rw [G.prodReg_eq_prod_sigmoid_sign i x, inDegree_def, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [hx j hj, sub_self, mul_zero, Real.sigmoid_zero]; norm_num

/-- Equivalent compact sign-encoded form along an explicit enumeration `idx : Fin m ↪ Fin n` of
`G.regulators i` with signs `ε r = +1` on `𝒜_i` and `ε r = -1` on `ℛ_i`. -/
theorem prodReg_eq_indexed_prod {i : Fin n} {m : ℕ} (idx : Fin m ↪ Fin n)
    (hidx : Finset.univ.map idx = G.regulators i) (ε : Fin m → ℝ)
    (hε : ∀ r : Fin m, ε r = if 0 < G.w i (idx r) then 1 else -1) (x : Fin n → ℝ) :
    G.prodReg i x =
      ∏ r : Fin m, Real.sigmoid (G.lam * ε r * (x (idx r) - G.θ i (idx r))) := by
  rw [G.prodReg_eq_prod_sigmoid_sign i x, ← hidx, Finset.prod_map]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [hε r]

end ProductModel

/-! ### 2. Signed Weighted Embedding and Magnitude Split (§2.4) -/

section WeightedEmbedding

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- `weightedSum` restricts to the active regulator set `G.regulators i`. -/
theorem weightedSum_eq_sum_regulators (i : Fin n) (x : Fin n → ℝ) :
    G.weightedSum i x = ∑ j ∈ G.regulators i, G.w i j * (x j - G.θ i j) := by
  rw [weightedSum_def]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_regulators_iff, not_not] at hj; simp [hj]

/-- `λ S_i(x)` equals the sum of scaled regulator inputs `∑_{j ∈ regulators i} u_j`. -/
theorem lam_mul_weightedSum_eq_sum_scaledInput (i : Fin n) (x : Fin n → ℝ) :
    G.lam * G.weightedSum i x = ∑ j ∈ G.regulators i, G.scaledInput i j x := by
  rw [weightedSum_eq_sum_regulators, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [scaledInput_apply]; ring

/-- At any critical point of gene `i`, the signed weighted sum `S_i(x)` vanishes. -/
theorem weightedSum_at_criticalPoint {i : Fin n} {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    G.weightedSum i x = 0 := by
  rw [weightedSum_eq_sum_regulators]
  exact Finset.sum_eq_zero fun j hj ↦ by rw [hx j hj, sub_self, mul_zero]

/-- Activation split in `S_i(x)`: for `0 < w_{ij}`,
`w_{ij}(x_j - θ_{ij}) = |w_{ij}|(x_j - θ_{ij})`. -/
theorem weighted_displacement_split_pos {i j : Fin n} (hw : 0 < G.w i j) (x : Fin n → ℝ) :
    G.w i j * (x j - G.θ i j) = |G.w i j| * (x j - G.θ i j) := by rw [abs_of_pos hw]

/-- Repression split in `S_i(x)`: for `w_{ij} < 0`,
`w_{ij}(x_j - θ_{ij}) = -|w_{ij}|(x_j - θ_{ij}) = |w_{ij}|(θ_{ij} - x_j)`. -/
theorem weighted_displacement_split_neg {i j : Fin n} (hw : G.w i j < 0) (x : Fin n → ℝ) :
    G.w i j * (x j - G.θ i j) = -|G.w i j| * (x j - G.θ i j) ∧
      -|G.w i j| * (x j - G.θ i j) = |G.w i j| * (G.θ i j - x j) := by
  rw [abs_of_neg hw]; exact ⟨by ring, by ring⟩

/-- Magnitude-sign decomposition of `λ S_i(x)`: each active weight factorizes into an effective
edge steepness `λ |w_{ij}|` times a signed unit displacement `±(x_j - θ_{ij})`. -/
theorem lam_mul_weightedSum_eq_sum_regulators_abs (i : Fin n) (x : Fin n → ℝ) :
    G.lam * G.weightedSum i x =
      ∑ j ∈ G.regulators i,
        (G.lam * |G.w i j|) * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j) := by
  rw [G.weightedSum_eq_sum_regulators, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases lt_or_gt_of_ne (G.mem_regulators_iff.mp hj) with hneg | hpos
  · have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = -1 := by split_ifs <;> linarith
    rw [hif, abs_of_neg hneg]; ring
  · have hif : (if 0 < G.w i j then (1 : ℝ) else -1) = 1 := by split_ifs <;> linarith
    rw [hif, abs_of_pos hpos]; ring

/-- For a gene regulated by a single activator `j₀`, `wgtReg` equals `logisticAct` with rescaled
steepness `λ |w_{i j₀}|`. -/
theorem wgtReg_single_activator {i j₀ : Fin n} (hreg : G.regulators i = {j₀})
    (hw : 0 < G.w i j₀) (x : Fin n → ℝ) :
    G.wgtReg i x = logisticAct (x j₀) (G.θ i j₀) (G.lam * |G.w i j₀|) := by
  rw [wgtReg_def, weightedSum_eq_sum_regulators, hreg, Finset.sum_singleton,
    weighted_displacement_split_pos G hw, logisticAct_def, mul_assoc]

/-- For a gene regulated by a single repressor `j₀`, `wgtReg` equals `logisticRep` with rescaled
steepness `λ |w_{i j₀}|`. -/
theorem wgtReg_single_repressor {i j₀ : Fin n} (hreg : G.regulators i = {j₀})
    (hw : G.w i j₀ < 0) (x : Fin n → ℝ) :
    G.wgtReg i x = logisticRep (x j₀) (G.θ i j₀) (G.lam * |G.w i j₀|) := by
  obtain ⟨h1, h2⟩ := G.weighted_displacement_split_neg hw x
  rw [wgtReg_def, weightedSum_eq_sum_regulators, hreg, Finset.sum_singleton, h1, h2,
    logisticRep_def, mul_assoc]

end WeightedEmbedding

end RegulatoryNetwork

end Papers.arxiv_2606_04709
