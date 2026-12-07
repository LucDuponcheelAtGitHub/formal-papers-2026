module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ton That Quoc Tan, "Independence
   Polynomials of graphs and degree of $h$-polynomials of edge ideals", arXiv:2602.12169v2,
   https://arxiv.org/abs/2602.12169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12169.Elimination
public import PaperLib.Combinatorics.SimpleGraph.Antiregular

/-!
# Section 4.4: Antiregular Graphs (`arXiv:2602.12169v2`)

Formalizes Section 4.4 on connected (`A_n`) and disconnected (`\overline{A}_n`) antiregular
graphs.

## Source correspondence

`h-polynomialV5.tex:1582-1683`:
- Uniqueness and classification (`L1587-1592`): `exists_unique_antiregularGraph`.
- Merris recurrences and Figure 3 (`L1594-1624, L1647`): `antiregularGraph_one_iso`,
  `antiregularGraph_two_eq_top`, `antiregularGraph_succ_iso`, `compl_antiregularGraph_succ_iso`,
  `antiregularGraph_add_two_iso`, `antiregularGraph_three_iso_pathGraph_three`.
- `Lemma \ref{antiregular}` (`L1628-1666`):
  `independencePolynomial_eval_neg_one_antiregularGraph`,
  `independencePolynomial_eval_neg_one_compl_antiregularGraph`,
  `derivative_independencePolynomial_eval_neg_one_compl_antiregularGraph`.
- Main Theorem (`L1668-1683`): `natDegree_hPoly_antiregularGraph`,
  `natDegree_hPoly_compl_antiregularGraph`, `natDegree_hPoly_of_isAntiregular_connected`,
  `natDegree_hPoly_of_isAntiregular_not_connected`.
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Private Helpers -/

private lemma natDegree_hPoly_eq_indepNum_sub_one_anti {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (h0 : G.independencePolynomial.eval (-1) = 0)
    (h1 : (Polynomial.derivative G.independencePolynomial).eval (-1) ≠ 0) :
    (hPoly G).natDegree = G.indepNum - 1 := by
  classical
  have hfind : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) = 1 := by
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' (exists_iterate_derivative_eval_neg_one_ne_zero G) (by simpa using h1)
    · by_contra hlt
      have hzero : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) = 0 := by omega
      have hspec := Nat.find_spec (exists_iterate_derivative_eval_neg_one_ne_zero G)
      rw [hzero] at hspec
      exact hspec (by simpa using h0)
  rw [natDegree_hPoly_eq_indepNum_sub_min G, hfind]

private def joinCongr {V₁ W₁ V₂ W₂ : Type*} {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    G₁.join G₂ ≃g H₁.join H₂ where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp [SimpleGraph.join_adj, e₁.map_adj_iff, e₂.map_adj_iff]

/-! ### Uniqueness and Classification (`h-polynomialV5.tex:1590-1592`) -/

section Classification

/-- For every `n ≥ 2`, `antiregularGraph n` is the unique connected antiregular graph on `n`
vertices up to isomorphism, `(antiregularGraph n)ᶜ` is the unique disconnected antiregular graph
on `n` vertices up to isomorphism, and the two are non-isomorphic. -/
theorem exists_unique_antiregularGraph.{u} {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n).IsAntiregular ∧
      (antiregularGraph n).Connected ∧
      (antiregularGraph n)ᶜ.IsAntiregular ∧
      ¬ (antiregularGraph n)ᶜ.Connected ∧
      IsEmpty (antiregularGraph n ≃g (antiregularGraph n)ᶜ) ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Fintype.card V = n → G.IsAntiregular →
          (G.Connected → Nonempty (G ≃g antiregularGraph n)) ∧
          (¬ G.Connected → Nonempty (G ≃g (antiregularGraph n)ᶜ)) := by
  refine ⟨isAntiregular_antiregularGraph hn, connected_antiregularGraph hn,
    isAntiregular_compl_antiregularGraph hn, not_connected_compl_antiregularGraph hn,
    not_nonempty_iso_compl_antiregularGraph hn, ?_⟩
  intro V _ G _ hcard hG
  refine ⟨fun hc ↦ ?_, fun hnc ↦ ?_⟩
  · subst hcard
    exact hG.connected_iff_nonempty_iso_antiregularGraph.mp hc
  · subst hcard
    exact hG.not_connected_iff_nonempty_iso_compl_antiregularGraph.mp hnc

end Classification

/-! ### Merris Recursive Decompositions -/

section MerrisRecurrences

/-- Base case `A_1 ≃g K_1`. -/
def antiregularGraph_one_iso : antiregularGraph 1 ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ := 0
  left_inv i := Subsingleton.elim _ i
  right_inv u := Subsingleton.elim _ u
  map_rel_iff' {a b} := by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp

/-- Base case `A_2 = K_2`. -/
theorem antiregularGraph_two_eq_top : antiregularGraph 2 = ⊤ :=
  SimpleGraph.antiregularGraph_two_eq_top

private def antiregularSuccEquiv (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun i :=
    if hi : i.val = n then Sum.inl ()
    else Sum.inr ⟨n - 1 - i.val, by omega⟩
  invFun
    | Sum.inl () => ⟨n, by omega⟩
    | Sum.inr j => ⟨n - 1 - j.val, by omega⟩
  left_inv i := by
    by_cases hi : i.val = n
    · simp only [hi, ↓reduceDIte]
      exact Fin.ext hi.symm
    · simp only [hi, ↓reduceDIte]
      apply Fin.ext
      have hlt : i.val < n := by omega
      dsimp only
      omega
  right_inv
    | Sum.inl () => by simp
    | Sum.inr j => by
      have hj : j.val < n := j.isLt
      have hne : n - 1 - j.val ≠ n := by omega
      simp only [hne, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- First Merris recurrence: `A_{n+1} ≃g K_1 + \overline{A}_n` for all `n : ℕ`. -/
def antiregularGraph_succ_iso (n : ℕ) :
    antiregularGraph (n + 1) ≃g (⊤ : SimpleGraph Unit).join (antiregularGraph n)ᶜ where
  toEquiv := antiregularSuccEquiv n
  map_rel_iff' {a b} := by
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    dsimp only [antiregularSuccEquiv, Equiv.coe_fn_mk]
    by_cases ha : a.val = n <;> by_cases hb : b.val = n
    · have hab : a = b := Fin.ext (ha.trans hb.symm)
      subst hab
      simp [ha]
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.join_adj_inl_inr, antiregularGraph_adj, true_iff]
      refine ⟨fun h ↦ hb (by rw [← congrArg Fin.val h]; exact ha), by omega⟩
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.join_adj_inr_inl, antiregularGraph_adj, true_iff]
      refine ⟨fun h ↦ ha (by rw [congrArg Fin.val h]; exact hb), by omega⟩
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.join_adj_inr, compl_adj, antiregularGraph_adj,
        ne_eq, Fin.ext_iff, not_and, not_le]
      constructor
      · rintro ⟨hne, hlt⟩
        exact ⟨by omega, by omega⟩
      · rintro ⟨hne, hge⟩
        exact ⟨by omega, fun _ ↦ by omega⟩

/-- Complement recurrence: `\overline{A}_{n+1} ≃g K_1 ∪ A_n` for all `n : ℕ`. -/
def compl_antiregularGraph_succ_iso (n : ℕ) :
    (antiregularGraph (n + 1))ᶜ ≃g (⊤ : SimpleGraph Unit) ⊕g antiregularGraph n where
  toEquiv := antiregularSuccEquiv n
  map_rel_iff' {a b} := by
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    dsimp only [antiregularSuccEquiv, Equiv.coe_fn_mk]
    by_cases ha : a.val = n <;> by_cases hb : b.val = n
    · have hab : a = b := Fin.ext (ha.trans hb.symm)
      subst hab
      simp [ha]
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, compl_adj, antiregularGraph_adj,
        false_iff, not_and]
      intro hne hle
      exact hle hne (by omega)
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, compl_adj, antiregularGraph_adj,
        false_iff, not_and]
      intro hne hle
      exact hle hne (by omega)
    · simp only [ha, hb, ↓reduceDIte, SimpleGraph.sum_adj_inr, compl_adj, antiregularGraph_adj,
        ne_eq, Fin.ext_iff, not_and, not_le]
      constructor
      · rintro ⟨hne, hge⟩
        exact ⟨by omega, fun _ ↦ by omega⟩
      · rintro ⟨hne, hlt⟩
        exact ⟨by omega, by omega⟩

/-- Second Merris recurrence: `A_{n+2} ≃g K_1 + (K_1 ∪ A_n)` for all `n : ℕ`. -/
def antiregularGraph_add_two_iso (n : ℕ) :
    antiregularGraph (n + 2) ≃g
      (⊤ : SimpleGraph Unit).join ((⊤ : SimpleGraph Unit) ⊕g antiregularGraph n) :=
  (antiregularGraph_succ_iso (n + 1)).trans (joinCongr Iso.refl (compl_antiregularGraph_succ_iso n))

/-- Isomorphism between the 3-vertex connected antiregular graph `A_3` and `P_3`. -/
def antiregularGraph_three_iso_pathGraph_three :
    antiregularGraph 3 ≃g pathGraph 3 where
  toFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
  invFun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> decide

end MerrisRecurrences

/-! ### Independence Polynomial Recurrences and `-1` Evaluations -/

section AntiregularLemma

/-- `I(A_1, t) = 1 + t`. -/
theorem independencePolynomial_antiregularGraph_one :
    (antiregularGraph 1).independencePolynomial = 1 + Polynomial.X :=
  independencePolynomial_of_unique (antiregularGraph 1)

/-- `I(A_2, t) = 1 + 2 * t`. -/
theorem independencePolynomial_antiregularGraph_two :
    (antiregularGraph 2).independencePolynomial = 1 + 2 * Polynomial.X := by
  rw [(antiregularGraph_succ_iso 1).independencePolynomial_eq, independencePolynomial_join,
    independencePolynomial_of_unique, independencePolynomial_of_unique]
  ring

/-- Independence polynomial recurrence for connected antiregular graphs:
`I(A_{n+2}, t) = (1 + t) * (1 + I(A_n, t)) - 1`. -/
theorem independencePolynomial_antiregularGraph_add_two (n : ℕ) :
    (antiregularGraph (n + 2)).independencePolynomial =
      (1 + Polynomial.X) * (1 + (antiregularGraph n).independencePolynomial) - 1 := by
  rw [(antiregularGraph_add_two_iso n).independencePolynomial_eq, independencePolynomial_join,
    independencePolynomial_disjointSum, independencePolynomial_of_unique]
  ring

/-- Independence polynomial recurrence for disconnected antiregular graphs:
`I(\overline{A}_{n+1}, t) = (1 + t) * I(A_n, t)`. -/
theorem independencePolynomial_compl_antiregularGraph_succ (n : ℕ) :
    (antiregularGraph (n + 1))ᶜ.independencePolynomial =
      (1 + Polynomial.X) * (antiregularGraph n).independencePolynomial := by
  rw [(compl_antiregularGraph_succ_iso n).independencePolynomial_eq,
    independencePolynomial_disjointSum, independencePolynomial_of_unique]

/-- Evaluation at `-1` for connected antiregular graphs: `I(A_n, -1) = -1` for all `n ≥ 2`. -/
theorem independencePolynomial_eval_neg_one_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n).independencePolynomial.eval (-1) = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [independencePolynomial_antiregularGraph_add_two m]
  simp

/-- Evaluation at `-1` for disconnected antiregular graphs:
`I(\overline{A}_n, -1) = 0` for all `n ≥ 2`. -/
theorem independencePolynomial_eval_neg_one_compl_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (antiregularGraph n)ᶜ.independencePolynomial.eval (-1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [independencePolynomial_compl_antiregularGraph_succ m]
  simp

/-- Exact derivative value `I'(\overline{A}_n, -1) = -1` for all `n ≥ 3`. -/
theorem derivative_independencePolynomial_eval_neg_one_compl_antiregularGraph_eq {n : ℕ}
    (hn : 3 ≤ n) :
    (Polynomial.derivative (antiregularGraph n)ᶜ.independencePolynomial).eval (-1) = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  rw [independencePolynomial_compl_antiregularGraph_succ m, Polynomial.derivative_mul,
    Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add,
    one_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
    add_neg_cancel, zero_mul, add_zero]
  exact independencePolynomial_eval_neg_one_antiregularGraph (by omega)

/-- Nonvanishing derivative at `-1` for disconnected antiregular graphs:
`I'(\overline{A}_n, -1) ≠ 0` for all `n ≥ 3`. -/
theorem derivative_independencePolynomial_eval_neg_one_compl_antiregularGraph {n : ℕ}
    (hn : 3 ≤ n) :
    (Polynomial.derivative (antiregularGraph n)ᶜ.independencePolynomial).eval (-1) ≠ 0 := by
  rw [derivative_independencePolynomial_eval_neg_one_compl_antiregularGraph_eq hn]
  norm_num

end AntiregularLemma

/-! ### Main Degree Theorems for Antiregular Graphs -/

section AntiregularMain

/-- For `n ≥ 2`, `deg h_{R/I(A_n)}(t) = α(A_n)`. -/
theorem natDegree_hPoly_antiregularGraph {n : ℕ} (hn : 2 ≤ n) :
    (hPoly (antiregularGraph n)).natDegree = (antiregularGraph n).indepNum := by
  rw [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_eval_neg_one_antiregularGraph hn]
  norm_num

/-- For `n ≥ 3`, `deg h_{R/I(\overline{A}_n)}(t) = α(\overline{A}_n) - 1`. -/
theorem natDegree_hPoly_compl_antiregularGraph {n : ℕ} (hn : 3 ≤ n) :
    (hPoly (antiregularGraph n)ᶜ).natDegree = (antiregularGraph n)ᶜ.indepNum - 1 :=
  natDegree_hPoly_eq_indepNum_sub_one_anti (antiregularGraph n)ᶜ
    (independencePolynomial_eval_neg_one_compl_antiregularGraph (by omega))
    (derivative_independencePolynomial_eval_neg_one_compl_antiregularGraph hn)

/-- For any finite connected antiregular graph `G`, `deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_of_isAntiregular_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAntiregular) (hconn : G.Connected) :
    (hPoly G).natDegree = G.indepNum := by
  obtain ⟨e⟩ := hG.connected_iff_nonempty_iso_antiregularGraph.mp hconn
  rw [natDegree_hPoly_eq_indepNum_iff, iso_independencePolynomial_eval_neg_one e,
    independencePolynomial_eval_neg_one_antiregularGraph hG.two_le_card]
  norm_num

/-- For any finite disconnected antiregular graph `G` on `n ≥ 3` vertices,
`deg h_{R/I(G)}(t) = α(G) - 1`. -/
theorem natDegree_hPoly_of_isAntiregular_not_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAntiregular) (hnc : ¬ G.Connected)
    (hcard : 3 ≤ Fintype.card V) :
    (hPoly G).natDegree = G.indepNum - 1 := by
  obtain ⟨e⟩ := hG.not_connected_iff_nonempty_iso_compl_antiregularGraph.mp hnc
  refine natDegree_hPoly_eq_indepNum_sub_one_anti G ?_ ?_
  · rw [iso_independencePolynomial_eval_neg_one e]
    exact independencePolynomial_eval_neg_one_compl_antiregularGraph hG.two_le_card
  · rw [e.independencePolynomial_eq]
    exact derivative_independencePolynomial_eval_neg_one_compl_antiregularGraph hcard

end AntiregularMain

end Papers.arxiv_2602_12169
