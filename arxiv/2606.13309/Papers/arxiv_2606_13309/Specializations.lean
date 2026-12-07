module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Meiqin Wei, Gang Yang, "A
   complete solution to the biased Alon-Krivelevich-Spencer-Szabó criterion problem for the
   discrepancy game", arXiv:2606.13309, https://arxiv.org/abs/2606.13309. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13309.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FinCases

/-!
# Specializations: AKSS Fair Criterion and Beck's Uniform Biased Theorem

This module derives the symmetric Alon–Krivelevich–Spencer–Szabó (AKSS) discrepancy criterion and
Beck's uniform biased discrepancy theorem from the general biased discrepancy criterion and
full-game potential bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_13309.akss_fair_discrepancy_criterion`,
  `Papers.arxiv_2606_13309.akss_fair_discrepancy_criterion_wins`: fair alternating `(1 : 1)`
  discrepancy criterion on finite hypergraphs (`Hypergraph V`), recovered from
  `biased_discrepancy_criterion` using `R^+_{1,1}(t) = R^-_{1,1}(t) = \cosh t \le e^{t^2 / 2}`.
- `Papers.arxiv_2606_13309.akss_fair_discrepancy_criterion_indexed`,
  `Papers.arxiv_2606_13309.akss_fair_discrepancy_criterion_indexed_wins`: indexed edge-family
  formulation `Fin m → Finset V` allowing repeated hyperedges.
- `Papers.arxiv_2606_13309.akss_fair_discrepancy_sqrt_log`,
  `Papers.arxiv_2606_13309.akss_fair_discrepancy_sqrt_log_wins`: logarithmic-threshold
  corollary $b_e \ge \sqrt{2 |e| \log(2m)}$.
- `Papers.arxiv_2606_13309.beck_uniform_discrepancy_log_two_m`,
  `Papers.arxiv_2606_13309.beck_uniform_discrepancy_log_two_m_interval`: full-game uniform
  $(p:q)$ discrepancy bound with $\Lambda = \log(2m)$ proved for all $m \ge 0$ and $n \ge 1$
  without dummy vertices or divisibility assumptions on $|V|$.
- `Papers.arxiv_2606_13309.beck_uniform_discrepancy_of_two_le_p_eight_le_size`: literal
  $\log m$ uniform $(p:q)$ discrepancy bound proved for $p \ge 2$, $m \ge 8$, and $n \ge 1$ via
  the sharp quadratic coefficient $p(p+1)q^2 / (2(p+q))$.
- `Papers.arxiv_2606_13309.beck_uniform_one_edge_counterexample`: counterexample on `Fin 2`
  showing that the $\log m$ formula in the introduction statement of Beck's uniform theorem fails
  when $m = 1$ because $\log 1 = 0$ makes $\alpha = 0$.

## Source correspondence

- Section 1 (`biased.tex`, Theorem 1.1, lines 169–188, and Section 2 derivation, lines 307–324 and
  981–1023): `akss_fair_discrepancy_criterion`, `akss_fair_discrepancy_criterion_wins`,
  `akss_fair_discrepancy_criterion_indexed`, `akss_fair_discrepancy_criterion_indexed_wins`,
  `akss_fair_discrepancy_sqrt_log`, and `akss_fair_discrepancy_sqrt_log_wins`.
- Section 1 (`biased.tex`, Theorem 1.2, lines 196–232) and Section 2 derivation (`biased.tex`,
  lines 1027–1162): `beck_uniform_discrepancy_log_two_m`,
  `beck_uniform_discrepancy_log_two_m_interval` (following the Section 2 proof with
  $\Lambda = \log(2m)$ and $O_{p,q}$ dependence, extended to all finite boards without adding dummy
  vertices via `balancerGameWins_potential_le_one`),
  `beck_uniform_discrepancy_of_two_le_p_eight_le_size`, and
  `beck_uniform_one_edge_counterexample`.

## Formalization Notes

- In `biased.tex` (arXiv:2606.13309v2, Theorem 1.2, lines 196–232),
  the introduction states Beck's uniform theorem with $\log m$ (without assuming $m \ge 2$ or
  $n \ge 1$) and $O(\cdot)$ without the $p,q$ subscript, whereas the Section 2 derivation (lines
  1059 and 1154–1158) uses $\Lambda = \log(2m)$ and $O_{p,q}(\cdot)$. When $m = 1$, $\log m = 0$
  gives $\alpha = 0$, rendering the strict bound $\bigl||B \cap e| - \frac{p}{p+q}n\bigr| < 0$
  impossible (`beck_uniform_one_edge_counterexample`); similarly, when $n = 0$ and $m \ge 1$, the
  strict bound `< 0` fails. Moreover, when $p = 1$ and $m \ge 2$ is fixed with $n \to \infty$,
  replacing $\log(2m)$ by $\log m$ yields $2m e^{-\log m} = 2 > 1$, so the potential criterion does
  not supply $\log m$ in place of $\log(2m)$ (whereas for $p \ge 2$ and $m \ge 8$, the sharp
  quadratic coefficient does recover $\log m$).
-/

public section

open scoped Hypergraph

namespace Papers.arxiv_2606_13309

/-! ### Theorem 1.1: Alon–Krivelevich–Spencer–Szabó fair alternating criterion -/

section AKSS

private lemma akss_edge_term_le {V : Type*} {e : Finset V} (hePos : 0 < e.card) (b : ℝ) :
    Real.exp (-(b / (e.card : ℝ)) * b) * (rPlus 1 1 (b / (e.card : ℝ))) ^ e.card ≤
        Real.exp (-b ^ 2 / (2 * (e.card : ℝ))) ∧
      Real.exp (-(b / (e.card : ℝ)) * b) * (rMinus 1 1 (b / (e.card : ℝ))) ^ e.card ≤
        Real.exp (-b ^ 2 / (2 * (e.card : ℝ))) := by
  have heRPos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr hePos
  have heRNe : (e.card : ℝ) ≠ 0 := heRPos.ne'
  rw [rPlus_one_one, rMinus_one_one]
  have hCosh : Real.cosh (b / (e.card : ℝ)) ≤ Real.exp ((b / (e.card : ℝ)) ^ 2 / 2) :=
    Real.cosh_le_exp_half_sq (b / (e.card : ℝ))
  have hPow :
      (Real.cosh (b / (e.card : ℝ))) ^ e.card ≤
        (Real.exp ((b / (e.card : ℝ)) ^ 2 / 2)) ^ e.card :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hCosh e.card
  have hExpPow :
      (Real.exp ((b / (e.card : ℝ)) ^ 2 / 2)) ^ e.card =
        Real.exp (b ^ 2 / (2 * (e.card : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [heRNe]
  have hProd :
      Real.exp (-(b / (e.card : ℝ)) * b) * (Real.cosh (b / (e.card : ℝ))) ^ e.card ≤
        Real.exp (-b ^ 2 / (2 * (e.card : ℝ))) := by
    calc
      Real.exp (-(b / (e.card : ℝ)) * b) * (Real.cosh (b / (e.card : ℝ))) ^ e.card
          ≤ Real.exp (-(b / (e.card : ℝ)) * b) * Real.exp (b ^ 2 / (2 * (e.card : ℝ))) := by
            rw [← hExpPow]
            exact mul_le_mul_of_nonneg_left hPow (Real.exp_pos _).le
      _ = Real.exp (-(b / (e.card : ℝ)) * b + b ^ 2 / (2 * (e.card : ℝ))) := by
            rw [← Real.exp_add]
      _ = Real.exp (-b ^ 2 / (2 * (e.card : ℝ))) := by
            congr 1
            field_simp [heRNe]
            ring
  exact ⟨hProd, hProd⟩

/-- **AKSS fair discrepancy criterion** (complete-round `HypergraphBalancerComplete` formulation):
on a finite hypergraph `H` (`hV : V(H).Finite`) of even order, if nonnegative edge bounds
`b : Set V → ℝ` satisfy `∑ e, exp (-(b e)^2 / (2 |e|)) ≤ 1 / 2`, then Balancer has a strategy in
the fair `(1 : 1)`-game guaranteeing `||B ∩ e| - |U ∩ e|| ≤ b e` for every `e ∈ E(H)`. -/
theorem akss_fair_discrepancy_criterion {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) (hEven : Even H.order) (b : Set V → ℝ)
    (hb : ∀ e ∈ E(H), 0 ≤ b e)
    (hSum : ∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) ≤ 1 / 2) :
    HypergraphBalancerComplete 1 1 H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          |(((B : Set V) ∩ e).ncard : ℝ) - (((U : Set V) ∩ e).ncard : ℝ)| ≤ b e) := by
  have hne : H.HasNonemptyEdges := by
    rw [Hypergraph.hasNonemptyEdges_iff_empty_notMem]
    intro hEmpty
    have hMem : (∅ : Finset V) ∈ hyperedgeFinsets H hV := by
      simpa [mem_hyperedgeFinsets_iff] using hEmpty
    have hSingle :
        Real.exp (-(b ((∅ : Finset V) : Set V)) ^ 2 / (2 * ((∅ : Finset V).card : ℝ))) ≤
          ∑ f ∈ hyperedgeFinsets H hV, Real.exp (-(b f) ^ 2 / (2 * (f.card : ℝ))) :=
      Finset.single_le_sum
        (f := fun f : Finset V ↦ Real.exp (-(b f) ^ 2 / (2 * (f.card : ℝ))))
        (fun f _ ↦ (Real.exp_pos _).le) hMem
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, div_zero, Real.exp_zero] at hSingle
    linarith
  have hbPos : ∀ e ∈ E(H), 0 < b e := by
    intro e he
    by_contra hLe
    have hb0 : b e = 0 := le_antisymm (not_lt.mp hLe) (hb e he)
    let eFin := (H.finite_of_mem_edgeSet hV he).toFinset
    have heMem : eFin ∈ hyperedgeFinsets H hV := by
      rw [mem_hyperedgeFinsets_iff, Set.Finite.coe_toFinset]
      exact he
    have heCoe : (eFin : Set V) = e := Set.Finite.coe_toFinset _
    have hSingle :
        Real.exp (-(b (eFin : Set V)) ^ 2 / (2 * (eFin.card : ℝ))) ≤
          ∑ f ∈ hyperedgeFinsets H hV, Real.exp (-(b f) ^ 2 / (2 * (f.card : ℝ))) :=
      Finset.single_le_sum
        (f := fun f : Finset V ↦ Real.exp (-(b f) ^ 2 / (2 * (f.card : ℝ))))
        (fun f _ ↦ (Real.exp_pos _).le) heMem
    rw [heCoe, hb0] at hSingle
    norm_num at hSingle
    linarith
  let t : Set V → ℝ := fun e ↦ b e / (e.ncard : ℝ)
  have hts : ∀ e ∈ E(H), 0 < t e ∧ 0 < t e := by
    intro e he
    have heFinPos : 0 < (H.finite_of_mem_edgeSet hV he).toFinset.card :=
      card_pos_of_mem_hyperedgeFinsets (hV := hV) hne (by
        rw [mem_hyperedgeFinsets_iff, Set.Finite.coe_toFinset]
        exact he)
    have hNcardPos : 0 < e.ncard := by
      have hEq : e.ncard = (H.finite_of_mem_edgeSet hV he).toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      omega
    have htPos : 0 < t e := div_pos (hbPos e he) (Nat.cast_pos.mpr hNcardPos)
    exact ⟨htPos, htPos⟩
  have hTermLe :
      ∀ e ∈ hyperedgeFinsets H hV,
        Real.exp (-(t e) * b e) * (rPlus 1 1 (t e)) ^ e.card ≤
            Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) ∧
          Real.exp (-(t e) * b e) * (rMinus 1 1 (t e)) ^ e.card ≤
            Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) := by
    intro e he
    have hePos : 0 < e.card := card_pos_of_mem_hyperedgeFinsets (hV := hV) hne he
    have hNcard : (e : Set V).ncard = e.card := Set.ncard_coe_finset e
    have htEq : t e = b e / (e.card : ℝ) := by simp [t, hNcard]
    rw [htEq]
    exact akss_edge_term_le hePos (b e)
  have hSumPot :
      (∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(t e) * b e) * (rPlus 1 1 (t e)) ^ e.card) +
        (∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(t e) * b e) * (rMinus 1 1 (t e)) ^ e.card) ≤
          1 := by
    have h1 :
        ∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(t e) * b e) * (rPlus 1 1 (t e)) ^ e.card ≤
          ∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) :=
      Finset.sum_le_sum fun e he ↦ (hTermLe e he).1
    have h2 :
        ∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(t e) * b e) * (rMinus 1 1 (t e)) ^ e.card ≤
          ∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) :=
      Finset.sum_le_sum fun e he ↦ (hTermLe e he).2
    linarith
  have hdvd : (1 + 1) ∣ H.order := even_iff_two_dvd.mp hEven
  have hCrit := biased_discrepancy_criterion hV one_pos one_pos hdvd b b t t hts hSumPot
  refine HypergraphBalancerComplete.mono (fun B U ⟨hPart, hDisj, hBnd⟩ ↦ ?_) hCrit
  refine ⟨hPart, hDisj, fun e he ↦ ?_⟩
  obtain ⟨hLow, hHigh⟩ := hBnd e he
  simp only [Nat.cast_one, one_mul] at hLow hHigh
  exact abs_le.mpr ⟨hLow, hHigh⟩

/-- Full-game `HypergraphBalancerWins` formulation of `akss_fair_discrepancy_criterion` (equivalent
since `Even H.order` implies `(1 + 1) ∣ H.order`). -/
theorem akss_fair_discrepancy_criterion_wins {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) (hEven : Even H.order) (b : Set V → ℝ)
    (hb : ∀ e ∈ E(H), 0 ≤ b e)
    (hSum : ∑ e ∈ hyperedgeFinsets H hV, Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) ≤ 1 / 2) :
    HypergraphBalancerWins 1 1 H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          |(((B : Set V) ∩ e).ncard : ℝ) - (((U : Set V) ∩ e).ncard : ℝ)| ≤ b e) := by
  have hdvd : (1 + 1) ∣ H.order := even_iff_two_dvd.mp hEven
  exact (hypergraphBalancerComplete_iff_wins_of_dvd one_pos one_pos H hV hdvd _).mp
    (akss_fair_discrepancy_criterion hV hEven b hb hSum)

/-- **AKSS fair discrepancy criterion** (indexed edge-family `Fin m → Finset V` formulation,
allowing repeated hyperedges on a finite board of even size). -/
theorem akss_fair_discrepancy_criterion_indexed {V : Type*} [DecidableEq V] {board : Finset V}
    (hEven : Even board.card) {m : ℕ} (e : Fin m → Finset V)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hSum : ∑ i : Fin m, Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))) ≤ 1 / 2) :
    BalancerComplete 1 1 board
      (fun B U ↦ B ∪ U = board ∧ Disjoint B U ∧
        ∀ i : Fin m, |((B ∩ e i).card : ℝ) - ((U ∩ e i).card : ℝ)| ≤ b i) := by
  classical
  have heNonempty : ∀ i : Fin m, (e i).Nonempty := by
    intro i
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hSingle :
        Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))) ≤
          ∑ j : Fin m, Real.exp (-(b j) ^ 2 / (2 * ((e j).card : ℝ))) :=
      Finset.single_le_sum
        (f := fun j : Fin m ↦ Real.exp (-(b j) ^ 2 / (2 * ((e j).card : ℝ))))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    rw [hEmp] at hSingle
    norm_num at hSingle
    linarith
  let edges : Finset (Finset V) := Finset.univ.image e
  have hbPos : ∀ i : Fin m, 0 < b i := by
    intro i
    by_contra hLe
    have hbi0 : b i = 0 := le_antisymm (not_lt.mp hLe) (hb i)
    have hSingle :
        Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))) ≤
          ∑ j : Fin m, Real.exp (-(b j) ^ 2 / (2 * ((e j).card : ℝ))) :=
      Finset.single_le_sum
        (f := fun j : Fin m ↦ Real.exp (-(b j) ^ 2 / (2 * ((e j).card : ℝ))))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
    rw [hbi0] at hSingle
    norm_num at hSingle
    linarith
  let fiber : Finset V → Finset (Fin m) := fun f ↦ Finset.univ.filter (fun i ↦ e i = f)
  have hFiberNe : ∀ f ∈ edges, (fiber f).Nonempty := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  let bEdge : Finset V → ℝ := fun f ↦
    if hf : f ∈ edges then (fiber f).inf' (hFiberNe f hf) b else 1
  have hbEdgePos : ∀ f ∈ edges, 0 < bEdge f := by
    intro f hf
    have hbEq : bEdge f = (fiber f).inf' (hFiberNe f hf) b := by simp [bEdge, hf]
    rw [hbEq]
    exact (Finset.lt_inf'_iff (hFiberNe f hf)).mpr fun i _ ↦ hbPos i
  have hbEdgeLe : ∀ i : Fin m, bEdge (e i) ≤ b i := by
    intro i
    have hei : e i ∈ edges := Finset.mem_image_of_mem e (Finset.mem_univ i)
    have hbEq : bEdge (e i) = (fiber (e i)).inf' (hFiberNe (e i) hei) b := by simp [bEdge, hei]
    rw [hbEq]
    exact Finset.inf'_le (s := fiber (e i)) b (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  have hEdgePos : ∀ f ∈ edges, 0 < f.card := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.card_pos.mpr (heNonempty i)
  let t : Finset V → ℝ := fun f ↦ bEdge f / (f.card : ℝ)
  have hts : ∀ f ∈ edges, 0 < t f ∧ 0 < t f := by
    intro f hf
    have htPos : 0 < t f := div_pos (hbEdgePos f hf) (Nat.cast_pos.mpr (hEdgePos f hf))
    exact ⟨htPos, htPos⟩
  have hExpEdgeLe :
      ∀ f ∈ edges,
        Real.exp (-(bEdge f) ^ 2 / (2 * (f.card : ℝ))) ≤
          ∑ i ∈ fiber f, Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))) := by
    intro f hf
    obtain ⟨i₀, hi₀Mem, hi₀Min⟩ := Finset.exists_mem_eq_inf' (hFiberNe f hf) b
    have hei₀ : e i₀ = f := (Finset.mem_filter.mp hi₀Mem).2
    have hbEq : bEdge f = b i₀ := by simp [bEdge, hf, hi₀Min]
    rw [hbEq]
    calc
      Real.exp (-b i₀ ^ 2 / (2 * (f.card : ℝ)))
          = Real.exp (-b i₀ ^ 2 / (2 * ((e i₀).card : ℝ))) := by rw [hei₀]
      _ ≤ ∑ i ∈ fiber f, Real.exp (-b i ^ 2 / (2 * ((e i).card : ℝ))) :=
            Finset.single_le_sum
              (f := fun j : Fin m ↦ Real.exp (-(b j) ^ 2 / (2 * ((e j).card : ℝ))))
              (fun j _ ↦ (Real.exp_pos _).le) hi₀Mem
  have hSumExpEdge :
      ∑ f ∈ edges, Real.exp (-(bEdge f) ^ 2 / (2 * (f.card : ℝ))) ≤ 1 / 2 := by
    calc
      ∑ f ∈ edges, Real.exp (-(bEdge f) ^ 2 / (2 * (f.card : ℝ)))
          ≤ ∑ f ∈ edges, ∑ i ∈ fiber f, Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))) :=
            Finset.sum_le_sum hExpEdgeLe
      _ = ∑ i : Fin m, Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))) := by
            exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := edges) (g := e)
              (fun i _ ↦ Finset.mem_image_of_mem e (Finset.mem_univ i))
              (fun i ↦ Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))))
      _ ≤ 1 / 2 := hSum
  have hInit : totalPotential 1 1 edges bEdge bEdge t t ∅ ∅ ≤ 1 := by
    rw [totalPotential_empty_claims]
    have h1 :
        ∑ f ∈ edges, Real.exp (-(t f) * bEdge f) * (rPlus 1 1 (t f)) ^ f.card ≤
          ∑ f ∈ edges, Real.exp (-(bEdge f) ^ 2 / (2 * (f.card : ℝ))) := by
      refine Finset.sum_le_sum fun f hf ↦ ?_
      exact (akss_edge_term_le (hEdgePos f hf) (bEdge f)).1
    have h2 :
        ∑ f ∈ edges, Real.exp (-(t f) * bEdge f) * (rMinus 1 1 (t f)) ^ f.card ≤
          ∑ f ∈ edges, Real.exp (-(bEdge f) ^ 2 / (2 * (f.card : ℝ))) := by
      refine Finset.sum_le_sum fun f hf ↦ ?_
      exact (akss_edge_term_le (hEdgePos f hf) (bEdge f)).2
    linarith
  have hdvd : (1 + 1) ∣ board.card := even_iff_two_dvd.mp hEven
  have hComp := balancerComplete_potential_le_one one_pos one_pos (board := board) hts hInit
  refine BalancerComplete.mono_partition hdvd (fun B U hPart hDisj hWin ↦ ?_) hComp
  refine ⟨hPart, hDisj, fun i ↦ ?_⟩
  have hei : e i ∈ edges := Finset.mem_image_of_mem e (Finset.mem_univ i)
  obtain ⟨hLow, hHigh⟩ := hWin.2.2.2.2 (e i) hei
  have hAbs : |(edgeDiscrepancy 1 1 B U (e i) : ℝ)| ≤ bEdge (e i) := abs_le.mpr ⟨hLow, hHigh⟩
  have hCast :
      (edgeDiscrepancy 1 1 B U (e i) : ℝ) =
        ((B ∩ e i).card : ℝ) - ((U ∩ e i).card : ℝ) := by
    rw [edgeDiscrepancy_one_one]
    push_cast
    rfl
  rw [← hCast]
  exact hAbs.trans (hbEdgeLe i)

/-- Full-game `BalancerGameWins` formulation of `akss_fair_discrepancy_criterion_indexed`. -/
theorem akss_fair_discrepancy_criterion_indexed_wins {V : Type*} [DecidableEq V]
    {board : Finset V} (hEven : Even board.card) {m : ℕ} (e : Fin m → Finset V)
    (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hSum : ∑ i : Fin m, Real.exp (-(b i) ^ 2 / (2 * ((e i).card : ℝ))) ≤ 1 / 2) :
    BalancerGameWins 1 1 board
      (fun B U ↦ B ∪ U = board ∧ Disjoint B U ∧
        ∀ i : Fin m, |((B ∩ e i).card : ℝ) - ((U ∩ e i).card : ℝ)| ≤ b i) := by
  have hdvd : (1 + 1) ∣ board.card := even_iff_two_dvd.mp hEven
  exact (balancerComplete_iff_balancerGameWins_of_dvd one_pos one_pos hdvd _).mp
    (akss_fair_discrepancy_criterion_indexed hEven e b hb hSum)

/-- Logarithmic corollary of AKSS: on a finite hypergraph `H` of even order, if
`√(2 * |e| * log (2 * |E(H)|)) ≤ b e` for every `e ∈ E(H)`, then Balancer guarantees
`||B ∩ e| - |U ∩ e|| ≤ b e` for every `e ∈ E(H)` in `HypergraphBalancerComplete`. -/
theorem akss_fair_discrepancy_sqrt_log {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) (hEven : Even H.order) (b : Set V → ℝ)
    (hb : ∀ e ∈ E(H), Real.sqrt (2 * (e.ncard : ℝ) * Real.log (2 * (H.size : ℝ))) ≤ b e) :
    HypergraphBalancerComplete 1 1 H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          |(((B : Set V) ∩ e).ncard : ℝ) - (((U : Set V) ∩ e).ncard : ℝ)| ≤ b e) := by
  have hbNonneg : ∀ e ∈ E(H), 0 ≤ b e := fun e he ↦ (Real.sqrt_nonneg _).trans (hb e he)
  have hdvd : (1 + 1) ∣ H.order := even_iff_two_dvd.mp hEven
  let edges' : Finset (Finset V) := (hyperedgeFinsets H hV).filter Finset.Nonempty
  by_cases hEmpty : edges' = ∅
  · have hdvdBoard : (1 + 1) ∣ hV.toFinset.card := by
      simpa [card_vertexFinset_eq_order] using hdvd
    have hComp :=
      balancerComplete_potential_le_one one_pos one_pos (board := hV.toFinset)
        (edges := (∅ : Finset (Finset V))) (LPlus := fun _ ↦ 0) (LMinus := fun _ ↦ 0)
        (t := fun _ ↦ 1) (s := fun _ ↦ 1) (fun _ h ↦ by simp at h)
        (by simp)
    rw [hypergraphBalancerComplete_iff]
    refine BalancerComplete.mono_partition hdvdBoard (fun B U hPart hDisj _ ↦
      ⟨hPart, hDisj, fun e he ↦ ?_⟩) hComp
    have heFin : (H.finite_of_mem_edgeSet hV he).toFinset ∈ hyperedgeFinsets H hV := by
      rw [mem_hyperedgeFinsets_iff, Set.Finite.coe_toFinset]
      exact he
    have heNotNe : ¬ (H.finite_of_mem_edgeSet hV he).toFinset.Nonempty := by
      intro hNe
      have hMem : (H.finite_of_mem_edgeSet hV he).toFinset ∈ edges' :=
        Finset.mem_filter.mpr ⟨heFin, hNe⟩
      simp [hEmpty] at hMem
    have heSetEmp : e = ∅ := by
      have hFinEmp : (H.finite_of_mem_edgeSet hV he).toFinset = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp heNotNe
      have hCoe := Set.Finite.coe_toFinset (H.finite_of_mem_edgeSet hV he)
      rw [hFinEmp] at hCoe
      simpa using hCoe.symm
    subst heSetEmp
    simpa using hbNonneg ∅ he
  · let H' : Hypergraph V := H.spanningSub {e ∈ E(H) | e.Nonempty}
    have hV' : V(H').Finite := hV
    have hEven' : Even H'.order := by simpa [H', Hypergraph.order_def] using hEven
    have hEdges'Eq : hyperedgeFinsets H' hV' = edges' := by
      ext f
      rw [mem_hyperedgeFinsets_iff]
      simp [H', edges']
    have hEdgesNe : edges'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hSize'Pos : 0 < H'.size := by
      rw [← card_hyperedgeFinsets H' hV', hEdges'Eq]
      exact Finset.card_pos.mpr hEdgesNe
    have hSize'Le : H'.size ≤ H.size := by
      rw [← card_hyperedgeFinsets H' hV', hEdges'Eq, ← card_hyperedgeFinsets H hV]
      exact Finset.card_filter_le _ _
    have hSize'RPos : (0 : ℝ) < (H'.size : ℝ) := Nat.cast_pos.mpr hSize'Pos
    have hTwoSize'Ge : (2 : ℝ) ≤ 2 * (H'.size : ℝ) := by
      have h1 : (1 : ℝ) ≤ (H'.size : ℝ) := Nat.one_le_cast.mpr hSize'Pos
      linarith
    have hLog'Le : Real.log (2 * (H'.size : ℝ)) ≤ Real.log (2 * (H.size : ℝ)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hTermLe :
        ∀ e ∈ hyperedgeFinsets H' hV',
          Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) ≤ 1 / (2 * (H'.size : ℝ)) := by
      intro e he
      have heSet' : (e : Set V) ∈ E(H') := mem_hyperedgeFinsets_iff.mp he
      have heSet : (e : Set V) ∈ E(H) := heSet'.2
      have heNe : (e : Set V).Nonempty := heSet'.1.2
      have hePos : 0 < e.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp heNe)
      have heRPos : (0 : ℝ) < (e.card : ℝ) := Nat.cast_pos.mpr hePos
      have hNcard : (e : Set V).ncard = e.card := Set.ncard_coe_finset e
      have hRadNonneg : 0 ≤ 2 * (e.card : ℝ) * Real.log (2 * (H'.size : ℝ)) := by
        have hLogNonneg : 0 ≤ Real.log (2 * (H'.size : ℝ)) := Real.log_nonneg (by linarith)
        positivity
      have hSqrtLe :
          Real.sqrt (2 * (e.card : ℝ) * Real.log (2 * (H'.size : ℝ))) ≤ b e := by
        calc
          Real.sqrt (2 * (e.card : ℝ) * Real.log (2 * (H'.size : ℝ)))
              ≤ Real.sqrt (2 * (e.card : ℝ) * Real.log (2 * (H.size : ℝ))) := by
                apply Real.sqrt_le_sqrt
                gcongr
          _ ≤ b e := by simpa [hNcard] using hb e heSet
      have hSq : 2 * (e.card : ℝ) * Real.log (2 * (H'.size : ℝ)) ≤ (b e) ^ 2 := by
        have hPow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrtLe 2
        rwa [Real.sq_sqrt hRadNonneg] at hPow
      have hExpArg :
          -(b e) ^ 2 / (2 * (e.card : ℝ)) ≤ -Real.log (2 * (H'.size : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc
        Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ)))
            ≤ Real.exp (-Real.log (2 * (H'.size : ℝ))) := Real.exp_le_exp.mpr hExpArg
        _ = 1 / (2 * (H'.size : ℝ)) := by
              rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hSum :
        ∑ e ∈ hyperedgeFinsets H' hV', Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ))) ≤ 1 / 2 := by
      calc
        ∑ e ∈ hyperedgeFinsets H' hV', Real.exp (-(b e) ^ 2 / (2 * (e.card : ℝ)))
            ≤ ∑ _e ∈ hyperedgeFinsets H' hV', (1 / (2 * (H'.size : ℝ))) :=
              Finset.sum_le_sum hTermLe
        _ = ((hyperedgeFinsets H' hV').card : ℝ) * (1 / (2 * (H'.size : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = (H'.size : ℝ) * (1 / (2 * (H'.size : ℝ))) := by rw [card_hyperedgeFinsets]
        _ = 1 / 2 := by field_simp [hSize'RPos.ne']
    have hb' : ∀ e ∈ E(H'), 0 ≤ b e := fun e he ↦ hbNonneg e he.2
    have hCrit' := akss_fair_discrepancy_criterion hV' hEven' b hb' hSum
    rw [hypergraphBalancerComplete_iff] at hCrit' ⊢
    refine BalancerComplete.mono (fun B U ⟨hPart, hDisj, hBnd⟩ ↦
      ⟨hPart, hDisj, fun e he ↦ ?_⟩) hCrit'
    by_cases heNe : e.Nonempty
    · exact hBnd e ⟨⟨he, heNe⟩, he⟩
    · rw [Set.not_nonempty_iff_eq_empty] at heNe
      subst heNe
      simpa using hbNonneg ∅ he

/-- Full-game `HypergraphBalancerWins` formulation of `akss_fair_discrepancy_sqrt_log`. -/
theorem akss_fair_discrepancy_sqrt_log_wins {V : Type*} [DecidableEq V] {H : Hypergraph V}
    (hV : V(H).Finite) (hEven : Even H.order) (b : Set V → ℝ)
    (hb : ∀ e ∈ E(H), Real.sqrt (2 * (e.ncard : ℝ) * Real.log (2 * (H.size : ℝ))) ≤ b e) :
    HypergraphBalancerWins 1 1 H hV
      (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
        ∀ e ∈ E(H),
          |(((B : Set V) ∩ e).ncard : ℝ) - (((U : Set V) ∩ e).ncard : ℝ)| ≤ b e) := by
  have hdvd : (1 + 1) ∣ H.order := even_iff_two_dvd.mp hEven
  exact (hypergraphBalancerComplete_iff_wins_of_dvd one_pos one_pos H hV hdvd _).mp
    (akss_fair_discrepancy_sqrt_log hV hEven b hb)

end AKSS

/-! ### Theorem 1.2: Beck's uniform biased discrepancy theorem and counterexample -/

section BeckUniform

private lemma abs_card_sub_share_lt_of_le_uniform {V : Type*} [DecidableEq V] {p q n : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : 1 ≤ n) {B e : Finset V} (heCard : e.card = n) :
    |((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + q) * (n : ℝ)| < (n : ℝ) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : (0 : ℝ) ≤ ((B ∩ e).card : ℝ) := Nat.cast_nonneg _
  have hLe : ((B ∩ e).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans heCard.le
  have hFracPos : 0 < (p : ℝ) / ((p : ℝ) + q) := div_pos hpPos hpqPos
  have hFracLtOne : (p : ℝ) / ((p : ℝ) + q) < 1 := by
    rw [div_lt_one hpqPos]
    linarith
  have hLow : -(n : ℝ) < ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + q) * (n : ℝ) := by
    have hMul : (p : ℝ) / ((p : ℝ) + q) * (n : ℝ) < 1 * (n : ℝ) :=
      mul_lt_mul_of_pos_right hFracLtOne hnPos
    linarith
  have hHigh : ((B ∩ e).card : ℝ) - (p : ℝ) / ((p : ℝ) + q) * (n : ℝ) < (n : ℝ) := by
    have hMul : 0 < (p : ℝ) / ((p : ℝ) + q) * (n : ℝ) := mul_pos hFracPos hnPos
    linarith
  exact abs_lt.mpr ⟨hLow, hHigh⟩

private lemma beck_uniform_trivial_partition {V : Type*} [DecidableEq V] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (board : Finset V) :
    BalancerGameWins p q board (fun B U ↦ B ∪ U = board ∧ Disjoint B U) := by
  refine BalancerGameWins.mono_partition (P := fun _ _ ↦ True)
    (fun _ _ hPart hDisj _ ↦ ⟨hPart, hDisj⟩) ?_
  refine BalancerGameWins.of_invariant hp hq (Inv := fun _ _ ↦ True) trivial
    (fun B U _ _ _ hAvail _ ↦ ?_) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    (fun B U _ _ _ hGt _ _ ↦ ?_)
  · obtain ⟨S, hSSub, hSCard⟩ :=
      Finset.exists_subset_card_eq (s := board \ (B ∪ U)) (by omega : p ≤ _)
    exact ⟨S, hSSub, hSCard, fun _ _ _ ↦ trivial⟩
  · obtain ⟨S, hSSub, hSCard⟩ :=
      Finset.exists_subset_card_eq (s := board \ (B ∪ U)) hGt.le
    exact ⟨S, hSSub, hSCard, trivial⟩

private lemma beck_uniform_sqrt_rel {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    let b := ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + q)
    (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n)) =
        Real.sqrt b * Real.sqrt (Λ / (n : ℝ)) ∧
      Real.sqrt b * Real.sqrt (Λ / (n : ℝ)) * (n : ℝ) = Real.sqrt (b * (n : ℝ) * Λ) ∧
      2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ)) = 2 * Real.sqrt b * Λ := by
  intro b
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbPos : 0 < b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hEq :
        b * (Λ / (n : ℝ)) =
          ((p : ℝ) * (q : ℝ)) ^ 2 * (Λ / (((p : ℝ) + q) * (n : ℝ))) := by
      dsimp only [b]
      field_simp [hpqPos.ne', hnPos.ne']
    rw [← Real.sqrt_mul hbPos.le, hEq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hpPos.le hqPos.le)]
  · have hSq : (n : ℝ) ^ 2 * (Λ / (n : ℝ)) = (n : ℝ) * Λ := by
      field_simp [hnPos.ne']
    calc
      Real.sqrt b * Real.sqrt (Λ / (n : ℝ)) * (n : ℝ)
          = Real.sqrt b * (Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (Λ / (n : ℝ))) := by
            rw [Real.sqrt_sq hnPos.le]; ring
      _ = Real.sqrt b * Real.sqrt ((n : ℝ) * Λ) := by
            rw [← Real.sqrt_mul (sq_nonneg _), hSq]
      _ = Real.sqrt (b * ((n : ℝ) * Λ)) := by
            rw [← Real.sqrt_mul hbPos.le]
      _ = Real.sqrt (b * (n : ℝ) * Λ) := by ring_nf
  · have hEq : b * (n : ℝ) * Λ * (Λ / (n : ℝ)) = b * Λ ^ 2 := by
      field_simp [hnPos.ne']
    calc
      2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ))
          = 2 * (Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ))) := by ring
      _ = 2 * Real.sqrt (b * (n : ℝ) * Λ * (Λ / (n : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = 2 * Real.sqrt (b * Λ ^ 2) := by rw [hEq]
      _ = 2 * (Real.sqrt b * Real.sqrt (Λ ^ 2)) := by
            rw [Real.sqrt_mul hbPos.le]
      _ = 2 * Real.sqrt b * Λ := by
            rw [Real.sqrt_sq hΛ.le]; ring

private lemma beck_uniform_case_large_bound {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {b ε₀ C₁ Λ L₁ : ℝ} (hbPos : 0 < b) (hε₀Pos : 0 < ε₀) (hΛPos : 0 < Λ)
    (hC₁ : ((p : ℝ) + q) / (2 * Real.sqrt b * ε₀ ^ 2) + 1 ≤ C₁)
    (hLt : ε₀ < Real.sqrt (Λ / (n : ℝ)))
    (hL₁ : L₁ = 2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ))))
    (hDiff : 2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ)) = 2 * Real.sqrt b * Λ) :
    (n : ℝ) < L₁ / ((p : ℝ) + q) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSqrtBPos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbPos
  have hC₁Pos : 0 < C₁ := by
    have hPos : 0 < ((p : ℝ) + q) / (2 * Real.sqrt b * ε₀ ^ 2) + 1 := by positivity
    exact hPos.trans_le hC₁
  have hU2 : ε₀ ^ 2 < (Real.sqrt (Λ / (n : ℝ))) ^ 2 :=
    sq_lt_sq' (by linarith) hLt
  have huSq : (Real.sqrt (Λ / (n : ℝ))) ^ 2 = Λ / (n : ℝ) :=
    Real.sq_sqrt (div_pos hΛPos hnPos).le
  have hΛGt : ε₀ ^ 2 * (n : ℝ) < Λ := by
    rw [huSq] at hU2
    exact (lt_div_iff₀ hnPos).mp hU2
  have hC₁Gt : ((p : ℝ) + q) / (2 * Real.sqrt b * ε₀ ^ 2) < C₁ := by linarith
  have h1 : (p : ℝ) + q < C₁ * (2 * Real.sqrt b * ε₀ ^ 2) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt b * ε₀ ^ 2)).mp hC₁Gt
  have h2 : (n : ℝ) * ((p : ℝ) + q) < 2 * Real.sqrt b * C₁ * Λ := by
    have hA : (n : ℝ) * ((p : ℝ) + q) < (n : ℝ) * (C₁ * (2 * Real.sqrt b * ε₀ ^ 2)) :=
      mul_lt_mul_of_pos_left h1 hnPos
    have hB : 2 * Real.sqrt b * C₁ * (ε₀ ^ 2 * (n : ℝ)) < 2 * Real.sqrt b * C₁ * Λ :=
      mul_lt_mul_of_pos_left hΛGt (by positivity)
    linarith
  have h3 : 2 * Real.sqrt b * C₁ * Λ < L₁ := by
    rw [hL₁]
    have hPosTerm : 0 < 2 * Real.sqrt (b * (n : ℝ) * Λ) := by positivity
    have hEq :
        2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ))) =
          2 * Real.sqrt (b * (n : ℝ) * Λ) +
            C₁ * (2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ))) := by
      ring
    rw [hEq, hDiff]
    linarith
  exact (lt_div_iff₀ hpqPos).mpr (h2.trans h3)

private lemma beck_uniform_small_u_exp_bounds {p q n : ℕ} (hn : 1 ≤ n)
    {b M τ C₀ ε₀ Λ : ℝ}
    (hbPos : 0 < b) (hMPos : 0 < M) (hΛPos : 0 < Λ)
    (hC₀Pos : 0 < C₀) (hC₀Ge : 4 * M / (b * Real.sqrt b) ≤ C₀)
    (hε₀1 : ε₀ ≤ 1 / C₀) (hε₀2 : ε₀ ≤ τ * Real.sqrt b / 2)
    (huLe : Real.sqrt (Λ / (n : ℝ)) ≤ ε₀)
    (hCubic : ∀ x ∈ Set.Icc 0 τ,
      Real.log (rPlus p q x) ≤ b * x ^ 2 + M * x ^ 3 ∧
        Real.log (rMinus p q x) ≤ b * x ^ 2 + M * x ^ 3) :
    let u := Real.sqrt (Λ / (n : ℝ))
    let L₀ := 2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₀ * u)
    let t := L₀ / (2 * b * (n : ℝ))
    0 < t ∧
      Real.exp (-t * L₀) * (rPlus p q t) ^ n ≤ Real.exp (-Λ) ∧
      Real.exp (-t * L₀) * (rMinus p q t) ^ n ≤ Real.exp (-Λ) := by
  intro u L₀ t
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSqrtBPos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbPos
  have huPos : 0 < u := Real.sqrt_pos.mpr (div_pos hΛPos hnPos)
  have hL₀Pos : 0 < L₀ := by positivity
  have htPos : 0 < t := by positivity
  have hC₀uLe : C₀ * u ≤ 1 := by
    have huLe1 : u ≤ 1 / C₀ := huLe.trans hε₀1
    have hMul := mul_le_mul_of_nonneg_left huLe1 hC₀Pos.le
    rwa [mul_one_div_cancel hC₀Pos.ne'] at hMul
  have htEqU : t = u / Real.sqrt b * (1 + C₀ * u) := by
    have hSqrt : Real.sqrt (b * (n : ℝ) * Λ) / (b * (n : ℝ)) = u / Real.sqrt b := by
      have hEq1 : b * (n : ℝ) * Λ = b * ((n : ℝ) ^ 2 * (Λ / (n : ℝ))) := by
        field_simp [hnPos.ne']
      rw [hEq1, Real.sqrt_mul hbPos.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnPos.le]
      have hDiv : Real.sqrt b / b = 1 / Real.sqrt b := by
        rw [div_eq_div_iff hbPos.ne' hSqrtBPos.ne', one_mul, Real.mul_self_sqrt hbPos.le]
      calc
        Real.sqrt b * ((n : ℝ) * u) / (b * (n : ℝ))
            = (Real.sqrt b / b) * u := by field_simp [hbPos.ne', hnPos.ne']
        _ = (1 / Real.sqrt b) * u := by rw [hDiv]
        _ = u / Real.sqrt b := by ring
    calc
      t = (Real.sqrt (b * (n : ℝ) * Λ) / (b * (n : ℝ))) * (1 + C₀ * u) := by
            dsimp only [t, L₀]
            ring
      _ = u / Real.sqrt b * (1 + C₀ * u) := by rw [hSqrt]
  have htLeTau : t ≤ τ := by
    have huLe2 : u ≤ τ * Real.sqrt b / 2 := huLe.trans hε₀2
    have h1 : 1 + C₀ * u ≤ 2 := by linarith
    calc
      t = u / Real.sqrt b * (1 + C₀ * u) := htEqU
      _ ≤ u / Real.sqrt b * 2 := by gcongr
      _ ≤ (τ * Real.sqrt b / 2) / Real.sqrt b * 2 := by gcongr
      _ = τ := by field_simp [hSqrtBPos.ne']
  obtain ⟨hLogPlus, hLogMinus⟩ := hCubic t ⟨htPos.le, htLeTau⟩
  have huSq : u ^ 2 = Λ / (n : ℝ) := Real.sq_sqrt (div_pos hΛPos hnPos).le
  have hCubicDom : (n : ℝ) * (M * t ^ 3) ≤ 2 * C₀ * Λ * u := by
    have hCube : (1 + C₀ * u) ^ 3 ≤ 8 := by
      have h1 : 1 + C₀ * u ≤ 2 := by linarith
      have hPow := pow_le_pow_left₀ (by positivity) h1 3
      norm_num at hPow
      exact hPow
    have h8M : 8 * M / (b * Real.sqrt b) ≤ 2 * C₀ := by
      calc
        8 * M / (b * Real.sqrt b) = 2 * (4 * M / (b * Real.sqrt b)) := by ring
        _ ≤ 2 * C₀ := by linarith
    have hT3 : t ^ 3 = (u ^ 3 / (b * Real.sqrt b)) * (1 + C₀ * u) ^ 3 := by
      rw [htEqU, mul_pow, div_pow]
      have hSqrt3 : Real.sqrt b ^ 3 = b * Real.sqrt b := by
        calc
          Real.sqrt b ^ 3 = (Real.sqrt b ^ 2) * Real.sqrt b := by ring
          _ = b * Real.sqrt b := by rw [Real.sq_sqrt hbPos.le]
      rw [hSqrt3]
    have hnU3 : (n : ℝ) * u ^ 3 = Λ * u := by
      have hNu2 : (n : ℝ) * u ^ 2 = Λ := by
        rw [huSq]
        field_simp [hnPos.ne']
      calc
        (n : ℝ) * u ^ 3 = ((n : ℝ) * u ^ 2) * u := by ring
        _ = Λ * u := by rw [hNu2]
    calc
      (n : ℝ) * (M * t ^ 3)
          = M / (b * Real.sqrt b) * ((n : ℝ) * u ^ 3) * (1 + C₀ * u) ^ 3 := by
            rw [hT3]
            ring
      _ = M / (b * Real.sqrt b) * (Λ * u) * (1 + C₀ * u) ^ 3 := by rw [hnU3]
      _ ≤ M / (b * Real.sqrt b) * (Λ * u) * 8 := by gcongr
      _ = (8 * M / (b * Real.sqrt b)) * (Λ * u) := by ring
      _ ≤ (2 * C₀) * (Λ * u) := by gcongr
      _ = 2 * C₀ * Λ * u := by ring
  have hMainExp : -t * L₀ + (n : ℝ) * (b * t ^ 2 + M * t ^ 3) ≤ -Λ := by
    have hQuad : -t * L₀ + (n : ℝ) * (b * t ^ 2) = -(L₀ ^ 2 / (4 * b * (n : ℝ))) := by
      dsimp only [t]
      field_simp [hbPos.ne', hnPos.ne']
      ring
    have hL₀Sq : L₀ ^ 2 / (4 * b * (n : ℝ)) = Λ * (1 + C₀ * u) ^ 2 := by
      have hSq : L₀ ^ 2 = 4 * (b * (n : ℝ) * Λ) * (1 + C₀ * u) ^ 2 := by
        dsimp only [L₀]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [hSq]
      field_simp [hbPos.ne', hnPos.ne']
    have hGe : Λ + 2 * C₀ * Λ * u ≤ Λ * (1 + C₀ * u) ^ 2 := by
      have hC₀uSq : 0 ≤ Λ * (C₀ * u) ^ 2 := by positivity
      linarith
    calc
      -t * L₀ + (n : ℝ) * (b * t ^ 2 + M * t ^ 3)
          = (-t * L₀ + (n : ℝ) * (b * t ^ 2)) + (n : ℝ) * (M * t ^ 3) := by ring
      _ = -(Λ * (1 + C₀ * u) ^ 2) + (n : ℝ) * (M * t ^ 3) := by
            rw [hQuad, hL₀Sq]
      _ ≤ -(Λ + 2 * C₀ * Λ * u) + 2 * C₀ * Λ * u := by
            linarith [hGe, hCubicDom]
      _ = -Λ := by ring
  refine ⟨htPos, ?_, ?_⟩
  · rw [← Real.exp_log (rPlus_pos p q t), ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have hMul := mul_le_mul_of_nonneg_left hLogPlus hnPos.le
      linarith)
  · rw [← Real.exp_log (rMinus_pos p q t), ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have hMul := mul_le_mul_of_nonneg_left hLogMinus hnPos.le
      linarith)

private lemma beck_uniform_small_u_slack {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {b C₀ C₁ Λ L₀ L₁ : ℝ} (hbPos : 0 < b) (hΛGe : Real.log 2 ≤ Λ)
    (hC₁ : C₀ + ((p : ℝ) + q) ^ 2 / (2 * Real.sqrt b * Real.log 2) + 1 ≤ C₁)
    (hL₀ : L₀ = 2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₀ * Real.sqrt (Λ / (n : ℝ))))
    (hL₁ : L₁ = 2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ))))
    (hDiff : 2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ)) = 2 * Real.sqrt b * Λ) :
    L₀ / ((p : ℝ) + q) + ((p : ℝ) + q - 1) < L₁ / ((p : ℝ) + q) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  have hSqrtBPos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbPos
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₁Sub : ((p : ℝ) + q) ^ 2 / (2 * Real.sqrt b * Real.log 2) < C₁ - C₀ := by linarith
  have hMulLog : ((p : ℝ) + q) ^ 2 < (C₁ - C₀) * (2 * Real.sqrt b * Real.log 2) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt b * Real.log 2)).mp hC₁Sub
  have hMulΛ :
      (C₁ - C₀) * (2 * Real.sqrt b * Real.log 2) ≤ 2 * Real.sqrt b * Λ * (C₁ - C₀) := by
    have hNonneg : 0 ≤ C₁ - C₀ := by
      have : 0 < ((p : ℝ) + q) ^ 2 / (2 * Real.sqrt b * Real.log 2) := by positivity
      linarith
    calc
      (C₁ - C₀) * (2 * Real.sqrt b * Real.log 2)
          = 2 * Real.sqrt b * Real.log 2 * (C₁ - C₀) := by ring
      _ ≤ 2 * Real.sqrt b * Λ * (C₁ - C₀) := by gcongr
  have hSlack : ((p : ℝ) + q) * ((p : ℝ) + q - 1) < L₁ - L₀ := by
    have hEqDiff : L₁ - L₀ = 2 * Real.sqrt b * Λ * (C₁ - C₀) := by
      rw [hL₁, hL₀]
      calc
        2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ))) -
            2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₀ * Real.sqrt (Λ / (n : ℝ)))
            = (C₁ - C₀) * (2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ))) := by ring
        _ = 2 * Real.sqrt b * Λ * (C₁ - C₀) := by rw [hDiff]; ring
    rw [hEqDiff]
    have hPqLt : ((p : ℝ) + q) * ((p : ℝ) + q - 1) < ((p : ℝ) + q) ^ 2 := by nlinarith
    exact hPqLt.trans (hMulLog.trans_le hMulΛ)
  have hDiv := (div_lt_div_iff_of_pos_right hpqPos).mpr
    (by linarith : L₀ + ((p : ℝ) + q) * ((p : ℝ) + q - 1) < L₁)
  have hLhs :
      (L₀ + ((p : ℝ) + q) * ((p : ℝ) + q - 1)) / ((p : ℝ) + q) =
        L₀ / ((p : ℝ) + q) + ((p : ℝ) + q - 1) := by
    field_simp [hpqPos.ne']
  rwa [hLhs] at hDiv

private lemma beck_uniform_potential_core_of_cubic {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {b M τ : ℝ} (hbPos : 0 < b) (hMPos : 0 < M) (hτPos : 0 < τ)
    (hCubic : ∀ x ∈ Set.Icc 0 τ,
      Real.log (rPlus p q x) ≤ b * x ^ 2 + M * x ^ 3 ∧
        Real.log (rMinus p q x) ≤ b * x ^ 2 + M * x ^ 3) :
    ∃ C₁ > 0, ∀ {V : Type*} [DecidableEq V] {H : Hypergraph V} (hV : V(H).Finite) {n : ℕ},
      1 ≤ n → H.IsUniform n → 1 ≤ H.size →
      ∀ {Λ : ℝ}, Real.log 2 ≤ Λ →
        (H.size : ℝ) * Real.exp (-Λ) ≤ 1 / 2 →
        let L₁ := 2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ)))
        HypergraphBalancerWins p q H hV
          (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
            ∀ e ∈ E(H),
              |(((B : Set V) ∩ e).ncard : ℝ) - (p : ℝ) / ((p : ℝ) + q) * (n : ℝ)| <
                L₁ / ((p : ℝ) + q)) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  have hSqrtBPos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbPos
  set C₀ : ℝ := max 1 (4 * M / (b * Real.sqrt b))
  have hC₀Pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε₀ : ℝ := min (1 / C₀) (τ * Real.sqrt b / 2)
  have hε₀Pos : 0 < ε₀ := lt_min (div_pos zero_lt_one hC₀Pos) (by positivity)
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ : ℝ :=
    max (C₀ + ((p : ℝ) + q) ^ 2 / (2 * Real.sqrt b * Real.log 2) + 1)
      (((p : ℝ) + q) / (2 * Real.sqrt b * ε₀ ^ 2) + 1)
  have hC₁Pos : 0 < C₁ := by
    have h0 : 0 < C₀ + ((p : ℝ) + q) ^ 2 / (2 * Real.sqrt b * Real.log 2) + 1 := by positivity
    exact lt_of_lt_of_le h0 (le_max_left _ _)
  refine ⟨C₁, hC₁Pos, ?_⟩
  intro V _ H hV n hn hu hSize Λ hΛGe hExpLe L₁
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΛPos : 0 < Λ := lt_of_lt_of_le hLog2Pos hΛGe
  have hDiffProd :
      2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ)) = 2 * Real.sqrt b * Λ := by
    have hEq : b * (n : ℝ) * Λ * (Λ / (n : ℝ)) = b * Λ ^ 2 := by
      field_simp [hnPos.ne']
    calc
      2 * Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ))
          = 2 * (Real.sqrt (b * (n : ℝ) * Λ) * Real.sqrt (Λ / (n : ℝ))) := by ring
      _ = 2 * Real.sqrt (b * (n : ℝ) * Λ * (Λ / (n : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = 2 * Real.sqrt (b * Λ ^ 2) := by rw [hEq]
      _ = 2 * (Real.sqrt b * Real.sqrt (Λ ^ 2)) := by
            rw [Real.sqrt_mul hbPos.le]
      _ = 2 * Real.sqrt b * Λ := by
            rw [Real.sqrt_sq hΛPos.le]; ring
  rw [hypergraphBalancerWins_iff]
  by_cases hCase : ε₀ < Real.sqrt (Λ / (n : ℝ))
  · have hαLarge : (n : ℝ) < L₁ / ((p : ℝ) + q) :=
      beck_uniform_case_large_bound hp hq hn hbPos hε₀Pos hΛPos (le_max_right _ _) hCase
        rfl hDiffProd
    refine BalancerGameWins.mono (fun B U ⟨hPart, hDisj⟩ ↦ ⟨hPart, hDisj, fun e he ↦ ?_⟩)
      (beck_uniform_trivial_partition hp hq hV.toFinset)
    let eFin := (H.finite_of_mem_edgeSet hV he).toFinset
    have heCoe : (eFin : Set V) = e := Set.Finite.coe_toFinset _
    have heMem : eFin ∈ hyperedgeFinsets H hV := by
      rw [mem_hyperedgeFinsets_iff, heCoe]
      exact he
    have heCard : eFin.card = n := card_eq_of_isUniform_of_mem_hyperedgeFinsets hu heMem
    have hBCard : ((B : Set V) ∩ e).ncard = (B ∩ eFin).card := by
      rw [← heCoe, ← Finset.coe_inter, Set.ncard_coe_finset]
    rw [hBCard]
    exact (abs_card_sub_share_lt_of_le_uniform hp hq hn heCard).trans hαLarge
  · push Not at hCase
    set u : ℝ := Real.sqrt (Λ / (n : ℝ))
    set L₀ : ℝ := 2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₀ * u)
    set t : ℝ := L₀ / (2 * b * (n : ℝ))
    obtain ⟨htPos, hTermPlus, hTermMinus⟩ :=
      beck_uniform_small_u_exp_bounds hn hbPos hMPos hΛPos hC₀Pos
        (le_max_right _ _) (min_le_left _ _) (min_le_right _ _) hCase hCubic
    let edges := hyperedgeFinsets H hV
    have heSub : ∀ e ∈ edges, e ⊆ hV.toFinset := fun _ he ↦
      subset_toFinset_of_mem_hyperedgeFinsets he
    have hts : ∀ e ∈ edges, 0 < t ∧ 0 < t := fun _ _ ↦ ⟨htPos, htPos⟩
    have hInit :
        totalPotential p q edges (fun _ ↦ L₀) (fun _ ↦ L₀) (fun _ ↦ t) (fun _ ↦ t) ∅ ∅ ≤ 1 := by
      rw [totalPotential_empty_claims]
      have hSum1 :
          ∑ e ∈ edges, Real.exp (-t * L₀) * (rPlus p q t) ^ e.card ≤
            (H.size : ℝ) * Real.exp (-Λ) := by
        calc
          ∑ e ∈ edges, Real.exp (-t * L₀) * (rPlus p q t) ^ e.card
              = ∑ _e ∈ edges, Real.exp (-t * L₀) * (rPlus p q t) ^ n := by
                  refine Finset.sum_congr rfl fun e he ↦ ?_
                  rw [card_eq_of_isUniform_of_mem_hyperedgeFinsets hu he]
          _ ≤ ∑ _e ∈ edges, Real.exp (-Λ) := Finset.sum_le_sum fun _ _ ↦ hTermPlus
          _ = (H.size : ℝ) * Real.exp (-Λ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, edges, card_hyperedgeFinsets]
      have hSum2 :
          ∑ e ∈ edges, Real.exp (-t * L₀) * (rMinus p q t) ^ e.card ≤
            (H.size : ℝ) * Real.exp (-Λ) := by
        calc
          ∑ e ∈ edges, Real.exp (-t * L₀) * (rMinus p q t) ^ e.card
              = ∑ _e ∈ edges, Real.exp (-t * L₀) * (rMinus p q t) ^ n := by
                  refine Finset.sum_congr rfl fun e he ↦ ?_
                  rw [card_eq_of_isUniform_of_mem_hyperedgeFinsets hu he]
          _ ≤ ∑ _e ∈ edges, Real.exp (-Λ) := Finset.sum_le_sum fun _ _ ↦ hTermMinus
          _ = (H.size : ℝ) * Real.exp (-Λ) := by
                simp only [Finset.sum_const, nsmul_eq_mul, edges, card_hyperedgeFinsets]
      linarith
    have hGap : L₀ / ((p : ℝ) + q) + ((p : ℝ) + q - 1) < L₁ / ((p : ℝ) + q) :=
      beck_uniform_small_u_slack hp hq hbPos hΛGe (le_max_left _ _) rfl rfl hDiffProd
    have hGame := balancerGameWins_potential_le_one hp hq heSub hts hInit
    refine BalancerGameWins.mono (fun B U ⟨hPart, hDisj, hBnd⟩ ↦ ⟨hPart, hDisj, fun e he ↦ ?_⟩)
      hGame
    let eFin := (H.finite_of_mem_edgeSet hV he).toFinset
    have heCoe : (eFin : Set V) = e := Set.Finite.coe_toFinset _
    have heMem : eFin ∈ edges := by
      rw [mem_hyperedgeFinsets_iff, heCoe]
      exact he
    have heCard : eFin.card = n := card_eq_of_isUniform_of_mem_hyperedgeFinsets hu heMem
    have hBCard : ((B : Set V) ∩ e).ncard = (B ∩ eFin).card := by
      rw [← heCoe, ← Finset.coe_inter, Set.ncard_coe_finset]
    obtain ⟨hLow, hHigh⟩ := hBnd eFin heMem
    rw [heCard] at hLow hHigh
    rw [hBCard]
    have hNeg : -(L₁ / ((p : ℝ) + q)) < -(L₀ / ((p : ℝ) + q)) - ((p : ℝ) + q - 1) := by
      linarith [hGap]
    exact abs_lt.mpr ⟨hNeg.trans_le hLow, hHigh.trans_lt hGap⟩

/-- **Beck's uniform biased discrepancy theorem** ($\Lambda = \log(2m)$ formulation, matching the
Section 2 derivation for all $m \ge 0$ and $n \ge 1$): for any fixed bias $p, q \ge 1$, there exists
$C = C(p, q) > 0$ such that on every finite $n$-uniform hypergraph $H$ with $m = |E(H)|$ and
$n \ge 1$ (without requiring dummy vertices or $(p + q) \mid |V(H)|$), Balancer has a full-game
strategy guaranteeing
$\bigl||B \cap e| - \frac{p}{p+q} n\bigr| < \frac{\alpha}{p+q} n$ for every $e \in E(H)$, where
$\alpha = (1 + C p q \sqrt{\log(2m) / ((p+q)n)}) \, 2 p q \sqrt{\log(2m) / ((p+q)n)}$. -/
theorem beck_uniform_discrepancy_log_two_m {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C > 0, ∀ {V : Type*} [DecidableEq V] {H : Hypergraph V} (hV : V(H).Finite) {n : ℕ},
      1 ≤ n → H.IsUniform n →
      let Λ := Real.log (2 * (H.size : ℝ))
      let α :=
        (1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) *
          2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))
      HypergraphBalancerWins p q H hV
        (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
          ∀ e ∈ E(H),
            |(((B : Set V) ∩ e).ncard : ℝ) - (p : ℝ) / ((p : ℝ) + q) * n| <
              α / ((p : ℝ) + q) * n) := by
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  set b : ℝ := ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + q)
  have hbPos : 0 < b := by positivity
  have hSqrtBPos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbPos
  obtain ⟨M, hMPos, τ, hτPos, hCubic⟩ := exists_log_rPlus_rMinus_le_cubic_relaxed hp hq
  obtain ⟨C₁, hC₁Pos, hCore⟩ :=
    beck_uniform_potential_core_of_cubic hp hq hbPos hMPos hτPos hCubic
  set C : ℝ := C₁ / Real.sqrt b
  refine ⟨C, div_pos hC₁Pos hSqrtBPos, fun {V} _ {H} hV {n} hn hu ↦ ?_⟩
  by_cases hSize : 1 ≤ H.size
  · have hSizePos : (0 : ℝ) < (H.size : ℝ) := Nat.cast_pos.mpr hSize
    have hSizeGe : (1 : ℝ) ≤ (H.size : ℝ) := Nat.one_le_cast.mpr hSize
    set Λ : ℝ := Real.log (2 * (H.size : ℝ))
    have hLogGe : Real.log 2 ≤ Λ := Real.log_le_log zero_lt_two (by linarith)
    have hΛPos : 0 < Λ := lt_of_lt_of_le (Real.log_pos one_lt_two) hLogGe
    have hExpLe : (H.size : ℝ) * Real.exp (-Λ) ≤ 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      have hEq : (H.size : ℝ) * (2 * (H.size : ℝ))⁻¹ = 1 / 2 := by
        field_simp [hSizePos.ne']
      exact hEq.le
    obtain ⟨hSqrtRel, hSqrtBnΛ, _⟩ := beck_uniform_sqrt_rel hp hq hn hΛPos
    have hbDef : ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + q) = b := rfl
    rw [hbDef] at hSqrtRel hSqrtBnΛ
    have hGame := hCore hV hn hu hSize hLogGe hExpLe
    refine HypergraphBalancerWins.mono (fun B U ⟨hPart, hDisj, hBnd⟩ ↦
      ⟨hPart, hDisj, fun e he ↦ ?_⟩) hGame
    have hL₁Eq :
        2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ))) / ((p : ℝ) + q) =
          ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) *
            2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) /
            ((p : ℝ) + q) * n := by
      have hCeq :
          C * ((p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * (n : ℝ)))) =
            C₁ * Real.sqrt (Λ / (n : ℝ)) := by
        rw [hSqrtRel]
        dsimp only [C]
        field_simp [hSqrtBPos.ne']
      have hNum :
          2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ))) =
            ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) *
              2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) * n := by
        calc
          2 * Real.sqrt (b * (n : ℝ) * Λ) * (1 + C₁ * Real.sqrt (Λ / (n : ℝ)))
              = (1 + C₁ * Real.sqrt (Λ / (n : ℝ))) *
                  (2 * (Real.sqrt b * Real.sqrt (Λ / (n : ℝ)) * (n : ℝ))) := by
                rw [hSqrtBnΛ]; ring
          _ = (1 + C * ((p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * (n : ℝ))))) *
                (2 * ((p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * (n : ℝ))) *
                  (n : ℝ))) := by
                rw [hCeq, hSqrtRel]
          _ = ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) *
                2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) * n := by ring
      rw [hNum]
      ring
    exact (hBnd e he).trans_eq hL₁Eq
  · have hSizeZero : H.size = 0 := by omega
    have hEEmpty : E(H) = ∅ :=
      (Set.ncard_eq_zero (H.finite_edgeSet_of_finite_vertexSet hV)).mp hSizeZero
    rw [hypergraphBalancerWins_iff]
    refine BalancerGameWins.mono (fun B U ⟨hPart, hDisj⟩ ↦
      ⟨hPart, hDisj, fun e he ↦ ?_⟩) (beck_uniform_trivial_partition hp hq hV.toFinset)
    simp [hEEmpty] at he

/-- Equivalent two-sided interval form `(p - α) / (p + q) * n < |B ∩ e| < (p + α) / (p + q) * n`
of `beck_uniform_discrepancy_log_two_m`. -/
theorem beck_uniform_discrepancy_log_two_m_interval {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ C > 0, ∀ {V : Type*} [DecidableEq V] {H : Hypergraph V} (hV : V(H).Finite) {n : ℕ},
      1 ≤ n → H.IsUniform n →
      let Λ := Real.log (2 * (H.size : ℝ))
      let α :=
        (1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) *
          2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))
      HypergraphBalancerWins p q H hV
        (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
          ∀ e ∈ E(H),
            ((p : ℝ) - α) / ((p : ℝ) + q) * n < (((B : Set V) ∩ e).ncard : ℝ) ∧
              (((B : Set V) ∩ e).ncard : ℝ) < ((p : ℝ) + α) / ((p : ℝ) + q) * n) := by
  obtain ⟨C, hCPos, hMain⟩ := beck_uniform_discrepancy_log_two_m hp hq
  refine ⟨C, hCPos, fun {V} _ {H} hV {n} hn hu ↦ ?_⟩
  refine HypergraphBalancerWins.mono (fun B U ⟨hPart, hDisj, hBnd⟩ ↦
    ⟨hPart, hDisj, fun e he ↦ ?_⟩) (hMain hV hn hu)
  obtain ⟨hLow, hHigh⟩ := abs_lt.mp (hBnd e he)
  have hSub (x : ℝ) : ((p : ℝ) - x) / ((p : ℝ) + q) * (n : ℝ) =
      (p : ℝ) / ((p : ℝ) + q) * (n : ℝ) - x / ((p : ℝ) + q) * (n : ℝ) := by ring
  have hAdd (x : ℝ) : ((p : ℝ) + x) / ((p : ℝ) + q) * (n : ℝ) =
      (p : ℝ) / ((p : ℝ) + q) * (n : ℝ) + x / ((p : ℝ) + q) * (n : ℝ) := by ring
  rw [hSub, hAdd]
  exact ⟨by linarith, by linarith⟩

/-- Literal $\log m$ form of Beck's uniform biased discrepancy theorem when $p \ge 2$ and
$m = |E(H)| \ge 8$: using the sharp quadratic coefficient $b^\sharp = p(p+1)q^2 / (2(p+q))$ from
`exists_log_rPlus_rMinus_le_cubic`, we have $b^\sharp \le \frac{3}{4} b$ (since $p \ge 2$) and
$\log(2m) \le \frac{4}{3} \log m$ (since $m \ge 8$), so $b^\sharp \log(2m) \le b \log m$. -/
theorem beck_uniform_discrepancy_of_two_le_p_eight_le_size {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    ∃ C > 0, ∀ {V : Type*} [DecidableEq V] {H : Hypergraph V} (hV : V(H).Finite) {n : ℕ},
      1 ≤ n → H.IsUniform n → 8 ≤ H.size →
      let Λ := Real.log (H.size : ℝ)
      let α :=
        (1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))) *
          2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ / (((p : ℝ) + q) * n))
      HypergraphBalancerWins p q H hV
        (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
          ∀ e ∈ E(H),
            |(((B : Set V) ∩ e).ncard : ℝ) - (p : ℝ) / ((p : ℝ) + q) * n| <
              α / ((p : ℝ) + q) * n) := by
  have hp1 : 1 ≤ p := by omega
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpqPos : (0 : ℝ) < (p : ℝ) + q := by linarith
  set bSharp : ℝ := ((p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2) / (2 * ((p : ℝ) + q))
  set b : ℝ := ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + q)
  have hbSharpPos : 0 < bSharp := by positivity
  have hbPos : 0 < b := by positivity
  have hSqrtBPos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbPos
  obtain ⟨M, hMPos, τ, hτPos, hCubic⟩ := exists_log_rPlus_rMinus_le_cubic hp1 hq
  obtain ⟨C₁, hC₁Pos, hCore⟩ :=
    beck_uniform_potential_core_of_cubic hp1 hq hbSharpPos hMPos hτPos hCubic
  set C : ℝ := Real.sqrt (4 / 3) * C₁ / Real.sqrt b
  refine ⟨C, by positivity, fun {V} _ {H} hV {n} hn hu hSize ↦ ?_⟩
  have hSize8 : (8 : ℝ) ≤ (H.size : ℝ) := by exact_mod_cast hSize
  have hSizePos : (0 : ℝ) < (H.size : ℝ) := by linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set Λ₁ : ℝ := Real.log (H.size : ℝ)
  set Λ₂ : ℝ := Real.log (2 * (H.size : ℝ))
  have hΛ₁Pos : 0 < Λ₁ := Real.log_pos (by linarith)
  have hLogGe : Real.log 2 ≤ Λ₂ := Real.log_le_log zero_lt_two (by linarith)
  have hExpLe : (H.size : ℝ) * Real.exp (-Λ₂) ≤ 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hEq : (H.size : ℝ) * (2 * (H.size : ℝ))⁻¹ = 1 / 2 := by
      field_simp [hSizePos.ne']
    exact hEq.le
  have hΛLe : Λ₂ ≤ (4 / 3) * Λ₁ := by
    have hPowLe : (2 * (H.size : ℝ)) ^ 3 ≤ (H.size : ℝ) ^ 4 := by
      have hMul : 8 * (H.size : ℝ) ^ 3 ≤ (H.size : ℝ) * (H.size : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hSize8 (by positivity)
      linarith [show (2 * (H.size : ℝ)) ^ 3 = 8 * (H.size : ℝ) ^ 3 by ring,
        show (H.size : ℝ) * (H.size : ℝ) ^ 3 = (H.size : ℝ) ^ 4 by ring]
    have hLogPow : Real.log ((2 * (H.size : ℝ)) ^ 3) ≤ Real.log ((H.size : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) hPowLe
    rw [Real.log_pow, Real.log_pow] at hLogPow
    push_cast at hLogPow
    linarith
  have hbSharpLe : bSharp ≤ (3 / 4) * b := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hQuad : 4 * ((p : ℝ) * ((p : ℝ) + 1)) ≤ 6 * (p : ℝ) ^ 2 := by nlinarith
    have hMul := mul_le_mul_of_nonneg_right hQuad (sq_nonneg (q : ℝ))
    dsimp only [bSharp, b]
    rw [div_le_iff₀ (by positivity : 0 < 2 * ((p : ℝ) + q))]
    calc
      (p : ℝ) * ((p : ℝ) + 1) * (q : ℝ) ^ 2
          ≤ (3 / 2 * (p : ℝ) ^ 2) * (q : ℝ) ^ 2 := by linarith
      _ = 3 / 4 * ((p : ℝ) ^ 2 * (q : ℝ) ^ 2 / ((p : ℝ) + q)) * (2 * ((p : ℝ) + q)) := by
            field_simp [hpqPos.ne']
            ring
  have hΛ₂Nonneg : 0 ≤ Λ₂ := (Real.log_pos one_lt_two).le.trans hLogGe
  have hProdLe : bSharp * (n : ℝ) * Λ₂ ≤ b * (n : ℝ) * Λ₁ := by
    calc
      bSharp * (n : ℝ) * Λ₂
          ≤ ((3 / 4) * b) * (n : ℝ) * ((4 / 3) * Λ₁) := by
            gcongr
      _ = b * (n : ℝ) * Λ₁ := by ring
  have hSqrtProd : Real.sqrt (bSharp * (n : ℝ) * Λ₂) ≤ Real.sqrt (b * (n : ℝ) * Λ₁) :=
    Real.sqrt_le_sqrt hProdLe
  have hSqrtRatio : Real.sqrt (Λ₂ / (n : ℝ)) ≤ Real.sqrt (4 / 3) * Real.sqrt (Λ₁ / (n : ℝ)) := by
    calc
      Real.sqrt (Λ₂ / (n : ℝ))
          ≤ Real.sqrt ((4 / 3) * (Λ₁ / (n : ℝ))) := by
            apply Real.sqrt_le_sqrt
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hΛLe hnPos.le
      _ = Real.sqrt (4 / 3) * Real.sqrt (Λ₁ / (n : ℝ)) :=
            Real.sqrt_mul (by norm_num) _
  obtain ⟨hSqrtRel, hSqrtBnΛ, _⟩ := beck_uniform_sqrt_rel hp1 hq hn hΛ₁Pos
  have hbDef : ((p : ℝ) ^ 2 * (q : ℝ) ^ 2) / ((p : ℝ) + q) = b := rfl
  rw [hbDef] at hSqrtRel hSqrtBnΛ
  have hGame := hCore hV hn hu (by omega) hLogGe hExpLe
  refine HypergraphBalancerWins.mono (fun B U ⟨hPart, hDisj, hBnd⟩ ↦
    ⟨hPart, hDisj, fun e he ↦ ?_⟩) hGame
  have hBoundLe :
      2 * Real.sqrt (bSharp * (n : ℝ) * Λ₂) * (1 + C₁ * Real.sqrt (Λ₂ / (n : ℝ))) /
          ((p : ℝ) + q) ≤
        ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) *
          2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) /
          ((p : ℝ) + q) * n := by
    have hCeq :
        C * ((p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * (n : ℝ)))) =
          Real.sqrt (4 / 3) * C₁ * Real.sqrt (Λ₁ / (n : ℝ)) := by
      rw [hSqrtRel]
      dsimp only [C]
      field_simp [hSqrtBPos.ne']
    have hFactorLe :
        1 + C₁ * Real.sqrt (Λ₂ / (n : ℝ)) ≤
          1 + Real.sqrt (4 / 3) * C₁ * Real.sqrt (Λ₁ / (n : ℝ)) := by
      have hMul := mul_le_mul_of_nonneg_left hSqrtRatio hC₁Pos.le
      linarith
    have hNumLe :
        2 * Real.sqrt (bSharp * (n : ℝ) * Λ₂) * (1 + C₁ * Real.sqrt (Λ₂ / (n : ℝ))) ≤
          ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) *
            2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) * n := by
      calc
        2 * Real.sqrt (bSharp * (n : ℝ) * Λ₂) * (1 + C₁ * Real.sqrt (Λ₂ / (n : ℝ)))
            ≤ 2 * Real.sqrt (b * (n : ℝ) * Λ₁) *
                (1 + Real.sqrt (4 / 3) * C₁ * Real.sqrt (Λ₁ / (n : ℝ))) := by
              gcongr
        _ = (1 + Real.sqrt (4 / 3) * C₁ * Real.sqrt (Λ₁ / (n : ℝ))) *
              (2 * (Real.sqrt b * Real.sqrt (Λ₁ / (n : ℝ)) * (n : ℝ))) := by
              rw [hSqrtBnΛ]; ring
        _ = (1 + C * ((p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * (n : ℝ))))) *
              (2 * ((p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * (n : ℝ))) * (n : ℝ))) := by
              rw [hCeq, hSqrtRel]
        _ = ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) *
              2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) * n := by ring
    calc
      2 * Real.sqrt (bSharp * (n : ℝ) * Λ₂) * (1 + C₁ * Real.sqrt (Λ₂ / (n : ℝ))) /
          ((p : ℝ) + q)
          ≤ ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) *
              2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) * n /
              ((p : ℝ) + q) :=
            div_le_div_of_nonneg_right hNumLe hpqPos.le
      _ = ((1 + C * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) *
            2 * (p : ℝ) * (q : ℝ) * Real.sqrt (Λ₁ / (((p : ℝ) + q) * n))) /
            ((p : ℝ) + q) * n := by ring
  exact (hBnd e he).trans_le hBoundLe

/-- Counterexample for the literal $\log m$ statement of Theorem 1.2 (`biased.tex`, lines 196–232)
when $m = |E(H)| = 1$: on `Fin 2` with the single `2`-uniform edge `Set.univ`, `H.size = 1` and
`(1 + 1) ∣ H.order`, yet `Real.log (H.size : ℝ) = 0`, so `α = 0` for every `C : ℝ`, making
`||B ∩ e| - (1 / 2) * 2| < 0` impossible in both `HypergraphBalancerWins` and
`HypergraphBalancerComplete`. -/
theorem beck_uniform_one_edge_counterexample :
    ∃ (H : Hypergraph (Fin 2)) (hV : V(H).Finite),
      H.IsUniform 2 ∧ H.size = 1 ∧ (1 + 1) ∣ H.order ∧
      ∀ C : ℝ,
        let Λ := Real.log (H.size : ℝ)
        let α :=
          (1 + C * (1 : ℝ) * (1 : ℝ) * Real.sqrt (Λ / (((1 : ℝ) + 1) * 2))) *
            2 * (1 : ℝ) * (1 : ℝ) * Real.sqrt (Λ / (((1 : ℝ) + 1) * 2))
        ¬ HypergraphBalancerWins 1 1 H hV
            (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
              ∀ e ∈ E(H),
                |(((B : Set (Fin 2)) ∩ e).ncard : ℝ) - (1 : ℝ) / ((1 : ℝ) + 1) * 2| <
                  α / ((1 : ℝ) + 1) * 2) ∧
        ¬ HypergraphBalancerComplete 1 1 H hV
            (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
              ∀ e ∈ E(H),
                |(((B : Set (Fin 2)) ∩ e).ncard : ℝ) - (1 : ℝ) / ((1 : ℝ) + 1) * 2| <
                  α / ((1 : ℝ) + 1) * 2) := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let hV : V(H).Finite := Set.finite_univ
  have hUnif : H.IsUniform 2 := by
    rintro e rfl
    exact ⟨Set.finite_univ, by simp⟩
  have hSize : H.size = 1 := by
    simp [H, Hypergraph.size_def]
  have hOrder : H.order = 2 := by
    simp [H, Hypergraph.order_def]
  have hdvd : (1 + 1) ∣ H.order := ⟨1, hOrder⟩
  refine ⟨H, hV, hUnif, hSize, hdvd, fun C ↦ ?_⟩
  dsimp only
  have hαZero :
      (1 + C * (1 : ℝ) * (1 : ℝ) * Real.sqrt (Real.log (H.size : ℝ) / (((1 : ℝ) + 1) * 2))) *
        2 * (1 : ℝ) * (1 : ℝ) * Real.sqrt (Real.log (H.size : ℝ) / (((1 : ℝ) + 1) * 2)) = 0 := by
    rw [hSize]
    simp
  have hNotWins :
      ¬ HypergraphBalancerWins 1 1 H hV
          (fun B U ↦ B ∪ U = hV.toFinset ∧ Disjoint B U ∧
            ∀ e ∈ E(H),
              |(((B : Set (Fin 2)) ∩ e).ncard : ℝ) - (1 : ℝ) / ((1 : ℝ) + 1) * 2| <
                ((1 + C * (1 : ℝ) * (1 : ℝ) *
                    Real.sqrt (Real.log (H.size : ℝ) / (((1 : ℝ) + 1) * 2))) *
                  2 * (1 : ℝ) * (1 : ℝ) *
                  Real.sqrt (Real.log (H.size : ℝ) / (((1 : ℝ) + 1) * 2))) /
                  ((1 : ℝ) + 1) * 2) := by
    intro hWins
    rw [hypergraphBalancerWins_iff] at hWins
    obtain ⟨σ, hGuar⟩ :=
      (balancerGameWins_iff_exists_strategy one_pos one_pos hV.toFinset _).mp hWins
    rw [BalancerStrategy.guarantees_def] at hGuar
    have hBoardCard : hV.toFinset.card = 2 := by
      rw [card_vertexFinset_eq_order, hOrder]
    have hRemInit : (hV.toFinset \ (∅ ∪ ∅)).card = 2 := by
      simpa using hBoardCard
    have hSCard : (σ.choose ∅ ∅).card = 1 := σ.choose_card_of_le (by omega)
    obtain ⟨T, hTSub, hTCard⟩ :=
      exists_unbalancer_response (p := 1) (q := 1) (board := hV.toFinset) (B := ∅) (U := ∅)
        (by omega) (σ.choose_subset ∅ ∅) hSCard
    have hRemCard : (hV.toFinset \ ((∅ ∪ σ.choose ∅ ∅) ∪ (∅ ∪ T))).card = 0 := by
      have hDisjST : Disjoint (σ.choose ∅ ∅) T := Finset.disjoint_left.mpr fun x hxS hxT ↦
        (Finset.mem_sdiff.mp (hTSub hxT)).2 hxS
      have hSubS : σ.choose ∅ ∅ ⊆ hV.toFinset := by
        simpa using σ.choose_subset ∅ ∅
      have hSubT : T ⊆ hV.toFinset :=
        hTSub.trans (Finset.sdiff_subset.trans (by simp))
      have hUnionSub : σ.choose ∅ ∅ ∪ T ⊆ hV.toFinset := Finset.union_subset hSubS hSubT
      rw [Finset.empty_union, Finset.empty_union, Finset.card_sdiff_of_subset hUnionSub,
        Finset.card_union_of_disjoint hDisjST, hSCard, hTCard, hBoardCard]
    have hEmpty : hV.toFinset \ ((∅ ∪ σ.choose ∅ ∅) ∪ (∅ ∪ T)) = ∅ :=
      Finset.card_eq_zero.mp hRemCard
    have hTerm := hGuar _ _ (.step (by omega) hTSub hTCard (.done hEmpty))
    have hEdgeMem : (Set.univ : Set (Fin 2)) ∈ E(H) := by simp [H]
    have hStrict := hTerm.2.2 Set.univ hEdgeMem
    rw [hαZero] at hStrict
    norm_num at hStrict
    exact (abs_nonneg _).not_gt hStrict
  refine ⟨hNotWins, fun hComp ↦ hNotWins ?_⟩
  exact (hypergraphBalancerComplete_iff_wins_of_dvd one_pos one_pos H hV hdvd _).mp hComp

end BeckUniform

end Papers.arxiv_2606_13309
