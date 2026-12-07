module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs
public import Mathlib.Order.SupIndep

import Papers.arxiv_2609_21523.Width
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Exact Task-Information--State Frontier, Common Core, and Overlap Near-Tightness

Formalizes Theorem 2.2 (`thm:exact`), Corollary 2.3 (`cor:core`), and Proposition 2.4
(`prop:overlap`) of Katende (arXiv:2609.21523v2):

- **Theorem 2.2 (`thm:exact`)**: Exact recovery through $K$ advice symbols and $p$ retained
  coordinates holds iff $\mathcal{U}$ admits a partition into at most $K$ cells of stacked rank
  at most $p$; consequently $p^*(K) = \min_{|\mathcal{P}|\le K} \max_{C\in\mathcal{P}}
  \mathrm{rank}(T_C)$, $p_b^* = p^*(\min\{2^b, m\})$, and $b^*(p) = \lceil \log_2 \kappa(p) \rceil$.
- **Corollary 2.3 (`cor:core`)**: Common-core floor $c = \dim \bigcap_u W_u$ and load-balancing
  envelope $\max\{r_{\max}, c + \lceil (R - c)/K \rceil\} \le p^*(K) \le c + M_K(g)$, with
  exactness $p^*(K) = c + M_K(g)$ under globally direct quotient innovations and
  $p^*(K) = c + g \lceil m/K \rceil$ in the equal-weight case.
- **Proposition 2.4 (`prop:overlap`)**: Bounded-overlap near-tightness
  $\max\{r_{\max}, c + M_K(g) - \Delta\} \le p^*(K) \le c + M_K(g)$ with cumulative overlap
  deficit $\Delta$, recovering `cor:core` at $\Delta = 0$.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Theorem 2.2 (`thm:exact`,
  L112–144), Corollary 2.3 (`cor:core`, L148–192), Proposition 2.4 (`prop:overlap`, L196–221).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module

/-! ### Section 1: Exact Recovery Characterization and Theorem 2.2 (`thm:exact`) -/

section TheoremExact

/-- Exact recovery with advice size `K` and retained state dimension `p` holds if and only if
`Finset.univ` admits a partition into at most `K` cells whose stacked ranks are all at most `p`. -/
theorem hasExactRecovery_iff_exists_finpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K p : ℕ) :
    HasExactRecovery T K p ↔
      ∃ P : Finpartition (Finset.univ : Finset ι),
        P.parts.card ≤ K ∧ ∀ C ∈ P.parts, stackedRank T C ≤ p := by
  classical
  constructor
  · intro h
    obtain ⟨a, φ, ψ, hφ, hψ, hex⟩ := (hasExactRecovery_def T K p).mp h
    refine ⟨partitionOfAdvice a, card_partitionOfAdvice_le a, fun C hC ↦ ?_⟩
    obtain ⟨_, j, hj⟩ := (mem_parts_partitionOfAdvice_iff a C).mp hC
    let ψC : EuclideanSpace ℝ (Fin p) → StackedCodomain r C :=
      fun z ↦ WithLp.toLp 2 (fun u : C ↦ ψ u.1 z)
    have hψC : Continuous ψC :=
      (PiLp.continuous_toLp (p := 2)
        (β := fun u : C ↦ EuclideanSpace ℝ (Fin (r u.1)))).comp
        (continuous_pi fun u ↦ hψ u.1)
    rw [stackedRank_def, ← exists_exactRecovery_continuous_iff_rank_le]
    refine ⟨φ j, ψC, hφ j, hψC, fun x ↦ ?_⟩
    ext u i
    have hu : a u.1 = j := by
      have hum : u.1 ∈ Finset.univ.filter (fun v ↦ a v = j) := hj ▸ u.2
      exact (Finset.mem_filter.mp hum).2
    simp only [ψC, stackedOp_apply, ← hu]
    exact congrArg (fun v ↦ v i) (hex u.1 x)
  · rintro ⟨P, hcard, hrank⟩
    obtain ⟨a, hP_fib, hfib_P⟩ := exists_advice_of_finpartition P hcard
    have hex_j : ∀ j : Fin K, ∃ (φj : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin p))
        (ψj : EuclideanSpace ℝ (Fin p) →
          StackedCodomain r (Finset.univ.filter (fun u ↦ a u = j))),
        Continuous φj ∧ Continuous ψj ∧
          ∀ x, ψj (φj x) = stackedOp T (Finset.univ.filter (fun u ↦ a u = j)) x.1 := by
      intro j
      let Cj : Finset ι := Finset.univ.filter (fun u ↦ a u = j)
      by_cases hne : Cj.Nonempty
      · have hCj_mem : Cj ∈ P.parts := hfib_P j hne
        have hr := hrank Cj hCj_mem
        rw [stackedRank_def, ← exists_exactRecovery_continuous_iff_rank_le] at hr
        exact hr
      · refine ⟨fun _ ↦ 0, fun _ ↦ 0, continuous_const, continuous_const, fun x ↦ ?_⟩
        ext u
        exact absurd ⟨u.1, u.2⟩ hne
    let φ : Fin K → Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin p) := fun j ↦ Classical.choose (hex_j j)
    let ψ_cell : ∀ j : Fin K, EuclideanSpace ℝ (Fin p) →
        StackedCodomain r (Finset.univ.filter (fun u ↦ a u = j)) :=
      fun j ↦ Classical.choose (Classical.choose_spec (hex_j j))
    have hφ_cont : ∀ j, Continuous (φ j) :=
      fun j ↦ (Classical.choose_spec (Classical.choose_spec (hex_j j))).1
    have hψ_cell_cont : ∀ j, Continuous (ψ_cell j) :=
      fun j ↦ (Classical.choose_spec (Classical.choose_spec (hex_j j))).2.1
    have hcell_eq : ∀ j x,
        ψ_cell j (φ j x) = stackedOp T (Finset.univ.filter (fun u ↦ a u = j)) x.1 :=
      fun j x ↦ (Classical.choose_spec (Classical.choose_spec (hex_j j))).2.2 x
    let ψ : ∀ u : ι, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u)) :=
      fun u z ↦ (ψ_cell (a u) z) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
    have hψ_cont : ∀ u, Continuous (ψ u) := fun u ↦
      (PiLp.continuous_apply 2 (fun v : Finset.univ.filter (fun w ↦ a w = a u) ↦
        EuclideanSpace ℝ (Fin (r v.1)))
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).comp (hψ_cell_cont (a u))
    refine (hasExactRecovery_def T K p).mpr ⟨a, φ, ψ, hφ_cont, hψ_cont, fun u x ↦ ?_⟩
    have hstep := congrArg
      (fun y : StackedCodomain r (Finset.univ.filter (fun w ↦ a w = a u)) ↦
        y ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩)
      (hcell_eq (a u) x)
    simpa only [ψ, stackedOp_apply] using hstep

theorem exactFrontier_le_iff_finpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K p : ℕ} (hK : 1 ≤ K) :
    exactFrontier T K ≤ p ↔
      ∃ P : Finpartition (Finset.univ : Finset ι),
        P.parts.card ≤ K ∧ ∀ C ∈ P.parts, stackedRank T C ≤ p :=
  (exactFrontier_le_iff T hK).trans (hasExactRecovery_iff_exists_finpartition T K p)

/-- Existence of an optimal partition witnessing `exactFrontier T K` for `1 ≤ K`. -/
theorem exists_finpartition_exactFrontier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ P : Finpartition (Finset.univ : Finset ι),
      P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ stackedRank T C) = exactFrontier T K := by
  obtain ⟨P, hcard, hrank⟩ := (exactFrontier_le_iff_finpartition T hK).mp le_rfl
  refine ⟨P, hcard, le_antisymm (Finset.sup_le hrank) ?_⟩
  exact (exactFrontier_le_iff_finpartition T hK).mpr
    ⟨P, hcard, fun C hC ↦ Finset.le_sup (f := fun C ↦ stackedRank T C) hC⟩

/-- **Theorem 2.2 (`thm:exact`, eq. `eq:frontier`).**
For every $1 \le K$, $p^*(K) = \min_{|\mathcal{P}| \le K} \max_{C \in \mathcal{P}}
\mathrm{rank}(T_C)$. -/
theorem exactFrontier_eq_sInf_sup_stackedRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) :
    exactFrontier T K = sInf { m : ℕ |
      ∃ P : Finpartition (Finset.univ : Finset ι),
        P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ stackedRank T C) = m } := by
  let S : Set ℕ := { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι),
    P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ stackedRank T C) = m }
  obtain ⟨P₀, hP₀_card, hP₀_sup⟩ := exists_finpartition_exactFrontier T hK
  refine le_antisymm ?_ (Nat.sInf_le ⟨P₀, hP₀_card, hP₀_sup⟩)
  refine le_csInf ⟨exactFrontier T K, P₀, hP₀_card, hP₀_sup⟩ ?_
  rintro m ⟨P, hP_card, hP_sup⟩
  refine (exactFrontier_le_iff_finpartition T hK).mpr ⟨P, hP_card, fun C hC ↦ ?_⟩
  rw [← hP_sup]
  exact Finset.le_sup (f := fun C ↦ stackedRank T C) hC

/-- Characterization of when `adviceCardinality T p` is feasible (`∀ u, taskRank (T u) ≤ p`). -/
theorem exists_finpartition_stackedRank_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) (p : ℕ) :
    (∃ P : Finpartition (Finset.univ : Finset ι), ∀ C ∈ P.parts, stackedRank T C ≤ p) ↔
      ∀ u : ι, taskRank (T u) ≤ p := by
  constructor
  · rintro ⟨P, hP⟩ u
    obtain ⟨C, hC, huC⟩ := P.exists_mem (Finset.mem_univ u)
    refine le_trans ?_ (hP C hC)
    rw [stackedRank_def, taskRank_def, taskRank_def]
    let π : StackedCodomain r C →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)) :=
      { toFun := fun y ↦ y ⟨u, huC⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcomp : π ∘ₗ stackedOp T C = T u := by
      ext x i
      change ((stackedOp T C x) ⟨u, huC⟩).ofLp i = ((T u) x).ofLp i
      rw [stackedOp_apply]
    rw [← hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  · intro hu
    let P_disc : Finpartition (Finset.univ : Finset ι) :=
      { parts := Finset.univ.image (fun u : ι ↦ ({u} : Finset ι))
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro s hs t ht hne
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
          simp only [Function.onFun, id_eq, Finset.disjoint_singleton]
          intro huv
          exact hne (by subst huv; rfl)
        sup_parts := by
          ext u
          simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and,
            exists_exists_eq_and, Finset.mem_singleton, id_eq, iff_true]
          exact ⟨u, rfl⟩
        bot_notMem := by
          simp [Finset.bot_eq_empty] }
    refine ⟨P_disc, fun C hC ↦ ?_⟩
    rw [Finset.mem_image] at hC
    obtain ⟨u, _, rfl⟩ := hC
    have hker : LinearMap.ker (stackedOp T ({u} : Finset ι)) = LinearMap.ker (T u) := by
      ext x
      simp only [LinearMap.mem_ker]
      constructor
      · intro hx
        have h0 := congrArg (fun y : StackedCodomain r ({u} : Finset ι) ↦
          y ⟨u, Finset.mem_singleton_self u⟩) hx
        simpa only [stackedOp_apply, PiLp.zero_apply] using h0
      · intro hx
        refine PiLp.ext fun v ↦ ?_
        rcases v with ⟨v, hv⟩
        rw [Finset.mem_singleton] at hv
        subst hv
        simpa only [stackedOp_apply, PiLp.zero_apply] using hx
    have h1 := LinearMap.finrank_range_add_finrank_ker (stackedOp T ({u} : Finset ι))
    have h2 := LinearMap.finrank_range_add_finrank_ker (T u)
    rw [hker] at h1
    have hrank_eq : stackedRank T ({u} : Finset ι) = taskRank (T u) := by
      rw [stackedRank_def, taskRank_def, taskRank_def]; omega
    rw [hrank_eq]
    exact hu u

theorem adviceCardinality_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K p : ℕ} (hf : ∀ u : ι, taskRank (T u) ≤ p) :
    adviceCardinality T p ≤ K ↔
      ∃ P : Finpartition (Finset.univ : Finset ι),
        P.parts.card ≤ K ∧ ∀ C ∈ P.parts, stackedRank T C ≤ p := by
  classical
  have hex : ∃ P : Finpartition (Finset.univ : Finset ι), ∀ C ∈ P.parts, stackedRank T C ≤ p :=
    (exists_finpartition_stackedRank_le_iff T p).mpr hf
  rw [adviceCardinality_def T p hex]
  constructor
  · intro h
    obtain ⟨P, hP_card, hP_rank⟩ :=
      @Nat.find_spec (fun m ↦ ∃ P : Finpartition (Finset.univ : Finset ι),
        P.parts.card ≤ m ∧ ∀ C ∈ P.parts, stackedRank T C ≤ p) (Classical.decPred _) _
    exact ⟨P, hP_card.trans h, hP_rank⟩
  · intro h
    exact @Nat.find_min' (fun m ↦ ∃ P : Finpartition (Finset.univ : Finset ι),
      P.parts.card ≤ m ∧ ∀ C ∈ P.parts, stackedRank T C ≤ p) (Classical.decPred _) _ _ h

/-- **Theorem 2.2 (`thm:exact`, dual frontier eq. `eq:dualfrontier`).**
The minimum number of advice bits required for a $p$-dimensional exact state equals
$\lceil \log_2 \kappa(p) \rceil$. -/
theorem minAdviceBits_eq_clog {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) (p : ℕ) :
    minAdviceBits T p = Nat.clog 2 (adviceCardinality T p) := by
  classical
  by_cases hf : ∀ u : ι, taskRank (T u) ≤ p
  · have hκ_pos : 1 ≤ adviceCardinality T p := by
      by_contra! h0
      have hle0 : adviceCardinality T p ≤ 0 := by omega
      rw [adviceCardinality_le_iff T hf] at hle0
      obtain ⟨P₀, hcard0, _⟩ := hle0
      have hparts0 : P₀.parts = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      obtain ⟨u₀⟩ := ‹Nonempty ι›
      obtain ⟨C, hC, _⟩ := P₀.exists_mem (Finset.mem_univ u₀)
      rw [hparts0] at hC
      exact Finset.notMem_empty C hC
    have hb_ex : ∃ b : ℕ, HasExactRecovery T (2 ^ b) p := by
      refine ⟨Nat.clog 2 (adviceCardinality T p), ?_⟩
      rw [hasExactRecovery_iff_exists_finpartition, ← adviceCardinality_le_iff T hf]
      exact Nat.le_pow_clog (by decide) _
    rw [minAdviceBits_def T p hb_ex]
    refine le_antisymm ?_ ?_
    · refine @Nat.find_min' (fun b ↦ HasExactRecovery T (2 ^ b) p) (Classical.decPred _) _ _ ?_
      rw [hasExactRecovery_iff_exists_finpartition, ← adviceCardinality_le_iff T hf]
      exact Nat.le_pow_clog (by decide) _
    · have hspec := @Nat.find_spec (fun b ↦ HasExactRecovery T (2 ^ b) p)
        (Classical.decPred _) hb_ex
      rw [hasExactRecovery_iff_exists_finpartition, ← adviceCardinality_le_iff T hf] at hspec
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr hspec
  · have hP_nex : ¬ ∃ P : Finpartition (Finset.univ : Finset ι),
        ∀ C ∈ P.parts, stackedRank T C ≤ p :=
      mt (exists_finpartition_stackedRank_le_iff T p).mp hf
    have hb_nex : ¬ ∃ b : ℕ, HasExactRecovery T (2 ^ b) p := by
      rintro ⟨b, hb⟩
      rw [hasExactRecovery_iff_exists_finpartition] at hb
      exact hP_nex ⟨hb.choose, hb.choose_spec.2⟩
    have hκ0 : adviceCardinality T p = 0 := adviceCardinality_eq_zero_of_not T p hP_nex
    have hb0 : minAdviceBits T p = 0 := minAdviceBits_eq_zero_of_not T p hb_nex
    simp [hb0, hκ0]

/-- Explicit $b$-bit partition characterization (`p_b^* = p^*(\min\{2^b, m\})`, `thm:exact`). -/
theorem bitExactFrontier_eq_sInf_sup_stackedRank {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) (b : ℕ) :
    bitExactFrontier T b = sInf { m : ℕ |
      ∃ P : Finpartition (Finset.univ : Finset ι),
        P.parts.card ≤ min (2 ^ b) (Fintype.card ι) ∧
          P.parts.sup (fun C ↦ stackedRank T C) = m } := by
  rw [bitExactFrontier_def]
  have hK : 1 ≤ min (2 ^ b) (Fintype.card ι) :=
    le_min (Nat.one_le_two_pow) Fintype.card_pos
  exact exactFrontier_eq_sInf_sup_stackedRank T hK

end TheoremExact

/-! ### Section 2: Subspace Geometry, Common-Core Envelope, and Overlap Near-Tightness -/

section CoreAndOverlap

private lemma finrank_rowSpace {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F) :
    Module.finrank ℝ (rowSpace L) = taskRank L := by
  rw [rowSpace_def, taskRank_def]
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker L)
  omega

private lemma ker_stackedOp {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) :
    LinearMap.ker (stackedOp T C) = ⨅ u ∈ C, LinearMap.ker (T u) := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_iInf]
  constructor
  · intro hx u hu
    have h0 := congrArg (fun y : StackedCodomain r C ↦ y ⟨u, hu⟩) hx
    simpa only [stackedOp_apply, PiLp.zero_apply] using h0
  · intro hx
    ext u i
    change (stackedOp T C x u) i = 0
    rw [stackedOp_apply, hx u.1 u.2, PiLp.zero_apply]

private lemma rowSpace_stackedOp {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) :
    rowSpace (stackedOp T C) = ⨆ u ∈ C, rowSpace (T u) := by
  have hker : (⨆ u ∈ C, rowSpace (T u))ᗮ = LinearMap.ker (stackedOp T C) := by
    ext x
    let fx : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₛₗ ℝ x
    have hfx_ker : ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        x ∈ Sᗮ ↔ S ≤ LinearMap.ker fx := fun S ↦ by
      rw [Submodule.mem_orthogonal]
      exact ⟨fun h y hy ↦ LinearMap.mem_ker.mpr (by simpa [fx, real_inner_comm] using h y hy),
        fun h y hy ↦ by simpa [fx, real_inner_comm] using LinearMap.mem_ker.mp (h hy)⟩
    rw [hfx_ker, iSup₂_le_iff]
    simp_rw [← hfx_ker, rowSpace_def, Submodule.orthogonal_orthogonal]
    rw [ker_stackedOp]
    simp only [Submodule.mem_iInf]
  rw [rowSpace_def, ← hker, Submodule.orthogonal_orthogonal]

private lemma finrank_map_mkQ_add {n : ℕ} {V W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hVW : V ≤ W) :
    Module.finrank ℝ (W.map V.mkQ) + Module.finrank ℝ V = Module.finrank ℝ W := by
  let f : W →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) ⧸ V) := V.mkQ.comp W.subtype
  have hrange : LinearMap.range f = W.map V.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker f = V.comap W.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  let e : V ≃ₗ[ℝ] LinearMap.ker f :=
    { toFun := fun v ↦ ⟨⟨v.1, hVW v.2⟩, by
        rw [hker, Submodule.mem_comap, Submodule.subtype_apply]; exact v.2⟩
      invFun := fun w ↦ ⟨w.1.1, by
        have hw : w.1 ∈ V.comap W.subtype := hker ▸ w.2
        rwa [Submodule.mem_comap, Submodule.subtype_apply] at hw⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, ← e.finrank_eq] at hfin
  exact hfin

private lemma commonCore_le_rowSpace {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) (u : ι) :
    commonCore T ≤ rowSpace (T u) := by
  rw [commonCore_def]
  exact iInf_le _ u

private lemma commonCore_le_biSup_rowSpace {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {C : Finset ι} (hC : C.Nonempty) :
    commonCore T ≤ ⨆ u ∈ C, rowSpace (T u) := by
  obtain ⟨u, hu⟩ := hC
  exact (commonCore_le_rowSpace T u).trans (le_biSup (fun v ↦ rowSpace (T v)) hu)

/-- Exact rank--quotient identity for a task: $\dim \overline{W}_u + c = \mathrm{rank}(T_u)$. -/
theorem finrank_quotientInnovation_add_finrank_commonCore {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) (u : ι) :
    Module.finrank ℝ (quotientInnovation T u) + Module.finrank ℝ (commonCore T) =
      taskRank (T u) := by
  rw [quotientInnovation_def, ← finrank_rowSpace (T u)]
  exact finrank_map_mkQ_add (commonCore_le_rowSpace T u)

/-- Exact cell rank decomposition: for every nonempty cell $C$,
$\mathrm{rank}(T_C) = c + \dim \sum_{u \in C} \overline{W}_u$. -/
theorem stackedRank_eq_finrank_commonCore_add_biSup {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {C : Finset ι} (hC : C.Nonempty) :
    stackedRank T C = Module.finrank ℝ (commonCore T) +
      Module.finrank ℝ (↥(⨆ u ∈ C, quotientInnovation T u :
        Submodule ℝ (EuclideanSpace ℝ (Fin n) ⧸ commonCore T))) := by
  rw [stackedRank_def, ← finrank_rowSpace (stackedOp T C), rowSpace_stackedOp]
  have hmap : (⨆ u ∈ C, rowSpace (T u)).map (commonCore T).mkQ =
      ⨆ u ∈ C, quotientInnovation T u := by
    simp only [Submodule.map_iSup, quotientInnovation_def]
  have hadd := finrank_map_mkQ_add (commonCore_le_biSup_rowSpace T hC)
  rw [hmap] at hadd
  linarith

private lemma biSup_insert_eq {ι : Type*} [DecidableEq ι] {α : Type*} [CompleteLattice α]
    (S : ι → α) (a : ι) (s : Finset ι) :
    (⨆ u ∈ insert a s, S u) = S a ⊔ ⨆ u ∈ s, S u := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ ?_
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact le_sup_left
    · exact (le_biSup S hus).trans le_sup_right
  · refine sup_le (le_biSup S (Finset.mem_insert_self a s)) ?_
    exact iSup₂_le fun u hus ↦ le_biSup S (Finset.mem_insert_of_mem hus)

private lemma finrank_biSup_le_sum {ι : Type*} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (S : ι → Submodule ℝ E) (C : Finset ι) :
    Module.finrank ℝ (↥(⨆ u ∈ C, S u : Submodule ℝ E)) ≤
      ∑ u ∈ C, Module.finrank ℝ (S u) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biSup_insert_eq (S := S), Finset.sum_insert ha]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ u ∈ s, S u)
    omega

private lemma finrank_biSup_eq_sum_of_iSupIndep {ι : Type*} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : ι → Submodule ℝ E} (hind : iSupIndep S) (C : Finset ι) :
    Module.finrank ℝ (↥(⨆ u ∈ C, S u : Submodule ℝ E)) =
      ∑ u ∈ C, Module.finrank ℝ (S u) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biSup_insert_eq (S := S), Finset.sum_insert ha]
    have hdisj : Disjoint (S a) (⨆ u ∈ s, S u) := by
      have h1 : (⨆ u ∈ s, S u) ≤ ⨆ u ∈ ({a}ᶜ : Set ι), S u := by
        refine iSup₂_le fun u hu ↦ ?_
        have hne : u ≠ a := fun heq ↦ ha (heq ▸ hu)
        exact le_iSup₂ (f := fun v _ ↦ S v) u hne
      have h2 := hind.disjoint_biSup (x := a) (y := ({a}ᶜ : Set ι)) (by simp)
      exact h2.mono_right h1
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ u ∈ s, S u)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ih]

private lemma le_mul_ceil_div (a b : ℕ) (hb : 1 ≤ b) :
    a ≤ b * ((a + b - 1) / b) := by
  have hlt := Nat.lt_mul_div_succ (a + b - 1) hb
  rw [mul_add, mul_one] at hlt
  omega

private lemma ceil_div_le_of_le_mul {a b k : ℕ} (hb : 1 ≤ b) (h : a ≤ k * b) :
    (a + b - 1) / b ≤ k := by
  rw [mul_comm] at h
  have hlt : a + b - 1 < b * (k + 1) := by rw [mul_add, mul_one]; omega
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

private lemma ceil_div_nat_eq (a b : ℕ) (hb : 1 ≤ b) :
    Nat.ceil ((a : ℝ) / (b : ℝ)) = (a + b - 1) / b := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hb_pos, mul_comm]
    exact_mod_cast le_mul_ceil_div a b hb
  · have hle : ((Nat.ceil ((a : ℝ) / b) : ℕ) : ℝ) ≥ (a : ℝ) / b := Nat.le_ceil _
    rw [ge_iff_le, div_le_iff₀ hb_pos] at hle
    have hnat : a ≤ Nat.ceil ((a : ℝ) / b) * b := by exact_mod_cast hle
    exact ceil_div_le_of_le_mul hb hnat

/-- **Corollary 2.3 (`cor:core`, general envelope eq. `eq:coreenvelope`).**
$\max\{r_{\max}, c + \lceil (R - c)/K \rceil\} \le p^*(K) \le c + M_K(g)$. -/
theorem exactFrontier_core_envelope {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) :
    let c := Module.finrank ℝ (commonCore T)
    let R := stackedRank T Finset.univ
    let r_max := (Finset.univ : Finset ι).sup (fun u ↦ taskRank (T u))
    let g := fun u ↦ Module.finrank ℝ (quotientInnovation T u)
    max r_max (c + Nat.ceil (((R : ℝ) - c) / K)) ≤ exactFrontier T K ∧
      exactFrontier T K ≤ c + makespan g K := by
  classical
  intro c R r_max g
  have hc_le_R : c ≤ R := by
    have h := stackedRank_eq_finrank_commonCore_add_biSup T
      (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
    change R = c + _ at h; omega
  have hceil : Nat.ceil (((R : ℝ) - c) / K) = (R - c + K - 1) / K := by
    rw [← Nat.cast_sub hc_le_R]
    exact ceil_div_nat_eq (R - c) K hK
  obtain ⟨P_opt, hP_card, hP_sup⟩ := exists_finpartition_exactFrontier T hK
  have hr_max : r_max ≤ exactFrontier T K := by
    refine Finset.sup_le fun u _ ↦ ?_
    obtain ⟨C, hC, huC⟩ := P_opt.exists_mem (Finset.mem_univ u)
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P_opt.ne_bot hC)
    have hr_le : taskRank (T u) ≤ stackedRank T C := by
      have hg_u := finrank_quotientInnovation_add_finrank_commonCore T u
      have hC_eq := stackedRank_eq_finrank_commonCore_add_biSup T hCne
      have hsub : quotientInnovation T u ≤ ⨆ v ∈ C, quotientInnovation T v :=
        le_biSup (fun v ↦ quotientInnovation T v) huC
      have hfin := Submodule.finrank_mono hsub
      change Module.finrank ℝ (quotientInnovation T u) + c = taskRank (T u) at hg_u
      change stackedRank T C = c + _ at hC_eq
      linarith
    exact hr_le.trans (hP_sup ▸ Finset.le_sup (f := fun C ↦ stackedRank T C) hC)
  have hc_le_front : c ≤ exactFrontier T K := by
    obtain ⟨u₀⟩ := ‹Nonempty ι›
    have h1 := finrank_quotientInnovation_add_finrank_commonCore T u₀
    have h2 : taskRank (T u₀) ≤ r_max :=
      Finset.le_sup (f := fun u ↦ taskRank (T u)) (Finset.mem_univ u₀)
    omega
  have hceil_le : c + Nat.ceil (((R : ℝ) - c) / K) ≤ exactFrontier T K := by
    rw [hceil]
    have hR_eq : R - c = Module.finrank ℝ (↥(⨆ u ∈ (Finset.univ : Finset ι),
        quotientInnovation T u : Submodule ℝ _)) := by
      have h := stackedRank_eq_finrank_commonCore_add_biSup T
        (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
      change R = c + _ at h; omega
    have hsup_eq : (⨆ u ∈ (Finset.univ : Finset ι), quotientInnovation T u) =
        ⨆ C ∈ P_opt.parts, ⨆ u ∈ C, quotientInnovation T u := by
      apply le_antisymm
      · refine iSup₂_le fun u _ ↦ ?_
        obtain ⟨C, hC, huC⟩ := P_opt.exists_mem (Finset.mem_univ u)
        exact (le_biSup (fun v ↦ quotientInnovation T v) huC).trans
          (le_biSup (fun D ↦ ⨆ v ∈ D, quotientInnovation T v) hC)
      · exact iSup₂_le fun C _ ↦ iSup₂_le fun u _ ↦
          le_biSup (fun v ↦ quotientInnovation T v) (Finset.mem_univ u)
    have hR_sum : R - c ≤ ∑ C ∈ P_opt.parts,
        Module.finrank ℝ (↥(⨆ u ∈ C, quotientInnovation T u : Submodule ℝ _)) := by
      rw [hR_eq, hsup_eq]
      exact finrank_biSup_le_sum (fun C ↦ ⨆ u ∈ C, quotientInnovation T u) P_opt.parts
    have hcell_le : ∀ C ∈ P_opt.parts,
        Module.finrank ℝ (↥(⨆ u ∈ C, quotientInnovation T u : Submodule ℝ _)) ≤
          exactFrontier T K - c := fun C hC ↦ by
      have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P_opt.ne_bot hC)
      have h1 := stackedRank_eq_finrank_commonCore_add_biSup T hCne
      have h2 : stackedRank T C ≤ exactFrontier T K :=
        hP_sup ▸ Finset.le_sup (f := fun D ↦ stackedRank T D) hC
      change stackedRank T C = c + _ at h1; omega
    have hmul : R - c ≤ (exactFrontier T K - c) * K := by
      calc R - c ≤ ∑ C ∈ P_opt.parts,
            Module.finrank ℝ (↥(⨆ u ∈ C, quotientInnovation T u : Submodule ℝ _)) := hR_sum
        _ ≤ ∑ _C ∈ P_opt.parts, (exactFrontier T K - c) := Finset.sum_le_sum hcell_le
        _ = P_opt.parts.card * (exactFrontier T K - c) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ K * (exactFrontier T K - c) := Nat.mul_le_mul_right _ hP_card
        _ = (exactFrontier T K - c) * K := mul_comm _ _
    have hdiv : (R - c + K - 1) / K ≤ exactFrontier T K - c :=
      ceil_div_le_of_le_mul hK hmul
    omega
  have hub : exactFrontier T K ≤ c + makespan g K := by
    rw [makespan_def g hK]
    let Mset : Set ℕ := { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι),
      P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ ∑ u ∈ C, g u) = m }
    have hM_ne : Mset.Nonempty := by
      let P0 := Finpartition.indiscrete
        (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset ι) ≠ ⊥)
      exact ⟨P0.parts.sup (fun C ↦ ∑ u ∈ C, g u), P0, by simp [P0, hK], rfl⟩
    have hmin : sInf Mset ∈ Mset := Nat.sInf_mem hM_ne
    rcases hmin with ⟨P, hcard, hsup_m⟩
    rw [← hsup_m]
    refine (exactFrontier_le_iff_finpartition T hK).mpr ⟨P, hcard, fun C hC ↦ ?_⟩
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC)
    rw [stackedRank_eq_finrank_commonCore_add_biSup T hCne]
    have hdim_le : Module.finrank ℝ (↥(⨆ u ∈ C, quotientInnovation T u : Submodule ℝ _)) ≤
        ∑ u ∈ C, g u := finrank_biSup_le_sum (quotientInnovation T) C
    exact Nat.add_le_add_left (hdim_le.trans (Finset.le_sup (f := fun D ↦ ∑ u ∈ D, g u) hC)) c
  exact ⟨max_le hr_max hceil_le, hub⟩

/-- **Proposition 2.4 (`prop:overlap`, bounded-overlap near-tightness).**
$\max\{r_{\max}, c + M_K(g) - \Delta\} \le p^*(K) \le c + M_K(g)$. -/
theorem exactFrontier_overlap_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) :
    let c := Module.finrank ℝ (commonCore T)
    let r_max := (Finset.univ : Finset ι).sup (fun u ↦ taskRank (T u))
    let g := fun u ↦ Module.finrank ℝ (quotientInnovation T u)
    let Δ := overlapDeficit T
    max r_max (c + makespan g K - Δ) ≤ exactFrontier T K ∧
      exactFrontier T K ≤ c + makespan g K := by
  intro c r_max g Δ
  obtain ⟨henv_lb, henv_ub⟩ := exactFrontier_core_envelope T hK
  refine ⟨max_le (le_trans (le_max_left _ _) henv_lb) ?_, henv_ub⟩
  obtain ⟨P_opt, hP_card, hP_sup⟩ := exists_finpartition_exactFrontier T hK
  have hmk_le : makespan g K ≤ P_opt.parts.sup (fun C ↦ ∑ u ∈ C, g u) := by
    rw [makespan_def g hK]
    exact Nat.sInf_le ⟨P_opt, hP_card, rfl⟩
  have hsup_le : P_opt.parts.sup (fun C ↦ ∑ u ∈ C, g u) ≤ exactFrontier T K + Δ - c := by
    refine Finset.sup_le fun C hC ↦ ?_
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P_opt.ne_bot hC)
    have hrank_eq := stackedRank_eq_finrank_commonCore_add_biSup T hCne
    have hrank_le : stackedRank T C ≤ exactFrontier T K :=
      hP_sup ▸ Finset.le_sup (f := fun D ↦ stackedRank T D) hC
    have hΔ : (∑ u ∈ C, g u) - Module.finrank ℝ (↥(⨆ u ∈ C, quotientInnovation T u :
        Submodule ℝ _)) ≤ Δ := by
      rw [show Δ = overlapDeficit T from rfl, overlapDeficit_def]
      exact Finset.le_sup (f := fun D : Finset ι ↦ (∑ u ∈ D, g u) -
        Module.finrank ℝ (↥(⨆ u ∈ D, quotientInnovation T u : Submodule ℝ _)))
        (Finset.mem_univ C)
    change stackedRank T C = c + _ at hrank_eq
    omega
  have hc_le : c ≤ exactFrontier T K := by
    obtain ⟨u₀⟩ := ‹Nonempty ι›
    have h1 := finrank_quotientInnovation_add_finrank_commonCore T u₀
    have h2 : taskRank (T u₀) ≤ r_max :=
      Finset.le_sup (f := fun u ↦ taskRank (T u)) (Finset.mem_univ u₀)
    have h3 : r_max ≤ exactFrontier T K := le_trans (le_max_left _ _) henv_lb
    omega
  omega

/-- **Corollary 2.3 (`cor:core`, direct-sum exactness eq. `eq:weightedcoreexact`).**
Under globally direct quotient innovations $\bigoplus_{u \in \mathcal{U}} \overline{W}_u$,
$p^*(K) = c + M_K(g)$. -/
theorem exactFrontier_eq_commonCore_add_makespan_of_iSupIndep {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (hind : iSupIndep (quotientInnovation T)) {K : ℕ} (hK : 1 ≤ K) :
    exactFrontier T K =
      Module.finrank ℝ (commonCore T) +
        makespan (fun u ↦ Module.finrank ℝ (quotientInnovation T u)) K := by
  have hΔ0 : overlapDeficit T = 0 := by
    rw [overlapDeficit_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C _ ↦ ?_)
    rw [finrank_biSup_eq_sum_of_iSupIndep hind C, Nat.sub_self]
  obtain ⟨hlb, hub⟩ := exactFrontier_overlap_bracket T hK
  rw [hΔ0, Nat.sub_zero] at hlb
  exact le_antisymm hub (le_trans (le_max_right _ _) hlb)

/-- Equal-weight makespan formula: for constant job weight `g₀`,
$M_K(g_0) = g_0 \lceil m/K \rceil$. -/
theorem makespan_const {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (g₀ : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    makespan (fun _ : ι ↦ g₀) K =
      g₀ * Nat.ceil ((Fintype.card ι : ℝ) / K) := by
  classical
  let m := Fintype.card ι
  have hceil : Nat.ceil ((m : ℝ) / K) = (m + K - 1) / K := ceil_div_nat_eq m K hK
  rw [hceil, makespan_def _ hK]
  let P_ind := Finpartition.indiscrete
    (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset ι) ≠ ⊥)
  refine le_antisymm ?_ (le_csInf ⟨_, P_ind, by simp [P_ind, hK], rfl⟩
      fun d ⟨P, hP_card, hP_sup⟩ ↦ ?_)
  · let q := (m + K - 1) / K
    have hm_pos : 1 ≤ m := Fintype.card_pos
    have hq_pos : 1 ≤ q := by
      have : K ≤ m + K - 1 := by omega
      exact Nat.div_pos this hK
    let e := Fintype.equivFin ι
    have hmq : m ≤ q * K := by
      rw [mul_comm]; exact le_mul_ceil_div m K hK
    let a : ι → Fin K := fun u ↦ ⟨(e u).1 / q, by
      have h1 : (e u).1 < m := (e u).2
      exact Nat.div_lt_of_lt_mul (h1.trans_le hmq)⟩
    let P := partitionOfAdvice a
    have hP_card : P.parts.card ≤ K := card_partitionOfAdvice_le a
    calc sInf { d : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι),
          P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ ∑ _u ∈ C, g₀) = d }
        ≤ P.parts.sup (fun C ↦ ∑ _u ∈ C, g₀) :=
          Nat.sInf_le ⟨P, hP_card, rfl⟩
      _ ≤ g₀ * q := ?_
    refine Finset.sup_le fun C hC ↦ ?_
    obtain ⟨_, ⟨j, rfl⟩⟩ := (mem_parts_partitionOfAdvice_iff a C).mp hC
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left g₀ ?_
    have hsub : (Finset.univ.filter fun u : ι ↦ a u = j).image (fun u ↦ (e u).1) ⊆
        Finset.Ico (j.1 * q) ((j.1 + 1) * q) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have haj : (e u).1 / q = j.1 := congrArg Fin.val (Finset.mem_filter.mp hu).2
      rw [Finset.mem_Ico]
      constructor
      · rw [← haj]; exact Nat.div_mul_le_self _ _
      · have hlt := Nat.lt_mul_div_succ (e u).1 hq_pos
        rw [mul_comm] at hlt
        rw [← haj]
        exact hlt
    calc (Finset.univ.filter fun u : ι ↦ a u = j).card
        = ((Finset.univ.filter fun u : ι ↦ a u = j).image (fun u ↦ (e u).1)).card :=
          (Finset.card_image_of_injective _ (fun u v huv ↦ e.injective (Fin.ext huv))).symm
      _ ≤ (Finset.Ico (j.1 * q) ((j.1 + 1) * q)).card := Finset.card_le_card hsub
      _ = q := by rw [Nat.card_Ico]; ring_nf; omega
  · have hsum_card : m = ∑ C ∈ P.parts, C.card := by
      simpa [m] using (P.sum_card_parts : ∑ C ∈ P.parts, C.card = Finset.univ.card).symm
    let cmax := P.parts.sup Finset.card
    have hmc : m ≤ cmax * K := by
      calc m = ∑ C ∈ P.parts, C.card := hsum_card
        _ ≤ ∑ _C ∈ P.parts, cmax := Finset.sum_le_sum fun C hC ↦ Finset.le_sup hC
        _ = P.parts.card * cmax := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ K * cmax := Nat.mul_le_mul_right _ hP_card
        _ = cmax * K := mul_comm _ _
    have hq_le : (m + K - 1) / K ≤ cmax := ceil_div_le_of_le_mul hK hmc
    have hcard_eq : ∃ C ∈ P.parts, C.card = cmax := by
      have hPne : P.parts.Nonempty := by
        obtain ⟨u₀⟩ := ‹Nonempty ι›
        exact ⟨_, (P.exists_mem (Finset.mem_univ u₀)).choose_spec.1⟩
      obtain ⟨Cmax, hCmax, hCeq⟩ := Finset.exists_mem_eq_sup P.parts hPne Finset.card
      exact ⟨Cmax, hCmax, hCeq.symm⟩
    obtain ⟨Cmax, hCmax, hCmax_eq⟩ := hcard_eq
    calc g₀ * ((m + K - 1) / K) ≤ g₀ * cmax := Nat.mul_le_mul_left g₀ hq_le
      _ = ∑ _u ∈ Cmax, g₀ := by rw [← hCmax_eq, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ P.parts.sup (fun C ↦ ∑ _u ∈ C, g₀) :=
          Finset.le_sup (f := fun C ↦ ∑ _u ∈ C, g₀) hCmax
      _ = d := hP_sup

/-- **Corollary 2.3 (`cor:core`, equal-weight closed form eq. `eq:coreexact`).**
When the quotient innovations are globally direct and all have equal dimension `g₀`,
$p^*(K) = c + g_0 \lceil m/K \rceil$. -/
theorem exactFrontier_eq_commonCore_add_const_ceil {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (hind : iSupIndep (quotientInnovation T)) {g₀ : ℕ}
    (hg : ∀ u : ι, Module.finrank ℝ (quotientInnovation T u) = g₀)
    {K : ℕ} (hK : 1 ≤ K) :
    exactFrontier T K =
      Module.finrank ℝ (commonCore T) + g₀ * Nat.ceil ((Fintype.card ι : ℝ) / K) := by
  classical
  rw [exactFrontier_eq_commonCore_add_makespan_of_iSupIndep T hind hK]
  have hfun : (fun u ↦ Module.finrank ℝ (quotientInnovation T u)) = (fun _ : ι ↦ g₀) :=
    funext hg
  rw [hfun, makespan_const g₀ hK]

end CoreAndOverlap

end Papers.arxiv_2609_21523
