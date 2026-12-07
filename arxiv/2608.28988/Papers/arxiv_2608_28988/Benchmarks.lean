module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilin Guan, Shuqing Luo, Pingzhi Li,
   Tianlong Chen, Kaidi Xu, "B$^3$-PWL: GPU-Batched Branch-and-Bound for Piecewise-Linear
   Optimization with SOS2 Constraints", arXiv:2608.28988, https://arxiv.org/abs/2608.28988.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2608_28988.Formulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Problem Families and Worst-Case Slack Feasibility Analysis

Formalization of the three PWL-SOS2 benchmark families and worst-case slack post-processing
analysis from Guan, Luo, Li, Chen, and Xu, *$\mathrm{B}^3$-PWL: GPU-Batched Branch-and-Bound
for Piecewise-Linear Optimization with SOS2 Constraints* (`arXiv:2608.28988`, Appendix G):

1. **Portfolio optimization** (`App. G.1`): `PortfolioInstance`, `PortfolioSolution`,
   `PortfolioInstance.objective`, `PortfolioInstance.IsFeasible`, `PortfolioInstance.toPwlProblem`,
   `portfolio_toPwlProblem_feasible_iff`, `portfolio_toPwlProblem_objective_eq`,
   `portfolio_exists_feasible_iff`, problem-size count identities (`portfolio_var_count`,
   `portfolio_solution_card`, `portfolio_coupling_count`, `portfolio_local_eq_count`), and
   `portfolio_tightBox_no_single_segment`.
2. **Workforce scheduling** (`App. G.2`): `WorkforceInstance`, `WorkforceSolution`,
   `WorkforceInstance.objective`, `WorkforceInstance.IsFeasible`, `WorkforceInstance.toPwlProblem`,
   `workforce_toPwlProblem_feasible_iff`, `workforce_toPwlProblem_objective_eq`,
   `workforce_exists_feasible_iff`, and problem-size count identities (`workforce_var_count`,
   `workforce_solution_card`, `workforce_coupling_count`, `workforce_coupling_card`,
   `workforce_local_eq_count`).
3. **Block-angular resource allocation** (`App. G.3`): `ResourceAllocInstance`,
   `ResourceAllocSolution`, `ResourceAllocInstance.objective`, `ResourceAllocInstance.IsFeasible`,
   `ResourceAllocInstance.toPwlProblem`, `resourceAlloc_toPwlProblem_feasible_iff`,
   `resourceAlloc_toPwlProblem_objective_eq`, `resourceAlloc_exists_feasible_iff`, and problem-size
   count identities (`resourceAlloc_var_count`, `resourceAlloc_solution_card`,
   `resourceAlloc_coupling_count`, `resourceAlloc_local_eq_count`).
4. **Worst-case slack post-processing, counterexample, and sharp repairs** (`App. G.3`, line 440):
   `boxRowMin`, `boxRowMinimizer`, `singleRow_feasible_of_worstCaseSlack`,
   `resourceAlloc_worstCaseSlack_empty_counterexample`, `resourceAlloc_feasible_of_reference_slack`,
   `midpoint_feasible_under_worstCaseSlack_iff`, and `resourceAlloc_feasible_of_uniform_col_sign`.
5. **Intended-domain feasible witnesses**: `strictMono_fin3`, `witnessPortfolioInstance`,
   `witnessPortfolioSol`, `witnessWorkforceInstance`, `witnessWorkforceSol`,
   `witnessResourceAllocInstance`, `witnessResourceAllocSol`.

## Formalization Notes

In Appendix G.3 (line 440), setting each right-hand side to
$c_i = \min_{x \in [\underline{x}, \overline{x}]} A_{i,:} x + s_i$ ($s_i \sim \mathcal{U}(5, 30)$)
guarantees per-row feasibility (`singleRow_feasible_of_worstCaseSlack`), whereas rows with opposing
variable signs can yield an empty joint intersection
(`resourceAlloc_worstCaseSlack_empty_counterexample`).
-/

public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2608_28988

/-! ### Shared Helpers -/

section Helpers

/-- Reindexes a `Fin J`-indexed vector (`2 ≤ J`) onto `Fin ((J - 1) + 1)` for `IsSos2`. -/
@[expose]
def castFinPredSucc {J : ℕ} (hJ : 2 ≤ J) (v : Fin J → ℝ) : Fin ((J - 1) + 1) → ℝ :=
  fun k ↦ v (k.cast (by omega))

/-- Definitional equality for `castFinPredSucc`. -/
lemma castFinPredSucc_def {J : ℕ} (hJ : 2 ≤ J) (v : Fin J → ℝ) :
    castFinPredSucc hJ v = fun k ↦ v (k.cast (by omega)) := rfl

/-- Unfolding equality for `castFinPredSucc`. -/
@[simp, grind =]
lemma castFinPredSucc_apply {J : ℕ} (hJ : 2 ≤ J) (v : Fin J → ℝ) (k : Fin ((J - 1) + 1)) :
    castFinPredSucc hJ v k = v (k.cast (by omega)) := rfl

/-- Inverse reindexing from `Fin ((J - 1) + 1)` back to `Fin J`. -/
@[expose]
def uncastFinPredSucc {J : ℕ} (hJ : 2 ≤ J) (v : Fin ((J - 1) + 1) → ℝ) : Fin J → ℝ :=
  fun k ↦ v (k.cast (by omega))

private lemma sum_castFinPredSucc {J : ℕ} (hJ : 2 ≤ J) (f : Fin J → ℝ) :
    (∑ k : Fin ((J - 1) + 1), f (k.cast (by omega))) = ∑ k : Fin J, f k :=
  Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ f fun _ ↦ rfl

/-- Evaluates a tabular PWL function `{(d k, phi k)}` at `x` via inverse lookup on `d`. -/
@[expose]
noncomputable def pwlTableFunc {J : ℕ} (d phi : Fin J → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ k : Fin J, d k = x then phi h.choose else 0

private lemma pwlTableFunc_apply {J : ℕ} {d phi : Fin J → ℝ} (hd : StrictMono d) (k : Fin J) :
    pwlTableFunc d phi (d k) = phi k := by
  unfold pwlTableFunc; split_ifs with h
  · exact congrArg phi (hd.injective h.choose_spec)
  · exact False.elim (h ⟨k, rfl⟩)

private lemma pwlProblem_table_links_iff {n J K m : ℕ} (P : PwlProblem n J m)
    (hK : 2 ≤ K) (hseg : ∀ j, P.segCount j = K - 1)
    (d phi : Fin J → Fin K → ℝ) (hd : ∀ j, StrictMono (d j))
    (hbp : ∀ j (k : Fin (P.segCount j + 1)),
      P.breakpoints j k = d j (k.cast (by rw [hseg j]; omega)))
    (hfn : ∀ j x, P.funcVal j x = pwlTableFunc (d j) (phi j) x)
    (sol : PwlSolution P) (w : Fin J → ℝ) (hw : ∀ j, sol.x (Fin.castLE P.hJn j) = w j)
    (lam : Fin J → Fin K → ℝ)
    (hlam : ∀ j (k : Fin (P.segCount j + 1)),
      sol.lam j k = lam j (k.cast (by rw [hseg j]; omega))) :
    (P.IsConvexLinkFeasible sol ∧ ∀ j, Optimization.IsSos2 (sol.lam j)) ↔
      ∀ j : Fin J, (∀ k, 0 ≤ lam j k) ∧ (∑ k, lam j k = 1) ∧
        (∑ k, d j k * lam j k = w j) ∧ (∑ k, phi j k * lam j k = sol.z j) ∧
        Optimization.IsSos2 (castFinPredSucc hK (lam j)) := by
  rw [PwlProblem.isConvexLinkFeasible_iff, ← forall_and]
  refine forall_congr' fun j ↦ ?_
  let e : Fin (P.segCount j + 1) ≃ Fin K := (Fin.castOrderIso (by rw [hseg j]; omega)).toEquiv
  let e' : Fin (P.segCount j + 1) ≃ Fin ((K - 1) + 1) := (Fin.castOrderIso (by rw [hseg j])).toEquiv
  have hnn : (∀ k, 0 ≤ sol.lam j k) ↔ ∀ k, 0 ≤ lam j k :=
    e.forall_congr fun k ↦ by rw [hlam j k]; rfl
  have hsum : (∑ k, sol.lam j k = 1) ↔ ∑ k, lam j k = 1 :=
    Fintype.sum_equiv e (sol.lam j) (lam j) (fun k ↦ hlam j k) ▸ Iff.rfl
  have heval : (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j) (sol.lam j) =
      (sol.x (Fin.castLE P.hJn j), sol.z j)) ↔
      ((∑ k, d j k * lam j k = w j) ∧ (∑ k, phi j k * lam j k = sol.z j)) := by
    rw [Optimization.pwlEval_apply, hw j, Prod.ext_iff,
      Fintype.sum_equiv e _ (fun k ↦ d j k * lam j k) (fun k ↦ by rw [hbp j k, hlam j k]; rfl),
      Fintype.sum_equiv e _ (fun k ↦ phi j k * lam j k) (fun k ↦ by
        simp only [PwlProblem.nodeVal_apply, hfn, hbp, pwlTableFunc_apply (hd j), hlam]; rfl)]
  have hsos : Optimization.IsSos2 (sol.lam j) ↔
      Optimization.IsSos2 (castFinPredSucc hK (lam j)) := by
    simp only [Optimization.isSos2_iff]
    exact e'.forall_congr fun i₁ ↦ e'.forall_congr fun i₂ ↦ by
      rw [hlam j i₁, hlam j i₂, e'.injective.ne_iff]; rfl
  rw [hnn, hsum, heval, hsos]; tauto

private lemma pwlSolution_ext {n J m : ℕ} {P : PwlProblem n J m} {s₁ s₂ : PwlSolution P}
    (hx : ∀ i, s₁.x i = s₂.x i) (hz : ∀ j, s₁.z j = s₂.z j)
    (hlam : ∀ j k, s₁.lam j k = s₂.lam j k) : s₁ = s₂ := by
  ext i <;> [exact hx i; exact hz i; exact hlam i _]

/-- Extends an embedding `f : Fin m ↪ Fin n` (`m ≤ n`) to a permutation `Fin n ≃ Fin n` mapping
each `Fin.castLE h p` to `f p`. -/
@[expose]
noncomputable def embeddingExtendEquiv {m n : ℕ} (h : m ≤ n) (f : Fin m ↪ Fin n) :
    Fin n ≃ Fin n := by
  classical
  let g : Fin m ↪ Fin n := Fin.castLEEmb h
  have hcard : Fintype.card ↑(Set.range g)ᶜ = Fintype.card ↑(Set.range f)ᶜ := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_range, Fintype.card_range]
  let eR : Set.range g ≃ Set.range f :=
    (Equiv.ofInjective g g.injective).symm.trans (Equiv.ofInjective f f.injective)
  exact (Equiv.Set.sumCompl (Set.range g)).symm.trans
    ((Equiv.sumCongr eR (Fintype.equivOfCardEq hcard)).trans (Equiv.Set.sumCompl (Set.range f)))

/-- On the prefix `Fin.castLE h p`, `embeddingExtendEquiv h f` evaluates to `f p`. -/
@[simp]
theorem embeddingExtendEquiv_castLE {m n : ℕ} (h : m ≤ n) (f : Fin m ↪ Fin n) (p : Fin m) :
    embeddingExtendEquiv h f (Fin.castLE h p) = f p := by
  classical
  let g : Fin m ↪ Fin n := Fin.castLEEmb h
  change (Equiv.Set.sumCompl (Set.range f))
    (Equiv.sumCongr ((Equiv.ofInjective g g.injective).symm.trans (Equiv.ofInjective f f.injective))
      (Fintype.equivOfCardEq _) ((Equiv.Set.sumCompl (Set.range g)).symm (g p))) = f p
  rw [Equiv.Set.sumCompl_symm_apply_of_mem (⟨p, rfl⟩ : g p ∈ Set.range g)]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply]
  change (Equiv.Set.sumCompl (Set.range f)) (Sum.inl ((Equiv.ofInjective f f.injective)
    ((Equiv.ofInjective g g.injective).symm ((Equiv.ofInjective g g.injective) p)))) = f p
  rw [(Equiv.ofInjective g g.injective).symm_apply_apply p]; rfl

end Helpers

/-! ### 1. Portfolio Benchmark with PWL Transaction Costs -/

section PortfolioBenchmark

/-- Portfolio optimization benchmark instance with `N` assets, `F` risk factors, `S` sectors,
and `J` breakpoints per asset PWL transaction-cost curve. -/
structure PortfolioInstance (N F S J : ℕ) where
  /-- Positivity of sector count `1 ≤ S`. -/
  hS : 1 ≤ S
  /-- Minimum breakpoint count `2 ≤ J` per PWL transaction-cost curve. -/
  hJ : 2 ≤ J
  /-- Expected return `μ_j` for each asset `j`. -/
  mu : Fin N → ℝ
  /-- Positive trade-off weight `γ > 0` on transaction-cost penalties. -/
  gamma : ℝ
  /-- Strict positivity `0 < γ` of the penalty trade-off weight. -/
  hGamma : 0 < gamma
  /-- Global capital budget `C`. -/
  cap : ℝ
  /-- Factor loading matrix `σ_{i,j}` for risk factor `i` and asset `j`. -/
  sigma : Matrix (Fin F) (Fin N) ℝ
  /-- Factor risk budget `B_i^risk` for each risk factor `i`. -/
  riskBudget : Fin F → ℝ
  /-- Sector assignment `s(j) ∈ Fin S` of each asset `j`. -/
  sector : Fin N → Fin S
  /-- Sector exposure cap `B_s^sec` for each sector `s`. -/
  sectorBudget : Fin S → ℝ
  /-- Lower holding bound `lw j` for each asset `j`. -/
  lw : Fin N → ℝ
  /-- Upper holding bound `uw j` for each asset `j`. -/
  uw : Fin N → ℝ
  /-- Box nonemptiness `lw j ≤ uw j` for each asset `j`. -/
  hBox : ∀ j, lw j ≤ uw j
  /-- Holding breakpoints `d_{j,k}` for each asset `j`. -/
  d : Fin N → Fin J → ℝ
  /-- PWL transaction-cost nodal values `φ_{j,k}` for each asset `j`. -/
  phi : Fin N → Fin J → ℝ
  /-- Strict monotonicity of the holding breakpoints `d j` for each asset `j`. -/
  hdMono : ∀ j, StrictMono (d j)
  /-- Left endpoint containment `d j 0 ≤ lw j`. -/
  hdLeft : ∀ j, d j ⟨0, by omega⟩ ≤ lw j
  /-- Right endpoint containment `uw j ≤ d j (J - 1)`. -/
  hdRight : ∀ j, uw j ≤ d j ⟨J - 1, by omega⟩

/-- Primal variable triple `(w, z, λ)` for a portfolio instance `I`. -/
@[ext]
structure PortfolioSolution {N F S J : ℕ} (I : PortfolioInstance N F S J) where
  /-- Asset dollar holding vector `w ∈ ℝ^N`. -/
  w : Fin N → ℝ
  /-- Per-asset PWL transaction-cost variable vector `z ∈ ℝ^N`. -/
  z : Fin N → ℝ
  /-- Per-asset SOS2 convex-combination weights `λ_{j,k}`. -/
  lam : Fin N → Fin J → ℝ

/-- Portfolio objective $-\sum_j \mu_j w_j + \gamma \sum_j z_j$. -/
@[expose]
def PortfolioInstance.objective {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (sol : PortfolioSolution I) : ℝ :=
  -(∑ j : Fin N, I.mu j * sol.w j) + I.gamma * (∑ j : Fin N, sol.z j)

/-- Definitional equality for `PortfolioInstance.objective`. -/
lemma PortfolioInstance.objective_def {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (sol : PortfolioSolution I) :
    I.objective sol = -(∑ j : Fin N, I.mu j * sol.w j) + I.gamma * (∑ j : Fin N, sol.z j) := rfl

/-- Unfolding equality for `PortfolioInstance.objective`. -/
@[simp, grind =]
lemma PortfolioInstance.objective_apply {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (sol : PortfolioSolution I) :
    I.objective sol = -(∑ j : Fin N, I.mu j * sol.w j) + I.gamma * (∑ j : Fin N, sol.z j) := rfl

/-- Global SOS2 feasibility of `sol` for `I : PortfolioInstance N F S J`. -/
@[expose]
def PortfolioInstance.IsFeasible {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (sol : PortfolioSolution I) : Prop :=
  (∑ j, sol.w j) ≤ I.cap ∧ (∀ i, (∑ j, I.sigma i j * sol.w j) ≤ I.riskBudget i) ∧
  (∀ s, (∑ j, if I.sector j = s then sol.w j else 0) ≤ I.sectorBudget s) ∧
  (∀ j, I.lw j ≤ sol.w j ∧ sol.w j ≤ I.uw j) ∧
  ∀ j, (∀ k, 0 ≤ sol.lam j k) ∧ (∑ k, sol.lam j k = 1) ∧
    (∑ k, I.d j k * sol.lam j k = sol.w j) ∧ (∑ k, I.phi j k * sol.lam j k = sol.z j) ∧
    Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam j))

/-- Definitional equality for `PortfolioInstance.IsFeasible`. -/
lemma PortfolioInstance.isFeasible_def {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (sol : PortfolioSolution I) : I.IsFeasible sol = ((∑ j, sol.w j) ≤ I.cap ∧
    (∀ i, (∑ j, I.sigma i j * sol.w j) ≤ I.riskBudget i) ∧
    (∀ s, (∑ j, if I.sector j = s then sol.w j else 0) ≤ I.sectorBudget s) ∧
    (∀ j, I.lw j ≤ sol.w j ∧ sol.w j ≤ I.uw j) ∧
    ∀ j, (∀ k, 0 ≤ sol.lam j k) ∧ (∑ k, sol.lam j k = 1) ∧
      (∑ k, I.d j k * sol.lam j k = sol.w j) ∧ (∑ k, I.phi j k * sol.lam j k = sol.z j) ∧
      Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam j))) := rfl

/-- Unfolding equivalence for `PortfolioInstance.IsFeasible`. -/
@[grind =]
lemma PortfolioInstance.isFeasible_iff {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (sol : PortfolioSolution I) : I.IsFeasible sol ↔ (∑ j, sol.w j) ≤ I.cap ∧
    (∀ i, (∑ j, I.sigma i j * sol.w j) ≤ I.riskBudget i) ∧
    (∀ s, (∑ j, if I.sector j = s then sol.w j else 0) ≤ I.sectorBudget s) ∧
    (∀ j, I.lw j ≤ sol.w j ∧ sol.w j ≤ I.uw j) ∧
    ∀ j, (∀ k, 0 ≤ sol.lam j k) ∧ (∑ k, sol.lam j k = 1) ∧
      (∑ k, I.d j k * sol.lam j k = sol.w j) ∧ (∑ k, I.phi j k * sol.lam j k = sol.z j) ∧
      Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam j)) := by rfl

/-- Coupling constraint matrix row for `PortfolioInstance.toPwlProblem`. -/
@[expose]
def portfolioRow {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (r : Fin (1 + F + S)) (j : Fin N) : ℝ :=
  match finSumFinEquiv.symm r with
  | Sum.inl r1 => match finSumFinEquiv.symm r1 with | Sum.inl _ => 1 | Sum.inr i => I.sigma i j
  | Sum.inr s => if I.sector j = s then 1 else 0

/-- Coupling constraint right-hand side for `PortfolioInstance.toPwlProblem`. -/
@[expose]
def portfolioRhs {N F S J : ℕ} (I : PortfolioInstance N F S J) (r : Fin (1 + F + S)) : ℝ :=
  match finSumFinEquiv.symm r with
  | Sum.inl r1 =>
    match finSumFinEquiv.symm r1 with | Sum.inl _ => I.cap | Sum.inr i => I.riskBudget i
  | Sum.inr s => I.sectorBudget s

/-- Canonical embedding of a `PortfolioInstance N F S J` into `PwlProblem N N (1 + F + S)`. -/
@[expose]
noncomputable def PortfolioInstance.toPwlProblem {N F S J : ℕ}
    (I : PortfolioInstance N F S J) : PwlProblem N N (1 + F + S) where
  hJn := le_rfl; c := fun j ↦ -I.mu j; e := fun _ ↦ I.gamma
  A := Matrix.of (portfolioRow I); G := 0; b := portfolioRhs I; lx := I.lw; ux := I.uw
  segCount := fun _ ↦ J - 1
  breakpoints := fun j k ↦ I.d j (k.cast (by have := I.hJ; omega))
  funcVal := fun j x ↦ pwlTableFunc (I.d j) (I.phi j) x
  hSeg := fun _ ↦ by have := I.hJ; omega
  hMono := fun j a b hab ↦ I.hdMono j hab
  hBox := I.hBox; hEndLeft := I.hdLeft; hEndRight := I.hdRight

/-- Maps a `PortfolioSolution I` to a `PwlSolution I.toPwlProblem`. -/
@[expose]
def PortfolioSolution.toPwlSolution {N F S J : ℕ} {I : PortfolioInstance N F S J}
    (sol : PortfolioSolution I) : PwlSolution I.toPwlProblem where
  x := sol.w; z := sol.z; lam := fun j ↦ castFinPredSucc I.hJ (sol.lam j)

/-- Maps a `PwlSolution I.toPwlProblem` back to a `PortfolioSolution I`. -/
@[expose]
def PortfolioSolution.ofPwlSolution {N F S J : ℕ} {I : PortfolioInstance N F S J}
    (psol : PwlSolution I.toPwlProblem) : PortfolioSolution I where
  w := psol.x; z := psol.z; lam := fun j ↦ uncastFinPredSucc I.hJ (psol.lam j)

private lemma portfolio_linear_rows_iff {N F S J : ℕ} (I : PortfolioInstance N F S J)
    (sol : PortfolioSolution I) :
    (∀ r : Fin (1 + F + S),
      (I.toPwlProblem.A *ᵥ sol.toPwlSolution.x) r +
        (I.toPwlProblem.G *ᵥ sol.toPwlSolution.z) r ≤ I.toPwlProblem.b r) ↔
      ((∑ j : Fin N, sol.w j) ≤ I.cap ∧
        (∀ i : Fin F, (∑ j : Fin N, I.sigma i j * sol.w j) ≤ I.riskBudget i) ∧
        (∀ s : Fin S,
          (∑ j : Fin N, if I.sector j = s then sol.w j else 0) ≤ I.sectorBudget s)) := by
  dsimp [PortfolioInstance.toPwlProblem, PortfolioSolution.toPwlSolution]
  rw [Matrix.zero_mulVec]
  simp only [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [(finSumFinEquiv (m := 1 + F) (n := S)).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Sum.forall]
  rw [(finSumFinEquiv (m := 1) (n := F)).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Sum.forall, Fin.forall_fin_one, and_assoc]
  refine and_congr (by simp [portfolioRow, portfolioRhs])
    (and_congr (forall_congr' fun i ↦ by simp [portfolioRow, portfolioRhs])
      (forall_congr' fun s ↦ ?_))
  have hsum : (∑ x : Fin N, portfolioRow I (finSumFinEquiv (Sum.inr s)) x * sol.w x) =
      ∑ x : Fin N, if I.sector x = s then sol.w x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      simp only [portfolioRow, Equiv.symm_apply_apply]; split_ifs <;> simp
  rw [hsum]; simp [portfolioRhs]

/-- Exact feasibility equivalence between a `PortfolioInstance` and its `PwlProblem` encoding. -/
theorem portfolio_toPwlProblem_feasible_iff {N F S J : ℕ}
    (I : PortfolioInstance N F S J) (sol : PortfolioSolution I) :
    I.IsFeasible sol ↔ I.toPwlProblem.IsSos2Feasible sol.toPwlSolution := by
  rw [PortfolioInstance.isFeasible_iff, PwlProblem.isSos2Feasible_iff,
    PwlProblem.isLinearBoxFeasible_iff]
  have hlin := portfolio_linear_rows_iff I sol
  have hlinks := pwlProblem_table_links_iff I.toPwlProblem I.hJ (fun _ ↦ rfl) I.d I.phi
    I.hdMono (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) sol.toPwlSolution sol.w (fun _ ↦ rfl) sol.lam
    (fun _ _ ↦ rfl)
  change _ ↔ (_ ∧ _) ∧ _
  rw [hlin, hlinks]; dsimp [PortfolioInstance.toPwlProblem, PortfolioSolution.toPwlSolution]; tauto

/-- Exact objective preservation between a `PortfolioInstance` and its `PwlProblem` encoding. -/
theorem portfolio_toPwlProblem_objective_eq {N F S J : ℕ}
    (I : PortfolioInstance N F S J) (sol : PortfolioSolution I) :
    I.objective sol = I.toPwlProblem.objective sol.toPwlSolution := by
  rw [PortfolioInstance.objective_apply, PwlProblem.objective_apply, dotProduct, dotProduct]
  dsimp [PortfolioInstance.toPwlProblem, PortfolioSolution.toPwlSolution]
  simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Existential feasibility equivalence between `PortfolioSolution I` and
`PwlSolution I.toPwlProblem`. -/
theorem portfolio_exists_feasible_iff {N F S J : ℕ} (I : PortfolioInstance N F S J) :
    (∃ sol : PortfolioSolution I, I.IsFeasible sol) ↔
      (∃ psol : PwlSolution I.toPwlProblem, I.toPwlProblem.IsSos2Feasible psol) := by
  refine ⟨fun ⟨sol, h⟩ ↦ ⟨sol.toPwlSolution, (portfolio_toPwlProblem_feasible_iff I sol).mp h⟩,
    fun ⟨psol, h⟩ ↦ ⟨PortfolioSolution.ofPwlSolution psol, ?_⟩⟩
  have heq : (PortfolioSolution.ofPwlSolution psol).toPwlSolution = psol :=
    pwlSolution_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  exact (portfolio_toPwlProblem_feasible_iff I (PortfolioSolution.ofPwlSolution psol)).mpr
    (heq ▸ h)

/-- Portfolio variable count identity: `N + N + N * J = N * (J + 2)`. -/
theorem portfolio_var_count (N J : ℕ) : N + N + N * J = N * (J + 2) := by ring

/-- Cardinality of the portfolio variable index space `(Fin N ⊕ Fin N) ⊕ (Fin N × Fin J)`. -/
theorem portfolio_solution_card {N F S J : ℕ} (_I : PortfolioInstance N F S J) :
    Fintype.card ((Fin N ⊕ Fin N) ⊕ (Fin N × Fin J)) = N * (J + 2) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Portfolio coupling constraint count: `1 + F + S`. -/
theorem portfolio_coupling_count (F S : ℕ) :
    Fintype.card (Fin 1 ⊕ Fin F ⊕ Fin S) = 1 + F + S := by
  simp only [Fintype.card_sum, Fintype.card_fin]; ring

/-- Portfolio local PWL equation count: `3 * N`. -/
theorem portfolio_local_eq_count (N : ℕ) : Fintype.card (Fin N × Fin 3) = 3 * N := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Tight-box multi-segment lemma: if `uw j - lw j = (7 / 10) * span` and every adjacent
breakpoint gap `d j (k + 1) - d j k < (7 / 10) * span`, no single segment covers `[lw j, uw j]`. -/
theorem portfolio_tightBox_no_single_segment {N F S J : ℕ}
    (I : PortfolioInstance N F S J) (j : Fin N) (span : ℝ)
    (hWidth : I.uw j - I.lw j = (7 / 10 : ℝ) * span)
    (hGap : ∀ k : Fin (J - 1),
      I.d j (k.succ.cast (by have := I.hJ; omega)) -
        I.d j (k.castSucc.cast (by have := I.hJ; omega)) < (7 / 10 : ℝ) * span) :
    ∀ k : Fin (J - 1),
      ¬ (Set.Icc (I.lw j) (I.uw j) ⊆
        Set.Icc (I.d j (k.castSucc.cast (by have := I.hJ; omega)))
          (I.d j (k.succ.cast (by have := I.hJ; omega)))) := by
  intro k hsub
  have hlo := (hsub (Set.left_mem_Icc.mpr (I.hBox j))).1
  have hhi := (hsub (Set.right_mem_Icc.mpr (I.hBox j))).2
  linarith [hGap k]

end PortfolioBenchmark

/-! ### 2. Workforce Scheduling Benchmark with Overtime Costs -/

section WorkforceBenchmark

/-- Multi-period workforce scheduling benchmark with `W` workers, `P` periods, `T` skills,
and `J` breakpoints per worker-period overtime PWL cost curve. -/
structure WorkforceInstance (W P T J : ℕ) where
  /-- Minimum breakpoint count `2 ≤ J` per overtime PWL cost curve. -/
  hJ : 2 ≤ J
  /-- Skill qualification coefficient `κ_{w,t}` for worker `w` and skill `t`. -/
  kappa : Fin W → Fin T → ℝ
  /-- Minimum effective skill-hours requirement `m_{t,p}` for skill `t` and period `p`. -/
  minHours : Fin T → Fin P → ℝ
  /-- Hourly wage rate `r_w` for worker `w`. -/
  wage : Fin W → ℝ
  /-- Period payroll budget `B_p` for period `p`. -/
  payrollBudget : Fin P → ℝ
  /-- Minimum shift length `lh w` for worker `w`. -/
  lh : Fin W → ℝ
  /-- Maximum shift length `uh w` for worker `w`. -/
  uh : Fin W → ℝ
  /-- Shift-length interval nonemptiness `lh w ≤ uh w` for each worker `w`. -/
  hBox : ∀ w, lh w ≤ uh w
  /-- Assigned-hour breakpoints `d_{w,p,k}` for worker `w` and period `p`. -/
  d : Fin W → Fin P → Fin J → ℝ
  /-- PWL overtime labor cost values `φ_{w,p,k}` for worker `w` and period `p`. -/
  phi : Fin W → Fin P → Fin J → ℝ
  /-- Strict monotonicity of the hour breakpoints `d w p` for each `(w, p)`. -/
  hdMono : ∀ w p, StrictMono (d w p)
  /-- Left endpoint match `d w p 0 = lh w`. -/
  hdLeft : ∀ w p, d w p ⟨0, by omega⟩ = lh w
  /-- Right endpoint match `d w p (J - 1) = uh w`. -/
  hdRight : ∀ w p, d w p ⟨J - 1, by omega⟩ = uh w

/-- Primal variable triple `(h, z, λ)` for a workforce scheduling instance `I`. -/
@[ext]
structure WorkforceSolution {W P T J : ℕ} (I : WorkforceInstance W P T J) where
  /-- Assigned hours `h_{w,p}` for worker `w` in period `p`. -/
  h : Fin W → Fin P → ℝ
  /-- Overtime PWL labor cost `z_{w,p}` for worker `w` in period `p`. -/
  z : Fin W → Fin P → ℝ
  /-- SOS2 convex-combination weights `λ_{w,p,k}` for worker `w` and period `p`. -/
  lam : Fin W → Fin P → Fin J → ℝ

/-- Workforce objective $\sum_{w,p} z_{w,p}$. -/
@[expose]
def WorkforceInstance.objective {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (sol : WorkforceSolution I) : ℝ :=
  ∑ w : Fin W, ∑ p : Fin P, sol.z w p

/-- Definitional equality for `WorkforceInstance.objective`. -/
lemma WorkforceInstance.objective_def {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (sol : WorkforceSolution I) :
    I.objective sol = ∑ w : Fin W, ∑ p : Fin P, sol.z w p := rfl

/-- Unfolding equality for `WorkforceInstance.objective`. -/
@[simp, grind =]
lemma WorkforceInstance.objective_apply {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (sol : WorkforceSolution I) :
    I.objective sol = ∑ w : Fin W, ∑ p : Fin P, sol.z w p := rfl

/-- Global SOS2 feasibility of `sol` for `I : WorkforceInstance W P T J`. -/
@[expose]
def WorkforceInstance.IsFeasible {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (sol : WorkforceSolution I) : Prop :=
  (∀ t p, I.minHours t p ≤ ∑ w, I.kappa w t * sol.h w p) ∧
  (∀ p, (∑ w, I.wage w * sol.h w p) ≤ I.payrollBudget p) ∧
  (∀ w p, I.lh w ≤ sol.h w p ∧ sol.h w p ≤ I.uh w) ∧
  ∀ w p, (∀ k, 0 ≤ sol.lam w p k) ∧ (∑ k, sol.lam w p k = 1) ∧
    (∑ k, I.d w p k * sol.lam w p k = sol.h w p) ∧
    (∑ k, I.phi w p k * sol.lam w p k = sol.z w p) ∧
    Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam w p))

/-- Definitional equality for `WorkforceInstance.IsFeasible`. -/
lemma WorkforceInstance.isFeasible_def {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (sol : WorkforceSolution I) :
    I.IsFeasible sol = ((∀ t p, I.minHours t p ≤ ∑ w, I.kappa w t * sol.h w p) ∧
    (∀ p, (∑ w, I.wage w * sol.h w p) ≤ I.payrollBudget p) ∧
    (∀ w p, I.lh w ≤ sol.h w p ∧ sol.h w p ≤ I.uh w) ∧
    ∀ w p, (∀ k, 0 ≤ sol.lam w p k) ∧ (∑ k, sol.lam w p k = 1) ∧
      (∑ k, I.d w p k * sol.lam w p k = sol.h w p) ∧
      (∑ k, I.phi w p k * sol.lam w p k = sol.z w p) ∧
      Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam w p))) := rfl

/-- Unfolding equivalence for `WorkforceInstance.IsFeasible`. -/
@[grind =]
lemma WorkforceInstance.isFeasible_iff {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (sol : WorkforceSolution I) :
    I.IsFeasible sol ↔ (∀ t p, I.minHours t p ≤ ∑ w, I.kappa w t * sol.h w p) ∧
    (∀ p, (∑ w, I.wage w * sol.h w p) ≤ I.payrollBudget p) ∧
    (∀ w p, I.lh w ≤ sol.h w p ∧ sol.h w p ≤ I.uh w) ∧
    ∀ w p, (∀ k, 0 ≤ sol.lam w p k) ∧ (∑ k, sol.lam w p k = 1) ∧
      (∑ k, I.d w p k * sol.lam w p k = sol.h w p) ∧
      (∑ k, I.phi w p k * sol.lam w p k = sol.z w p) ∧
      Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam w p)) := by rfl

/-- Coupling constraint matrix row for `WorkforceInstance.toPwlProblem`. -/
@[expose]
def workforceRowEntry {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (r : Fin (T * P + P)) (wp : Fin (W * P)) : ℝ :=
  let (w, p') := finProdFinEquiv.symm wp
  match finSumFinEquiv.symm r with
  | Sum.inl tp =>
    if p' = (finProdFinEquiv.symm tp).2 then -I.kappa w (finProdFinEquiv.symm tp).1 else 0
  | Sum.inr p => if p' = p then I.wage w else 0

/-- Canonical embedding of a `WorkforceInstance W P T J` into
`PwlProblem (W * P) (W * P) (T * P + P)`. -/
@[expose]
noncomputable def WorkforceInstance.toPwlProblem {W P T J : ℕ}
    (I : WorkforceInstance W P T J) : PwlProblem (W * P) (W * P) (T * P + P) where
  hJn := le_rfl; c := 0; e := fun _ ↦ 1; A := Matrix.of (workforceRowEntry I); G := 0
  b := fun r ↦ match finSumFinEquiv.symm r with
    | Sum.inl tp => -I.minHours (finProdFinEquiv.symm tp).1 (finProdFinEquiv.symm tp).2
    | Sum.inr p => I.payrollBudget p
  lx := fun wp ↦ I.lh (finProdFinEquiv.symm wp).1
  ux := fun wp ↦ I.uh (finProdFinEquiv.symm wp).1
  segCount := fun _ ↦ J - 1
  breakpoints := fun wp k ↦
    I.d (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2 (k.cast (by have := I.hJ; omega))
  funcVal := fun wp x ↦
    pwlTableFunc (I.d (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2)
      (I.phi (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2) x
  hSeg := fun _ ↦ by have := I.hJ; omega
  hMono := fun wp a b hab ↦
    I.hdMono (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2 hab
  hBox := fun wp ↦ I.hBox (finProdFinEquiv.symm wp).1
  hEndLeft := fun wp ↦ (I.hdLeft (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2).le
  hEndRight := fun wp ↦ (I.hdRight (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2).ge

/-- Maps a `WorkforceSolution I` to a `PwlSolution I.toPwlProblem`. -/
@[expose]
def WorkforceSolution.toPwlSolution {W P T J : ℕ} {I : WorkforceInstance W P T J}
    (sol : WorkforceSolution I) : PwlSolution I.toPwlProblem where
  x := fun wp ↦ sol.h (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2
  z := fun wp ↦ sol.z (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2
  lam := fun wp ↦
    castFinPredSucc I.hJ (sol.lam (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2)

/-- Maps a `PwlSolution I.toPwlProblem` back to a `WorkforceSolution I`. -/
@[expose]
def WorkforceSolution.ofPwlSolution {W P T J : ℕ} {I : WorkforceInstance W P T J}
    (psol : PwlSolution I.toPwlProblem) : WorkforceSolution I where
  h := fun w p ↦ psol.x (finProdFinEquiv (w, p))
  z := fun w p ↦ psol.z (finProdFinEquiv (w, p))
  lam := fun w p ↦ uncastFinPredSucc I.hJ (psol.lam (finProdFinEquiv (w, p)))

private lemma workforce_linear_rows_iff {W P T J : ℕ} (I : WorkforceInstance W P T J)
    (sol : WorkforceSolution I) :
    (∀ r : Fin (T * P + P),
      (I.toPwlProblem.A *ᵥ sol.toPwlSolution.x) r +
        (I.toPwlProblem.G *ᵥ sol.toPwlSolution.z) r ≤ I.toPwlProblem.b r) ↔
      ((∀ t : Fin T, ∀ p : Fin P, I.minHours t p ≤ ∑ w : Fin W, I.kappa w t * sol.h w p) ∧
        (∀ p : Fin P, (∑ w : Fin W, I.wage w * sol.h w p) ≤ I.payrollBudget p)) := by
  dsimp [WorkforceInstance.toPwlProblem, WorkforceSolution.toPwlSolution]
  rw [Matrix.zero_mulVec]
  simp only [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [(finSumFinEquiv (m := T * P) (n := P)).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Sum.forall]
  rw [(finProdFinEquiv (m := T) (n := P)).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Prod.forall]
  refine and_congr (forall_congr' fun t ↦ forall_congr' fun p ↦ ?_)
    (forall_congr' fun p ↦ ?_)
  · have hsum : (∑ wp : Fin (W * P),
        workforceRowEntry I (finSumFinEquiv (Sum.inl (finProdFinEquiv (t, p)))) wp *
          sol.h (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2) =
        -(∑ w : Fin W, I.kappa w t * sol.h w p) := by
      rw [← (finProdFinEquiv (m := W) (n := P)).sum_comp, Fintype.sum_prod_type,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by
        simp [workforceRowEntry, Equiv.symm_apply_apply, Finset.sum_ite_eq']
    rw [hsum]; simp only [Equiv.symm_apply_apply]; exact neg_le_neg_iff
  · have hsum : (∑ wp : Fin (W * P),
        workforceRowEntry I (finSumFinEquiv (Sum.inr p)) wp *
          sol.h (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2) =
        ∑ w : Fin W, I.wage w * sol.h w p := by
      rw [← (finProdFinEquiv (m := W) (n := P)).sum_comp, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun w _ ↦ by
        simp [workforceRowEntry, Equiv.symm_apply_apply, Finset.sum_ite_eq']
    rw [hsum]; simp

/-- Exact feasibility equivalence between a `WorkforceInstance` and its `PwlProblem` encoding. -/
theorem workforce_toPwlProblem_feasible_iff {W P T J : ℕ}
    (I : WorkforceInstance W P T J) (sol : WorkforceSolution I) :
    I.IsFeasible sol ↔ I.toPwlProblem.IsSos2Feasible sol.toPwlSolution := by
  rw [WorkforceInstance.isFeasible_iff, PwlProblem.isSos2Feasible_iff,
    PwlProblem.isLinearBoxFeasible_iff]
  have hlin := workforce_linear_rows_iff I sol
  have hbox : (∀ wp : Fin (W * P),
      I.toPwlProblem.lx wp ≤ sol.toPwlSolution.x wp ∧
        sol.toPwlSolution.x wp ≤ I.toPwlProblem.ux wp) ↔
      (∀ w : Fin W, ∀ p : Fin P, I.lh w ≤ sol.h w p ∧ sol.h w p ≤ I.uh w) := by
    dsimp [WorkforceInstance.toPwlProblem, WorkforceSolution.toPwlSolution]
    rw [(finProdFinEquiv (m := W) (n := P)).symm.forall_congr_left]
    simp only [Equiv.symm_symm, Prod.forall, Equiv.symm_apply_apply]
  have hlinks := pwlProblem_table_links_iff I.toPwlProblem I.hJ (fun _ ↦ rfl)
    (fun wp ↦ I.d (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2)
    (fun wp ↦ I.phi (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2)
    (fun wp ↦ I.hdMono (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) sol.toPwlSolution
    (fun wp ↦ sol.h (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2) (fun _ ↦ rfl)
    (fun wp ↦ sol.lam (finProdFinEquiv.symm wp).1 (finProdFinEquiv.symm wp).2) (fun _ _ ↦ rfl)
  change _ ↔ (_ ∧ _) ∧ _
  rw [hlin, hbox, hlinks]; dsimp [WorkforceSolution.toPwlSolution]
  rw [(finProdFinEquiv (m := W) (n := P)).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Prod.forall, Equiv.symm_apply_apply]; tauto

/-- Exact objective preservation between a `WorkforceInstance` and its `PwlProblem` encoding. -/
theorem workforce_toPwlProblem_objective_eq {W P T J : ℕ}
    (I : WorkforceInstance W P T J) (sol : WorkforceSolution I) :
    I.objective sol = I.toPwlProblem.objective sol.toPwlSolution := by
  rw [WorkforceInstance.objective_apply, PwlProblem.objective_apply, dotProduct, dotProduct]
  dsimp [WorkforceInstance.toPwlProblem, WorkforceSolution.toPwlSolution]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul]
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.symm.sum_comp]

/-- Existential feasibility equivalence between `WorkforceSolution I` and
`PwlSolution I.toPwlProblem`. -/
theorem workforce_exists_feasible_iff {W P T J : ℕ} (I : WorkforceInstance W P T J) :
    (∃ sol : WorkforceSolution I, I.IsFeasible sol) ↔
      (∃ psol : PwlSolution I.toPwlProblem, I.toPwlProblem.IsSos2Feasible psol) := by
  refine ⟨fun ⟨sol, h⟩ ↦ ⟨sol.toPwlSolution, (workforce_toPwlProblem_feasible_iff I sol).mp h⟩,
    fun ⟨psol, h⟩ ↦ ⟨WorkforceSolution.ofPwlSolution psol, ?_⟩⟩
  have heq : (WorkforceSolution.ofPwlSolution psol).toPwlSolution = psol := by
    refine pwlSolution_ext (fun wp ↦ congrArg psol.x (finProdFinEquiv.apply_symm_apply wp))
      (fun wp ↦ congrArg psol.z (finProdFinEquiv.apply_symm_apply wp)) fun wp k ↦ ?_
    dsimp [WorkforceSolution.ofPwlSolution, WorkforceSolution.toPwlSolution,
      WorkforceInstance.toPwlProblem] at k ⊢
    rw [finProdFinEquiv.apply_symm_apply]; rfl
  rw [← heq] at h
  exact (workforce_toPwlProblem_feasible_iff I (WorkforceSolution.ofPwlSolution psol)).mpr h

/-- Workforce variable count identity: `W * P + W * P + W * P * J = W * P * (J + 2)`. -/
theorem workforce_var_count (W P J : ℕ) : W * P + W * P + W * P * J = W * P * (J + 2) := by ring

/-- Cardinality of the workforce variable index space. -/
theorem workforce_solution_card {W P T J : ℕ} (_I : WorkforceInstance W P T J) :
    Fintype.card (((Fin W × Fin P) ⊕ (Fin W × Fin P)) ⊕ (Fin W × Fin P × Fin J)) =
      W * P * (J + 2) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Workforce coupling constraint count: `T * P + P = (T + 1) * P`. -/
theorem workforce_coupling_count (T P : ℕ) : T * P + P = (T + 1) * P := by ring

/-- Cardinality of the workforce coupling constraint index space. -/
theorem workforce_coupling_card (T P : ℕ) :
    Fintype.card ((Fin T × Fin P) ⊕ Fin P) = (T + 1) * P := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Workforce local PWL equation count: `3 * (W * P)`. -/
theorem workforce_local_eq_count (W P : ℕ) :
    Fintype.card ((Fin W × Fin P) × Fin 3) = 3 * (W * P) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

end WorkforceBenchmark

/-! ### 3. Block-Angular Resource Allocation Benchmark with PWL Costs -/

section ResourceAllocBenchmark

/-- Block-angular resource allocation benchmark with `G` product groups of `K` products each
(`N = G * K`), `L` local constraints per group, `M` global constraints, `Npwl` PWL-active
products indexed by `pwlIdx`, and `J` breakpoints per PWL cost curve. -/
structure ResourceAllocInstance (G K L M Npwl J : ℕ) where
  /-- Upper bound `Npwl ≤ G * K` on the number of PWL-active products. -/
  hNpwl : Npwl ≤ G * K
  /-- Minimum breakpoint count `2 ≤ J` per PWL production-cost curve. -/
  hJ : 2 ≤ J
  /-- Injective embedding selecting the `Npwl` PWL-active product indices. -/
  pwlIdx : Fin Npwl ↪ Fin (G * K)
  /-- Local block constraint matrices `A_g^loc ∈ ℝ^(L × K)` for each product group `g`. -/
  aLoc : Fin G → Matrix (Fin L) (Fin K) ℝ
  /-- Local capacity bounds `c_{g,r}^loc` for group `g` and local constraint `r`. -/
  cLoc : Fin G → Fin L → ℝ
  /-- Global coupling matrix `A^glob ∈ ℝ^(M × G*K)` across all products. -/
  aGlob : Matrix (Fin M) (Fin (G * K)) ℝ
  /-- Global capacity bounds `c_m^glob` for global constraint `m`. -/
  cGlob : Fin M → ℝ
  /-- Production lower bounds `lx j` for each product `j`. -/
  lx : Fin (G * K) → ℝ
  /-- Production upper bounds `ux j` for each product `j`. -/
  ux : Fin (G * K) → ℝ
  /-- Box nonemptiness `lx j ≤ ux j` for each product `j`. -/
  hBox : ∀ j, lx j ≤ ux j
  /-- Production breakpoints `d_{p,k}` for each PWL-active product `p`. -/
  d : Fin Npwl → Fin J → ℝ
  /-- PWL operating-cost nodal values `φ_{p,k}` for each PWL-active product `p`. -/
  phi : Fin Npwl → Fin J → ℝ
  /-- Strict monotonicity of the breakpoints `d p` for each PWL-active product `p`. -/
  hdMono : ∀ p, StrictMono (d p)
  /-- Left endpoint containment `d p 0 ≤ lx (pwlIdx p)`. -/
  hdLeft : ∀ p, d p ⟨0, by omega⟩ ≤ lx (pwlIdx p)
  /-- Right endpoint containment `ux (pwlIdx p) ≤ d p (J - 1)`. -/
  hdRight : ∀ p, ux (pwlIdx p) ≤ d p ⟨J - 1, by omega⟩

/-- Primal variable triple `(x, z, λ)` for a block-angular resource allocation instance `I`. -/
@[ext]
structure ResourceAllocSolution {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) where
  /-- Production level vector `x ∈ ℝ^(G*K)`. -/
  x : Fin (G * K) → ℝ
  /-- PWL operating cost vector `z ∈ ℝ^Npwl` on active products. -/
  z : Fin Npwl → ℝ
  /-- SOS2 convex-combination weights `λ_{p,k}` on active products. -/
  lam : Fin Npwl → Fin J → ℝ

/-- Resource allocation objective $\sum_{p} z_p$. -/
@[expose]
def ResourceAllocInstance.objective {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) : ℝ :=
  ∑ p : Fin Npwl, sol.z p

/-- Definitional equality for `ResourceAllocInstance.objective`. -/
lemma ResourceAllocInstance.objective_def {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) :
    I.objective sol = ∑ p : Fin Npwl, sol.z p := rfl

/-- Unfolding equality for `ResourceAllocInstance.objective`. -/
@[simp, grind =]
lemma ResourceAllocInstance.objective_apply {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) :
    I.objective sol = ∑ p : Fin Npwl, sol.z p := rfl

/-- Global SOS2 feasibility of `sol` for `I : ResourceAllocInstance G K L M Npwl J`. -/
@[expose]
def ResourceAllocInstance.IsFeasible {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) : Prop :=
  (∀ g r, ((I.aLoc g) *ᵥ (fun k ↦ sol.x (finProdFinEquiv (g, k)))) r ≤ I.cLoc g r) ∧
  (∀ m, (I.aGlob *ᵥ sol.x) m ≤ I.cGlob m) ∧
  (∀ j, I.lx j ≤ sol.x j ∧ sol.x j ≤ I.ux j) ∧
  ∀ p, (∀ k, 0 ≤ sol.lam p k) ∧ (∑ k, sol.lam p k = 1) ∧
    (∑ k, I.d p k * sol.lam p k = sol.x (I.pwlIdx p)) ∧
    (∑ k, I.phi p k * sol.lam p k = sol.z p) ∧
    Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam p))

/-- Definitional equality for `ResourceAllocInstance.IsFeasible`. -/
lemma ResourceAllocInstance.isFeasible_def {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) :
    I.IsFeasible sol = ((∀ g r, ((I.aLoc g) *ᵥ (fun k ↦ sol.x (finProdFinEquiv (g, k)))) r ≤
      I.cLoc g r) ∧ (∀ m, (I.aGlob *ᵥ sol.x) m ≤ I.cGlob m) ∧
    (∀ j, I.lx j ≤ sol.x j ∧ sol.x j ≤ I.ux j) ∧
    ∀ p, (∀ k, 0 ≤ sol.lam p k) ∧ (∑ k, sol.lam p k = 1) ∧
      (∑ k, I.d p k * sol.lam p k = sol.x (I.pwlIdx p)) ∧
      (∑ k, I.phi p k * sol.lam p k = sol.z p) ∧
      Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam p))) := rfl

/-- Unfolding equivalence for `ResourceAllocInstance.IsFeasible`. -/
@[grind =]
lemma ResourceAllocInstance.isFeasible_iff {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) :
    I.IsFeasible sol ↔ (∀ g r, ((I.aLoc g) *ᵥ (fun k ↦ sol.x (finProdFinEquiv (g, k)))) r ≤
      I.cLoc g r) ∧ (∀ m, (I.aGlob *ᵥ sol.x) m ≤ I.cGlob m) ∧
    (∀ j, I.lx j ≤ sol.x j ∧ sol.x j ≤ I.ux j) ∧
    ∀ p, (∀ k, 0 ≤ sol.lam p k) ∧ (∑ k, sol.lam p k = 1) ∧
      (∑ k, I.d p k * sol.lam p k = sol.x (I.pwlIdx p)) ∧
      (∑ k, I.phi p k * sol.lam p k = sol.z p) ∧
      Optimization.IsSos2 (castFinPredSucc I.hJ (sol.lam p)) := by rfl

/-- Unpermuted coupling matrix entry for `ResourceAllocInstance.toPwlProblem`. -/
@[expose]
def resourceAllocUnpermRow {G K L M Npwl J : ℕ} (I : ResourceAllocInstance G K L M Npwl J)
    (row : Fin (G * L + M)) (j : Fin (G * K)) : ℝ :=
  match finSumFinEquiv.symm row with
  | Sum.inl gl =>
    if (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm gl).1
    then I.aLoc (finProdFinEquiv.symm gl).1 (finProdFinEquiv.symm gl).2 (finProdFinEquiv.symm j).2
    else 0
  | Sum.inr m => I.aGlob m j

/-- Canonical embedding of a `ResourceAllocInstance G K L M Npwl J` into
`PwlProblem (G * K) Npwl (G * L + M)`, permuting coordinates so the `Npwl` PWL-active variables
occupy the prefix `Fin.castLE I.hNpwl`. -/
@[expose]
noncomputable def ResourceAllocInstance.toPwlProblem {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) : PwlProblem (G * K) Npwl (G * L + M) :=
  let e := embeddingExtendEquiv I.hNpwl I.pwlIdx
  { hJn := I.hNpwl
    c := 0
    e := fun _ ↦ 1
    A := Matrix.of (fun row i ↦ resourceAllocUnpermRow I row (e i))
    G := 0
    b := fun row ↦ match finSumFinEquiv.symm row with
      | Sum.inl gl => I.cLoc (finProdFinEquiv.symm gl).1 (finProdFinEquiv.symm gl).2
      | Sum.inr m => I.cGlob m
    lx := fun i ↦ I.lx (e i)
    ux := fun i ↦ I.ux (e i)
    segCount := fun _ ↦ J - 1
    breakpoints := fun p k ↦ I.d p (k.cast (by have := I.hJ; omega))
    funcVal := fun p x ↦ pwlTableFunc (I.d p) (I.phi p) x
    hSeg := fun _ ↦ by have := I.hJ; omega
    hMono := fun p a b hab ↦ I.hdMono p hab
    hBox := fun i ↦ I.hBox (e i)
    hEndLeft := fun p ↦ by
      change I.d p ⟨0, by have := I.hJ; omega⟩ ≤ I.lx (e (Fin.castLE I.hNpwl p))
      rw [embeddingExtendEquiv_castLE]; exact I.hdLeft p
    hEndRight := fun p ↦ by
      change I.ux (e (Fin.castLE I.hNpwl p)) ≤ I.d p ⟨J - 1, by have := I.hJ; omega⟩
      rw [embeddingExtendEquiv_castLE]; exact I.hdRight p }

/-- Maps a `ResourceAllocSolution I` to a `PwlSolution I.toPwlProblem`. -/
@[expose]
noncomputable def ResourceAllocSolution.toPwlSolution {G K L M Npwl J : ℕ}
    {I : ResourceAllocInstance G K L M Npwl J} (sol : ResourceAllocSolution I) :
    PwlSolution I.toPwlProblem where
  x := fun i ↦ sol.x (embeddingExtendEquiv I.hNpwl I.pwlIdx i)
  z := sol.z
  lam := fun p ↦ castFinPredSucc I.hJ (sol.lam p)

/-- Maps a `PwlSolution I.toPwlProblem` back to a `ResourceAllocSolution I`. -/
@[expose]
noncomputable def ResourceAllocSolution.ofPwlSolution {G K L M Npwl J : ℕ}
    {I : ResourceAllocInstance G K L M Npwl J} (psol : PwlSolution I.toPwlProblem) :
    ResourceAllocSolution I where
  x := fun j ↦ psol.x ((embeddingExtendEquiv I.hNpwl I.pwlIdx).symm j)
  z := psol.z
  lam := fun p ↦ uncastFinPredSucc I.hJ (psol.lam p)

private lemma resourceAlloc_linear_rows_iff {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) :
    (∀ row : Fin (G * L + M),
      (I.toPwlProblem.A *ᵥ sol.toPwlSolution.x) row +
        (I.toPwlProblem.G *ᵥ sol.toPwlSolution.z) row ≤ I.toPwlProblem.b row) ↔
      ((∀ (g : Fin G) (r : Fin L),
        ((I.aLoc g) *ᵥ (fun k : Fin K ↦ sol.x (finProdFinEquiv (g, k)))) r ≤ I.cLoc g r) ∧
        (∀ m : Fin M, (I.aGlob *ᵥ sol.x) m ≤ I.cGlob m)) := by
  dsimp [ResourceAllocInstance.toPwlProblem, ResourceAllocSolution.toPwlSolution]
  let e := embeddingExtendEquiv I.hNpwl I.pwlIdx
  rw [Matrix.zero_mulVec]
  simp only [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [forall_congr' fun row ↦ by
    rw [Equiv.sum_comp e (fun j ↦ resourceAllocUnpermRow I row j * sol.x j)]]
  rw [(finSumFinEquiv (m := G * L) (n := M)).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Sum.forall]
  rw [(finProdFinEquiv (m := G) (n := L)).symm.forall_congr_left]
  simp only [Equiv.symm_symm, Prod.forall]
  refine and_congr (forall_congr' fun g ↦ forall_congr' fun r ↦ ?_)
    (forall_congr' fun m ↦ ?_)
  · have hsum : (∑ j : Fin (G * K),
        resourceAllocUnpermRow I (finSumFinEquiv (Sum.inl (finProdFinEquiv (g, r)))) j * sol.x j) =
        ∑ k : Fin K, I.aLoc g r k * sol.x (finProdFinEquiv (g, k)) := by
      rw [← (finProdFinEquiv (m := G) (n := K)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [resourceAllocUnpermRow]
      simp only [Equiv.symm_apply_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hsum]; simp
  · have hsum : (∑ j : Fin (G * K),
        resourceAllocUnpermRow I (finSumFinEquiv (Sum.inr m)) j * sol.x j) =
        ∑ j : Fin (G * K), I.aGlob m j * sol.x j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [resourceAllocUnpermRow]
    rw [hsum]; simp

/-- Exact feasibility equivalence between a `ResourceAllocInstance` and its `PwlProblem`
encoding. -/
theorem resourceAlloc_toPwlProblem_feasible_iff {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) :
    I.IsFeasible sol ↔ I.toPwlProblem.IsSos2Feasible sol.toPwlSolution := by
  rw [ResourceAllocInstance.isFeasible_iff, PwlProblem.isSos2Feasible_iff,
    PwlProblem.isLinearBoxFeasible_iff]
  have hlin := resourceAlloc_linear_rows_iff I sol
  have hbox : (∀ i : Fin (G * K),
      I.toPwlProblem.lx i ≤ sol.toPwlSolution.x i ∧
        sol.toPwlSolution.x i ≤ I.toPwlProblem.ux i) ↔
      (∀ j : Fin (G * K), I.lx j ≤ sol.x j ∧ sol.x j ≤ I.ux j) := by
    dsimp [ResourceAllocInstance.toPwlProblem, ResourceAllocSolution.toPwlSolution]
    rw [(embeddingExtendEquiv I.hNpwl I.pwlIdx).forall_congr_left]
    simp only [Equiv.apply_symm_apply]
  have hlinks := pwlProblem_table_links_iff I.toPwlProblem I.hJ (fun _ ↦ rfl) I.d I.phi I.hdMono
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) sol.toPwlSolution (fun p ↦ sol.x (I.pwlIdx p))
    (fun p ↦ congrArg sol.x (embeddingExtendEquiv_castLE I.hNpwl I.pwlIdx p))
    sol.lam (fun _ _ ↦ rfl)
  change _ ↔ (_ ∧ _) ∧ _
  rw [hlin, hbox, hlinks]; tauto

/-- Exact objective preservation between a `ResourceAllocInstance` and its `PwlProblem`
encoding. -/
theorem resourceAlloc_toPwlProblem_objective_eq {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (sol : ResourceAllocSolution I) :
    I.objective sol = I.toPwlProblem.objective sol.toPwlSolution := by
  rw [ResourceAllocInstance.objective_apply I sol,
    PwlProblem.objective_apply I.toPwlProblem sol.toPwlSolution, dotProduct, dotProduct]
  dsimp [ResourceAllocInstance.toPwlProblem, ResourceAllocSolution.toPwlSolution]; simp

/-- Existential feasibility equivalence between `ResourceAllocSolution I` and
`PwlSolution I.toPwlProblem`. -/
theorem resourceAlloc_exists_feasible_iff {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) :
    (∃ sol : ResourceAllocSolution I, I.IsFeasible sol) ↔
      (∃ psol : PwlSolution I.toPwlProblem, I.toPwlProblem.IsSos2Feasible psol) := by
  refine ⟨fun ⟨sol, h⟩ ↦ ⟨sol.toPwlSolution, (resourceAlloc_toPwlProblem_feasible_iff I sol).mp h⟩,
    fun ⟨psol, h⟩ ↦ ⟨ResourceAllocSolution.ofPwlSolution psol, ?_⟩⟩
  have heq : (ResourceAllocSolution.ofPwlSolution psol).toPwlSolution = psol := by
    refine pwlSolution_ext ?_ (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    intro i; exact congrArg psol.x ((embeddingExtendEquiv I.hNpwl I.pwlIdx).symm_apply_apply i)
  rw [← heq] at h
  exact (resourceAlloc_toPwlProblem_feasible_iff I (ResourceAllocSolution.ofPwlSolution psol)).mpr h

/-- Resource allocation variable count identity:
`G * K + Npwl + Npwl * J = G * K + Npwl * (J + 1)`. -/
theorem resourceAlloc_var_count (G K Npwl J : ℕ) :
    G * K + Npwl + Npwl * J = G * K + Npwl * (J + 1) := by ring

/-- Cardinality of the resource allocation variable index space. -/
theorem resourceAlloc_solution_card {G K L M Npwl J : ℕ}
    (_I : ResourceAllocInstance G K L M Npwl J) :
    Fintype.card ((Fin (G * K) ⊕ Fin Npwl) ⊕ (Fin Npwl × Fin J)) =
      G * K + Npwl * (J + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Resource allocation coupling constraint count: `G * L + M`. -/
theorem resourceAlloc_coupling_count (G L M : ℕ) :
    Fintype.card ((Fin G × Fin L) ⊕ Fin M) = G * L + M := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Resource allocation local PWL equation count: `3 * Npwl`. -/
theorem resourceAlloc_local_eq_count (Npwl : ℕ) :
    Fintype.card (Fin Npwl × Fin 3) = 3 * Npwl := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

end ResourceAllocBenchmark

/-! ### 4. Worst-Case Slack Post-Processing, Counterexample, and Sharp Repairs -/

section WorstCaseSlackAnalysis

/-- Row-wise box minimum $\min_{x \in [\ell, u]} \mathrm{row} \cdot x$. -/
@[expose]
noncomputable def boxRowMin {N : ℕ} (row lx ux : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, if 0 ≤ row j then row j * lx j else row j * ux j

/-- Definitional equality for `boxRowMin`. -/
lemma boxRowMin_def {N : ℕ} (row lx ux : Fin N → ℝ) :
    boxRowMin row lx ux = ∑ j : Fin N, if 0 ≤ row j then row j * lx j else row j * ux j := rfl

/-- Unfolding equality for `boxRowMin`. -/
@[simp, grind =]
lemma boxRowMin_apply {N : ℕ} (row lx ux : Fin N → ℝ) :
    boxRowMin row lx ux = ∑ j : Fin N, if 0 ≤ row j then row j * lx j else row j * ux j := rfl

/-- Row-wise box minimizer attaining `boxRowMin row lx ux`. -/
@[expose]
noncomputable def boxRowMinimizer {N : ℕ} (row lx ux : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ if 0 ≤ row j then lx j else ux j

/-- Definitional equality for `boxRowMinimizer`. -/
lemma boxRowMinimizer_def {N : ℕ} (row lx ux : Fin N → ℝ) :
    boxRowMinimizer row lx ux = fun j ↦ if 0 ≤ row j then lx j else ux j := rfl

/-- Unfolding equality for `boxRowMinimizer`. -/
@[simp, grind =]
lemma boxRowMinimizer_apply {N : ℕ} (row lx ux : Fin N → ℝ) (j : Fin N) :
    boxRowMinimizer row lx ux j = if 0 ≤ row j then lx j else ux j := rfl

/-- Every coordinate of `boxRowMinimizer row lx ux` lies inside `[lx j, ux j]` when
`lx j ≤ ux j`. -/
theorem boxRowMinimizer_mem_box {N : ℕ} (row : Fin N → ℝ) {lx ux : Fin N → ℝ}
    (hBox : ∀ j, lx j ≤ ux j) (j : Fin N) :
    lx j ≤ boxRowMinimizer row lx ux j ∧ boxRowMinimizer row lx ux j ≤ ux j := by
  dsimp [boxRowMinimizer]; split_ifs <;> [exact ⟨le_rfl, hBox j⟩; exact ⟨hBox j, le_rfl⟩]

/-- Exact attainment of `boxRowMin` at `boxRowMinimizer`. -/
theorem dotProduct_boxRowMinimizer_eq {N : ℕ} (row lx ux : Fin N → ℝ) :
    dotProduct row (boxRowMinimizer row lx ux) = boxRowMin row lx ux := by
  rw [dotProduct, boxRowMin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [boxRowMinimizer]; split_ifs <;> rfl

/-- Lower-bound optimality of `boxRowMin` over all box-feasible vectors `x ∈ [lx, ux]`. -/
theorem boxRowMin_le_dotProduct {N : ℕ} (row : Fin N → ℝ) {lx ux x : Fin N → ℝ}
    (hx : ∀ j, lx j ≤ x j ∧ x j ≤ ux j) : boxRowMin row lx ux ≤ dotProduct row x := by
  rw [boxRowMin, dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hx j).1 h
  · exact mul_le_mul_of_nonpos_left (hx j).2 (le_of_not_ge h)

/-- Single-row feasibility under worst-case slack: if `c = boxRowMin row lx ux + s` with
`0 ≤ s`, then the single halfspace `{x ∈ [lx, ux] : row ⬝ᵥ x ≤ c}` is nonempty. -/
theorem singleRow_feasible_of_worstCaseSlack {N : ℕ} (row : Fin N → ℝ) {lx ux : Fin N → ℝ}
    (hBox : ∀ j, lx j ≤ ux j) {c s : ℝ} (hc : c = boxRowMin row lx ux + s) (hs : 0 ≤ s) :
    ∃ x : Fin N → ℝ, (∀ j, lx j ≤ x j ∧ x j ≤ ux j) ∧ dotProduct row x ≤ c := by
  refine ⟨boxRowMinimizer row lx ux, boxRowMinimizer_mem_box row hBox, ?_⟩
  rw [dotProduct_boxRowMinimizer_eq, hc]; linarith

/-- Explicit `ResourceAllocInstance 1 1 2 0 1 2` witnessing that row-wise worst-case slack
post-processing $c_i = \min_{x \in [\underline{x}, \overline{x}]} A_{i,:} x + s_i$ with
$s_i \in [5, 30]$ and $A_{i,j} \in [-2, 2]$ on the tight box
$[\underline{x}_0, \overline{x}_0] = [30085/10000, 170015/10000]$ yields nonempty individual rows
yet an empty joint feasible region. -/
@[expose]
noncomputable def counterexampleResourceAllocInstance : ResourceAllocInstance 1 1 2 0 1 2 where
  hNpwl := le_rfl; hJ := le_rfl; pwlIdx := Function.Embedding.refl _
  aLoc := fun _ ↦ ![![2], ![-2]]
  cLoc := fun _ r ↦
    boxRowMin ((![![2], ![-2]] : Matrix (Fin 2) (Fin 1) ℝ) r)
      ![30085 / 10000] ![170015 / 10000] + (![5, 5] : Fin 2 → ℝ) r
  aGlob := 0; cGlob := 0; lx := ![30085 / 10000]; ux := ![170015 / 10000]
  hBox := fun j ↦ by fin_cases j; norm_num
  d := fun _ ↦ ![1 / 100, 20]; phi := fun _ ↦ ![10, 20]
  hdMono := fun _ i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  hdLeft := fun p ↦ by fin_cases p; norm_num
  hdRight := fun p ↦ by fin_cases p; norm_num

/-- Counterexample to joint feasibility under row-wise worst-case slack post-processing:
every individual row of `counterexampleResourceAllocInstance` is box-feasible, yet no box-feasible
`x` satisfies both local rows simultaneously, so the SOS2-PWL feasible set is empty. -/
theorem resourceAlloc_worstCaseSlack_empty_counterexample :
    let I := counterexampleResourceAllocInstance
    (I.lx 0 = (1 / 100 + 20) / 2 - (7 / 20 : ℝ) * (20 - 1 / 100) ∧
      I.ux 0 = (1 / 100 + 20) / 2 + (7 / 20 : ℝ) * (20 - 1 / 100)) ∧
    (I.aLoc 0 0 0 = 2 ∧ I.aLoc 0 1 0 = -2) ∧
    (I.cLoc 0 0 = boxRowMin (I.aLoc 0 0) I.lx I.ux + 5 ∧
      I.cLoc 0 1 = boxRowMin (I.aLoc 0 1) I.lx I.ux + 5) ∧
    (∀ r : Fin 2, ∃ x : Fin 1 → ℝ,
      (∀ j, I.lx j ≤ x j ∧ x j ≤ I.ux j) ∧ ((I.aLoc 0) *ᵥ x) r ≤ I.cLoc 0 r) ∧
    (¬ ∃ x : Fin 1 → ℝ,
      (∀ j, I.lx j ≤ x j ∧ x j ≤ I.ux j) ∧ ∀ r : Fin 2, ((I.aLoc 0) *ᵥ x) r ≤ I.cLoc 0 r) ∧
    (¬ ∃ sol : ResourceAllocSolution I, I.IsFeasible sol) := by
  intro I
  have hc0 : I.cLoc 0 0 = 110170 / 10000 := by
    dsimp [I, counterexampleResourceAllocInstance, boxRowMin]; rw [Fin.sum_univ_one]; norm_num
  have hc1 : I.cLoc 0 1 = -290030 / 10000 := by
    dsimp [I, counterexampleResourceAllocInstance, boxRowMin]; rw [Fin.sum_univ_one]; norm_num
  have hlinInfeas : ∀ x : Fin 1 → ℝ,
      ¬ (∀ r : Fin 2, ((I.aLoc 0) *ᵥ x) r ≤ I.cLoc 0 r) := fun x hrows ↦ by
    have hr0 := hrows 0; have hr1 := hrows 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hc0] at hr0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hc1] at hr1
    change (2 : ℝ) * x 0 ≤ 110170 / 10000 at hr0
    change (-2 : ℝ) * x 0 ≤ -290030 / 10000 at hr1; linarith
  refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun r ↦ ?_, fun ⟨x, _, h⟩ ↦ hlinInfeas x h, ?_⟩
  · dsimp [I, counterexampleResourceAllocInstance]; norm_num
  · dsimp [I, counterexampleResourceAllocInstance]; norm_num
  · exact singleRow_feasible_of_worstCaseSlack (I.aLoc 0 r) I.hBox
      (rfl : I.cLoc 0 r = boxRowMin (I.aLoc 0 r) I.lx I.ux + (![5, 5] : Fin 2 → ℝ) r)
      (by fin_cases r <;> norm_num)
  · rintro ⟨sol, hsol⟩
    refine hlinInfeas sol.x fun r ↦ ?_
    have hgr := hsol.1 0 r
    rwa [show (fun k : Fin 1 ↦ sol.x (finProdFinEquiv (0, k))) = sol.x from
      funext fun k ↦ by rw [Fin.eq_zero k]; rfl] at hgr

/-- Repaired joint-feasibility theorem (reference-point slack post-processing): if a reference
point `x₀ ∈ [lx, ux]` satisfies every local and global constraint, then lifting `x₀` via
adjacent-segment barycentric SOS2 weights produces a globally feasible `ResourceAllocSolution I`. -/
theorem resourceAlloc_feasible_of_reference_slack {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J) (x₀ : Fin (G * K) → ℝ)
    (hx₀Box : ∀ j, I.lx j ≤ x₀ j ∧ x₀ j ≤ I.ux j)
    (hx₀Loc : ∀ (g : Fin G) (r : Fin L),
      ((I.aLoc g) *ᵥ (fun k : Fin K ↦ x₀ (finProdFinEquiv (g, k)))) r ≤ I.cLoc g r)
    (hx₀Glob : ∀ m : Fin M, (I.aGlob *ᵥ x₀) m ≤ I.cGlob m) :
    ∃ sol : ResourceAllocSolution I, I.IsFeasible sol ∧ sol.x = x₀ := by
  classical
  have hJ1 : 0 < J - 1 := by have := I.hJ; omega
  let dP : Fin Npwl → Fin ((J - 1) + 1) → ℝ := fun p k ↦ I.d p (k.cast (by have := I.hJ; omega))
  let phiP : Fin Npwl → Fin ((J - 1) + 1) → ℝ :=
    fun p k ↦ I.phi p (k.cast (by have := I.hJ; omega))
  have hdP : ∀ p, StrictMono (dP p) := fun p a b hab ↦ I.hdMono p hab
  let kP : Fin Npwl → Fin (J - 1) :=
    fun p ↦ Optimization.sos2RepairIndex (dP p) 0 (J - 1) hJ1 le_rfl (x₀ (I.pwlIdx p))
  let lamP : Fin Npwl → Fin ((J - 1) + 1) → ℝ :=
    fun p ↦ Optimization.sos2RepairWeights (dP p) (kP p) (x₀ (I.pwlIdx p))
  have hspec : ∀ p : Fin Npwl,
      dP p (kP p).castSucc ≤ x₀ (I.pwlIdx p) ∧ x₀ (I.pwlIdx p) ≤ dP p (kP p).succ := fun p ↦ by
    have hs := Optimization.sos2RepairIndex_spec (hdP p).monotone 0 (J - 1) hJ1 le_rfl
      (x₀ (I.pwlIdx p))
    have hclip : Optimization.clampToInterval
        (dP p ⟨0, by omega⟩) (dP p ⟨J - 1, by omega⟩) (x₀ (I.pwlIdx p)) = x₀ (I.pwlIdx p) :=
      Optimization.clampToInterval_eq_self
        ⟨(I.hdLeft p).trans (hx₀Box (I.pwlIdx p)).1,
         (hx₀Box (I.pwlIdx p)).2.trans (I.hdRight p)⟩
    rw [hclip] at hs; exact ⟨hs.2.2.1, hs.2.2.2⟩
  let sol : ResourceAllocSolution I :=
    { x := x₀, z := fun p ↦ ∑ k : Fin ((J - 1) + 1), phiP p k * lamP p k
      lam := fun p ↦ uncastFinPredSucc I.hJ (lamP p) }
  refine ⟨sol, ⟨hx₀Loc, hx₀Glob, hx₀Box, fun p ↦ ?_⟩, rfl⟩
  have hdk : dP p (kP p).castSucc < dP p (kP p).succ := hdP p (kP p).castSucc_lt_succ
  refine ⟨fun k ↦
    Optimization.sos2RepairWeights_nonneg hdk (hspec p).1 (hspec p).2 _, ?_, ?_, ?_, ?_⟩
  · rw [← sum_castFinPredSucc I.hJ (sol.lam p)]
    exact Optimization.sum_sos2RepairWeights_eq_one (x₀ (I.pwlIdx p)) hdk.ne
  · rw [← sum_castFinPredSucc I.hJ (fun k ↦ I.d p k * sol.lam p k)]
    exact Optimization.pwlEval_sos2RepairWeights_fst (dP p) (phiP p) (kP p)
      (x₀ (I.pwlIdx p)) hdk.ne
  · rw [← sum_castFinPredSucc I.hJ (fun k ↦ I.phi p k * sol.lam p k)]; rfl
  · exact Optimization.isSos2_sos2RepairWeights (dP p) (kP p) (x₀ (I.pwlIdx p))

/-- Exact midpoint-feasibility characterization under row-wise worst-case slack: when
`c = boxRowMin row lx ux + s`, the box midpoint `xMid j = (lx j + ux j) / 2` satisfies
`dotProduct row xMid ≤ c` if and only if `(1 / 2) * ∑ j, |row j| * (ux j - lx j) ≤ s`. -/
theorem midpoint_feasible_under_worstCaseSlack_iff {N : ℕ} (row lx ux : Fin N → ℝ)
    {c s : ℝ} (hc : c = boxRowMin row lx ux + s) :
    let xMid : Fin N → ℝ := fun j ↦ (lx j + ux j) / 2
    dotProduct row xMid ≤ c ↔ (1 / 2 : ℝ) * ∑ j : Fin N, |row j| * (ux j - lx j) ≤ s := by
  intro xMid
  have hdiff : dotProduct row xMid - boxRowMin row lx ux =
      (1 / 2 : ℝ) * ∑ j : Fin N, |row j| * (ux j - lx j) := by
    rw [dotProduct, boxRowMin, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [xMid]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_nonpos (le_of_not_ge h)]; ring
  rw [hc, ← sub_le_iff_le_add', hdiff]

private lemma dotProduct_boxRowMin_of_colSign {N : ℕ} (row lx ux : Fin N → ℝ)
    (P : Fin N → Prop) [DecidablePred P]
    (hpos : ∀ j, P j → 0 ≤ row j) (hneg : ∀ j, ¬ P j → row j ≤ 0) :
    dotProduct row (fun j ↦ if P j then lx j else ux j) = boxRowMin row lx ux := by
  rw [dotProduct, boxRowMin_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hp ha ha
  · rfl
  · exact False.elim (ha (hpos j hp))
  · have ha0 : row j = 0 := le_antisymm (hneg j hp) ha; simp [ha0]
  · rfl

/-- Repaired joint-feasibility theorem under uniform column signs: if every column `j` has either
all non-negative or all non-positive entries across all local and global rows, then setting every
row right-hand side to its box minimum plus nonnegative slack guarantees a globally feasible
solution `sol`. -/
theorem resourceAlloc_feasible_of_uniform_col_sign {G K L M Npwl J : ℕ}
    (I : ResourceAllocInstance G K L M Npwl J)
    (sLoc : Fin G → Fin L → ℝ) (hsLoc : ∀ g r, 0 ≤ sLoc g r)
    (hcLoc : ∀ g r, I.cLoc g r =
      boxRowMin (I.aLoc g r)
        (fun k ↦ I.lx (finProdFinEquiv (g, k))) (fun k ↦ I.ux (finProdFinEquiv (g, k))) +
      sLoc g r)
    (sGlob : Fin M → ℝ) (hsGlob : ∀ m, 0 ≤ sGlob m)
    (hcGlob : ∀ m, I.cGlob m = boxRowMin (I.aGlob m) I.lx I.ux + sGlob m)
    (hColSign : ∀ j : Fin (G * K),
      ((∀ r : Fin L, 0 ≤ I.aLoc (finProdFinEquiv.symm j).1 r (finProdFinEquiv.symm j).2) ∧
        (∀ m : Fin M, 0 ≤ I.aGlob m j)) ∨
      ((∀ r : Fin L, I.aLoc (finProdFinEquiv.symm j).1 r (finProdFinEquiv.symm j).2 ≤ 0) ∧
        (∀ m : Fin M, I.aGlob m j ≤ 0))) :
    ∃ sol : ResourceAllocSolution I, I.IsFeasible sol := by
  classical
  let isColNonneg : Fin (G * K) → Prop := fun j ↦
    (∀ r : Fin L, 0 ≤ I.aLoc (finProdFinEquiv.symm j).1 r (finProdFinEquiv.symm j).2) ∧
      (∀ m : Fin M, 0 ≤ I.aGlob m j)
  let xStar : Fin (G * K) → ℝ := fun j ↦ if isColNonneg j then I.lx j else I.ux j
  have hxStarBox : ∀ j, I.lx j ≤ xStar j ∧ xStar j ≤ I.ux j := fun j ↦ by
    dsimp [xStar]; split_ifs <;> [exact ⟨le_rfl, I.hBox j⟩; exact ⟨I.hBox j, le_rfl⟩]
  have hxStarGlob : ∀ m : Fin M, (I.aGlob *ᵥ xStar) m ≤ I.cGlob m := fun m ↦ by
    have hdot : (I.aGlob *ᵥ xStar) m = boxRowMin (I.aGlob m) I.lx I.ux :=
      dotProduct_boxRowMin_of_colSign (I.aGlob m) I.lx I.ux isColNonneg (fun j hp ↦ hp.2 m)
        fun j hn ↦ (hColSign j).elim (fun h ↦ False.elim (hn h)) (fun h ↦ h.2 m)
    rw [hdot, hcGlob m]; linarith [hsGlob m]
  have hxStarLoc : ∀ (g : Fin G) (r : Fin L),
      ((I.aLoc g) *ᵥ (fun k : Fin K ↦ xStar (finProdFinEquiv (g, k)))) r ≤ I.cLoc g r :=
    fun g r ↦ by
      have hdot : ((I.aLoc g) *ᵥ (fun k : Fin K ↦ xStar (finProdFinEquiv (g, k)))) r =
          boxRowMin (I.aLoc g r)
            (fun k ↦ I.lx (finProdFinEquiv (g, k))) (fun k ↦ I.ux (finProdFinEquiv (g, k))) :=
        dotProduct_boxRowMin_of_colSign (I.aLoc g r)
          (fun k ↦ I.lx (finProdFinEquiv (g, k))) (fun k ↦ I.ux (finProdFinEquiv (g, k)))
          (fun k ↦ isColNonneg (finProdFinEquiv (g, k)))
          (fun k hp ↦ by have h := hp.1 r; rwa [finProdFinEquiv.symm_apply_apply] at h)
          fun k hn ↦ (hColSign (finProdFinEquiv (g, k))).elim (fun h ↦ False.elim (hn h))
            fun h ↦ by have h' := h.1 r; rwa [finProdFinEquiv.symm_apply_apply] at h'
      rw [hdot, hcLoc g r]; linarith [hsLoc g r]
  obtain ⟨sol, hsol, _⟩ :=
    resourceAlloc_feasible_of_reference_slack I xStar hxStarBox hxStarLoc hxStarGlob
  exact ⟨sol, hsol⟩

end WorstCaseSlackAnalysis

/-! ### 5. Concrete Intended-Domain Non-Vacuous Feasible Witnesses -/

section BenchmarkWitnesses

private lemma strictMono_fin3 {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    StrictMono (![a, b, c] : Fin 3 → ℝ) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp [hab, hbc]

private lemma isSos2_fin3_of_zero {a b c : ℝ} (hac : a = 0 ∨ c = 0) :
    Optimization.IsSos2 (![a, b, c] : Fin 3 → ℝ) := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j <;> simp at hi hj <;> rcases hac with rfl | rfl <;> simp_all

private lemma fin3_pwl_link {d phi : Fin 3 → ℝ} {w z a b c : ℝ} (hac : a = 0 ∨ c = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hd : d 0 * a + d 1 * b + d 2 * c = w) (hphi : phi 0 * a + phi 1 * b + phi 2 * c = z) :
    (∀ k : Fin 3, 0 ≤ (![a, b, c] : Fin 3 → ℝ) k) ∧
      (∑ k : Fin 3, (![a, b, c] : Fin 3 → ℝ) k = 1) ∧
      (∑ k : Fin 3, d k * (![a, b, c] : Fin 3 → ℝ) k = w) ∧
      (∑ k : Fin 3, phi k * (![a, b, c] : Fin 3 → ℝ) k = z) ∧
      Optimization.IsSos2 (![a, b, c] : Fin 3 → ℝ) := by
  refine ⟨fun k ↦ by fin_cases k <;> simp [ha, hb, hc], ?_, ?_, ?_, isSos2_fin3_of_zero hac⟩ <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  exacts [hsum, hd, hphi]

/-- Concrete 2-asset, 1-factor, 2-sector, 3-breakpoint portfolio benchmark instance with tight
boxes `[2, 9]` and `[1, 8]` (width `7 = 0.7 * 10`) and strictly smaller segment widths `3` and
`4`, forcing multi-segment SOS2 exploration. -/
@[expose]
noncomputable def witnessPortfolioInstance : PortfolioInstance 2 1 2 3 where
  hS := by decide
  hJ := by decide
  mu := ![1 / 10, 1 / 5]
  gamma := 1 / 200
  hGamma := by norm_num
  cap := 15
  sigma := ![![1 / 10, 1 / 5]]
  riskBudget := ![3]
  sector := ![0, 1]
  sectorBudget := ![10, 10]
  lw := ![2, 1]
  uw := ![9, 8]
  hBox := fun j ↦ by fin_cases j <;> norm_num
  d := ![![2, 5, 9], ![1, 4, 8]]
  phi := ![![3, 1, 4], ![2, 1, 5]]
  hdMono := fun j ↦ by
    fin_cases j
    · exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
    · exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  hdLeft := fun j ↦ by fin_cases j <;> exact le_rfl
  hdRight := fun j ↦ by fin_cases j <;> exact le_rfl

/-- Concrete SOS2-feasible solution for `witnessPortfolioInstance`. -/
@[expose]
noncomputable def witnessPortfolioSol : PortfolioSolution witnessPortfolioInstance where
  w := ![7 / 2, 6]
  z := ![2, 3]
  lam := ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2]]

/-- Non-vacuity and objective witness for `witnessPortfolioInstance`, together with the tight-box
multi-segment property on both assets. -/
theorem witnessPortfolio_feasible_and_tightBox :
    witnessPortfolioInstance.IsFeasible witnessPortfolioSol ∧
    witnessPortfolioInstance.objective witnessPortfolioSol = -61 / 40 ∧
    (∀ j : Fin 2, ∀ k : Fin 2,
      ¬ (Set.Icc (witnessPortfolioInstance.lw j) (witnessPortfolioInstance.uw j) ⊆
        Set.Icc (witnessPortfolioInstance.d j k.castSucc)
          (witnessPortfolioInstance.d j k.succ))) := by
  refine ⟨⟨?_, fun i ↦ ?_, fun s ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, ?_, fun j ↦ ?_⟩
  · rw [Fin.sum_univ_two]; norm_num [witnessPortfolioInstance, witnessPortfolioSol]
  · fin_cases i; rw [Fin.sum_univ_two]; norm_num [witnessPortfolioInstance, witnessPortfolioSol]
  · fin_cases s <;> rw [Fin.sum_univ_two] <;>
      norm_num [witnessPortfolioInstance, witnessPortfolioSol]
  · fin_cases j <;> norm_num [witnessPortfolioInstance, witnessPortfolioSol]
  · fin_cases j
    · exact fin3_pwl_link (Or.inr rfl) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num [witnessPortfolioInstance, witnessPortfolioSol])
        (by norm_num [witnessPortfolioInstance, witnessPortfolioSol])
    · exact fin3_pwl_link (Or.inl rfl) le_rfl (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [witnessPortfolioInstance, witnessPortfolioSol])
        (by norm_num [witnessPortfolioInstance, witnessPortfolioSol])
  · rw [PortfolioInstance.objective_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [witnessPortfolioInstance, witnessPortfolioSol]
  · exact portfolio_tightBox_no_single_segment witnessPortfolioInstance j 10
      (by fin_cases j <;> norm_num [witnessPortfolioInstance])
      (fun k ↦ by fin_cases j <;> fin_cases k <;> norm_num [witnessPortfolioInstance])

/-- Concrete 2-worker, 2-period, 2-skill, 3-breakpoint workforce scheduling instance. -/
@[expose]
noncomputable def witnessWorkforceInstance : WorkforceInstance 2 2 2 3 where
  hJ := by decide
  kappa := ![![1, 1 / 2], ![1 / 2, 1]]
  minHours := ![![6, 6], ![6, 6]]
  wage := ![20, 30]
  payrollBudget := ![300, 300]
  lh := ![2, 2]
  uh := ![10, 10]
  hBox := fun w ↦ by fin_cases w <;> norm_num
  d := fun _ _ ↦ ![2, 6, 10]
  phi := fun _ _ ↦ ![30, 80, 180]
  hdMono := fun _ _ ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  hdLeft := fun w _ ↦ by fin_cases w <;> rfl
  hdRight := fun w _ ↦ by fin_cases w <;> rfl

/-- Concrete SOS2-feasible workforce schedule for `witnessWorkforceInstance`. -/
@[expose]
noncomputable def witnessWorkforceSol : WorkforceSolution witnessWorkforceInstance where
  h := fun _ _ ↦ 4
  z := fun _ _ ↦ 55
  lam := fun _ _ ↦ ![1 / 2, 1 / 2, 0]

/-- Non-vacuity and objective witness for `witnessWorkforceInstance`. -/
theorem witnessWorkforce_feasible :
    witnessWorkforceInstance.IsFeasible witnessWorkforceSol ∧
    witnessWorkforceInstance.objective witnessWorkforceSol = 220 := by
  refine ⟨⟨fun t p ↦ ?_, fun p ↦ ?_, fun w p ↦ ?_, fun w p ↦ ?_⟩, ?_⟩
  · fin_cases t <;> fin_cases p <;> rw [Fin.sum_univ_two] <;>
      norm_num [witnessWorkforceInstance, witnessWorkforceSol]
  · fin_cases p <;> rw [Fin.sum_univ_two] <;>
      norm_num [witnessWorkforceInstance, witnessWorkforceSol]
  · fin_cases w <;> fin_cases p <;> norm_num [witnessWorkforceInstance, witnessWorkforceSol]
  · exact fin3_pwl_link (Or.inr rfl) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num [witnessWorkforceInstance, witnessWorkforceSol])
      (by norm_num [witnessWorkforceInstance, witnessWorkforceSol])
  · rw [WorkforceInstance.objective_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [witnessWorkforceSol]

/-- Concrete 2-group, 2-product-per-group (`N = 4`), 1-local-row, 1-global-row, 2-PWL-active
resource allocation instance with non-prefix active subset `{1, 2}` and tight active boxes. -/
@[expose]
def witnessResourceAllocInstance : ResourceAllocInstance 2 2 1 1 2 3 where
  hNpwl := by decide
  hJ := by decide
  pwlIdx := ⟨![1, 2], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  aLoc := ![ ![![1, 2]], ![![2, 1]] ]
  cLoc := ![ ![15], ![15] ]
  aGlob := ![![1, 1, 1, 1]]
  cGlob := ![25]
  lx := ![0, 3, 3, 0]
  ux := ![100, 17, 17, 100]
  hBox := fun j ↦ by fin_cases j <;> norm_num
  d := fun _ ↦ ![3, 10, 17]
  phi := fun _ ↦ ![12, 5, 14]
  hdMono := fun _ ↦ Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num
  hdLeft := fun p ↦ by fin_cases p <;> exact le_rfl
  hdRight := fun p ↦ by fin_cases p <;> exact le_rfl

/-- Concrete SOS2-feasible production plan for `witnessResourceAllocInstance`. -/
@[expose]
noncomputable def witnessResourceAllocSol : ResourceAllocSolution witnessResourceAllocInstance where
  x := ![2, 5, 6, 1]
  z := ![10, 9]
  lam := ![![5 / 7, 2 / 7, 0], ![4 / 7, 3 / 7, 0]]

/-- Non-vacuity and objective witness for `witnessResourceAllocInstance`. -/
theorem witnessResourceAlloc_feasible :
    witnessResourceAllocInstance.IsFeasible witnessResourceAllocSol ∧
    witnessResourceAllocInstance.objective witnessResourceAllocSol = 19 := by
  refine ⟨⟨fun g r ↦ ?_, fun m ↦ ?_, fun j ↦ ?_, fun p ↦ ?_⟩, ?_⟩
  · fin_cases g <;> fin_cases r <;>
      (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two];
       norm_num [witnessResourceAllocInstance, witnessResourceAllocSol, finProdFinEquiv])
  · fin_cases m; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    norm_num [witnessResourceAllocInstance, witnessResourceAllocSol]
  · fin_cases j <;> norm_num [witnessResourceAllocInstance, witnessResourceAllocSol]
  · fin_cases p
    · exact fin3_pwl_link (Or.inr rfl) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by change (witnessResourceAllocInstance.d 0 0) * (5 / 7) +
            (witnessResourceAllocInstance.d 0 1) * (2 / 7) +
            (witnessResourceAllocInstance.d 0 2) * 0 = witnessResourceAllocSol.x 1
            norm_num [witnessResourceAllocInstance, witnessResourceAllocSol])
        (by norm_num [witnessResourceAllocInstance, witnessResourceAllocSol])
    · exact fin3_pwl_link (Or.inr rfl) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by change (witnessResourceAllocInstance.d 1 0) * (4 / 7) +
            (witnessResourceAllocInstance.d 1 1) * (3 / 7) +
            (witnessResourceAllocInstance.d 1 2) * 0 = witnessResourceAllocSol.x 2
            norm_num [witnessResourceAllocInstance, witnessResourceAllocSol])
        (by norm_num [witnessResourceAllocInstance, witnessResourceAllocSol])
  · rw [ResourceAllocInstance.objective_apply, Fin.sum_univ_two]
    norm_num [witnessResourceAllocSol]

end BenchmarkWitnesses

end Papers.arxiv_2608_28988
