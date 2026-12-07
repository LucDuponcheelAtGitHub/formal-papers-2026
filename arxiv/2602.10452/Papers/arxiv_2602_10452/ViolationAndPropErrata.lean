module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin
   Bian, Tao Li, "Distributed Online Convex Optimization with Nonseparable Costs and
   Constraints", arXiv:2602.10452, https://arxiv.org/abs/2602.10452. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10452.ProblemAndAlgorithm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Machine-Checked Counterexamples for Cumulative Constraint Violation and Dispersion Contraction

Self-contained, genuine-carrier counterexamples under standard Lean axioms demonstrating exact
discrepancies in Theorem 1 and Proposition 1 of Pan, Lei, Zuo, Bian, and Li (*Distributed Online
Convex Optimization with Nonseparable Costs and Constraints*, `arXiv:2602.10452v2`) while
satisfying every standing regularity, network connectivity, and Slater feasibility assumption of
the paper.

## Main declarations

- `Papers.arxiv_2602_10452.errata_thm1_dual_clipping_linear_ccv`
- `Papers.arxiv_2602_10452.errata_thm1_unclipped_oscillation_linear_ccv`
- `Papers.arxiv_2602_10452.errata_prop1_l1_dispersion_contraction`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.10452v2`):

- Theorem 1 (`\label{thm:violation}`, lines 284–299; Appendix C, lines 547–630):
  `errata_thm1_dual_clipping_linear_ccv`, `errata_thm1_unclipped_oscillation_linear_ccv`.
- Proposition 1 (`\label{cor:global_belief_advantage}`, lines 331–377):
  `errata_prop1_l1_dispersion_contraction`.

## Formalization Notes

All three counterexamples are formalized on canonical carriers (`IsNetworkConsensusMatrix`,
`IsRegularOnlineInstance`, `dopbcPrimalSeq`, `dopbcDualSeq`, `dopbcActionSeq`) satisfying every
standing assumption of `arXiv:2602.10452v2` and compiled without axioms beyond standard Lean
foundations.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_10452

/-! ### 1. Shared Euclidean, Network, and DOPBC Helpers -/

section Helpers

private abbrev Joint1D (N : ℕ) : Type :=
  JointSpace (fun _ : Fin N ↦ 1)

private def boxSet1D (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc a b}

private lemma nonempty_boxSet1D {a b : ℝ} (hab : a ≤ b) : (boxSet1D a b).Nonempty :=
  ⟨WithLp.toLp 2 ![a], ⟨le_rfl, hab⟩⟩

private lemma isClosed_boxSet1D (a b : ℝ) : IsClosed (boxSet1D a b) :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

private lemma convex_boxSet1D (a b : ℝ) : Convex ℝ (boxSet1D a b) := fun _ hx _ hy _ _ hu hv huv ↦
  convex_Icc a b hx hy hu hv huv

private lemma isCompact_boxSet1D (a b : ℝ) : IsCompact (boxSet1D a b) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max |a| |b|)).of_isClosed_subset
    (isClosed_boxSet1D a b) fun z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hz.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hz.2]⟩

private lemma metricProj_boxSet1D {a b : ℝ} (hab : a ≤ b) (z : EuclideanSpace ℝ (Fin 1)) :
    Optimization.metricProj (boxSet1D a b) z = WithLp.toLp 2 ![max (min (z 0) b) a] := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_boxSet1D hab) (isClosed_boxSet1D a b)
    (convex_boxSet1D a b)]
  refine ⟨⟨le_max_right _ _, max_le (min_le_right _ _) hab⟩, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  rcases le_total (z 0) a with hza | haz <;> rcases le_total (z 0) b with hzb | hbz
  · rw [min_eq_left hzb, max_eq_right hza]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hza)
  · have hyb : y 0 = b := le_antisymm hy.2 ((le_antisymm hab (hbz.trans hza)) ▸ hy.1)
    rw [min_eq_right hbz, max_eq_left hab, hyb]; simp
  · rw [min_eq_left hzb, max_eq_left haz]; simp
  · rw [min_eq_right hbz, max_eq_left hab]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hbz)

private lemma diameter_productSet_boxSet1D {N : ℕ} {a b : ℝ} (hab : a ≤ b) :
    ∀ x ∈ Optimization.productSet (fun _ : Fin N ↦ boxSet1D a b),
    ∀ y ∈ Optimization.productSet (fun _ : Fin N ↦ boxSet1D a b),
      ‖x - y‖ ≤ Real.sqrt N * (b - a) := by
  intro x hx y hy
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt N * (b - a)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i : Fin N, ‖x i - y i‖ ^ 2
        ≤ ∑ _ : Fin N, (b - a) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [PiLp.norm_sq_eq_of_L2]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
            PiLp.sub_apply, Real.norm_eq_abs]
          have hxi : a ≤ x i 0 ∧ x i 0 ≤ b := hx i
          have hyi : a ≤ y i 0 ∧ y i 0 ≤ b := hy i
          have habs : |x i 0 - y i 0| ≤ b - a := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (N : ℝ) * (b - a) ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg N) (sub_nonneg.mpr hab))

private noncomputable def completeAvgMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))

private lemma completeAvgMatrix_mem_doublyStochastic {N : ℕ} (hN : 1 ≤ N) :
    completeAvgMatrix N ∈ doublyStochastic ℝ (Fin N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun _ _ ↦ by simp [completeAvgMatrix],
    fun _ ↦ by simp [completeAvgMatrix, mul_inv_cancel₀ hNpos.ne'],
    fun _ ↦ by simp [completeAvgMatrix, mul_inv_cancel₀ hNpos.ne']⟩

private lemma posSemidef_completeAvgMatrix (N : ℕ) : (completeAvgMatrix N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp [completeAvgMatrix]) fun v ↦ ?_
  rw [star_trivial, show v ⬝ᵥ (completeAvgMatrix N *ᵥ v) = (1 / (N : ℝ)) * (∑ i : Fin N, v i) ^ 2
    by simp only [completeAvgMatrix, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]; ring]
  positivity

private lemma secondLargestEigenvalueMax_completeAvgMatrix {N : ℕ} (hN : 2 ≤ N) :
    Optimization.secondLargestEigenvalueMax (completeAvgMatrix N)
      (posSemidef_completeAvgMatrix N).isHermitian = 0 := by
  have hPSD := posSemidef_completeAvgMatrix N
  refine le_antisymm ?_ (Optimization.secondLargestEigenvalueMax_nonneg hPSD)
  let hSh := hPSD.isHermitian
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Optimization.secondLargestEigenvalueMax_def,
    dite_eq_left (by simp [hN] : 2 ≤ Fintype.card (Fin N))]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have htrace : ∑ k : Fin (Fintype.card (Fin N)), hSh.eigenvalues₀ k = 1 := by
    have htr1 : Matrix.trace (completeAvgMatrix N) = 1 := by
      simp [completeAvgMatrix, Matrix.trace, mul_inv_cancel₀ hNne]
    have hsum : ∑ i : Fin N, hSh.eigenvalues i =
        ∑ k : Fin (Fintype.card (Fin N)), hSh.eigenvalues₀ k :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    have htr2 := hSh.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr2
    rw [htr1, hsum] at htr2
    exact htr2.symm
  have hne : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, Fintype.card_pos⟩
  let k₁ : Fin (Fintype.card (Fin N)) := ⟨1, by simp; omega⟩
  have hle_eig0 : 1 ≤ hSh.eigenvalues₀ k₀ := by
    let r : Fin N → ℝ := Matrix.consensusUnitVec (Fin N)
    have hr_dot : r ⬝ᵥ r = 1 := Matrix.consensusUnitVec_dotProduct_self
    have hWr_dot : r ⬝ᵥ (completeAvgMatrix N *ᵥ r) = 1 := by
      have hWr : completeAvgMatrix N *ᵥ r = r := by
        ext i; simp only [completeAvgMatrix, r, Matrix.mulVec, dotProduct, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, mul_one, Matrix.consensusUnitVec_apply, Fintype.card_fin]
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hWr, hr_dot]
    let U : Matrix (Fin N) (Fin N) ℝ := hSh.eigenvectorUnitary
    have hUs : (star U)ᵀ = U := by simp [U, Matrix.star_eq_conjTranspose]
    have hUs2 : Uᵀ = star U := by simp [U, Matrix.star_eq_conjTranspose]
    have hsum_c : ∑ i : Fin N, ((star U *ᵥ r) i) ^ 2 = 1 := by
      have h1 : (star U *ᵥ r) ⬝ᵥ (star U *ᵥ r) = r ⬝ᵥ r := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs, Matrix.mulVec_mulVec,
          ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1.trans hr_dot
    have hdot_spec : r ⬝ᵥ (completeAvgMatrix N *ᵥ r) =
        ∑ i : Fin N, hSh.eigenvalues i * ((star U *ᵥ r) i) ^ 2 := by
      have hspec : completeAvgMatrix N = U * Matrix.diagonal hSh.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hSh.spectral_theorem
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs2]
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    have hbound : ∑ i : Fin N, hSh.eigenvalues i * ((star U *ᵥ r) i) ^ 2 ≤
        hSh.eigenvalues₀ k₀ * ∑ i : Fin N, ((star U *ᵥ r) i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hSh.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)
    rw [hsum_c, mul_one] at hbound; linarith
  have hnonneg : ∀ k : Fin (Fintype.card (Fin N)), 0 ≤ hSh.eigenvalues₀ k := fun k ↦ by
    rw [show hSh.eigenvalues₀ k = hSh.eigenvalues (e k) by
      change hSh.eigenvalues₀ k = hSh.eigenvalues₀ (e.symm (e k)); rw [Equiv.symm_apply_apply]]
    exact hPSD.eigenvalues_nonneg _
  have hsplit := Finset.add_sum_erase Finset.univ hSh.eigenvalues₀ (Finset.mem_univ k₀)
  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase k₀) hSh.eigenvalues₀
    (Finset.mem_erase.mpr ⟨by simp [k₀, k₁, Fin.ext_iff], Finset.mem_univ k₁⟩)
  have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase k₀).erase k₁, hSh.eigenvalues₀ k :=
    Finset.sum_nonneg fun k _ ↦ hnonneg k
  linarith

private lemma isNetworkConsensusMatrix_completeAvgMatrix {N : ℕ} (hN : 2 ≤ N) :
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin N)) (completeAvgMatrix N) 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact ⟨SimpleGraph.connected_top, fun _ _ hij hadj ↦ (hadj hij).elim,
    completeAvgMatrix_mem_doublyStochastic (by omega),
    posSemidef_completeAvgMatrix N,
    (secondLargestEigenvalueMax_completeAvgMatrix hN).le, zero_lt_one⟩

private def linearSum1D {N : ℕ} (c : Fin N → ℝ) (b : ℝ) (x : Joint1D N) : ℝ :=
  (∑ i : Fin N, c i * x i 0) + b

private noncomputable def linearGrad1D {N : ℕ} (c : Fin N → ℝ) : Joint1D N :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 ![c i]

private lemma inner_linearGrad1D {N : ℕ} (c : Fin N → ℝ) (w : Joint1D N) :
    ⟪linearGrad1D c, w⟫_ℝ = ∑ i : Fin N, c i * w i 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.inner_apply]; simp [linearGrad1D, mul_comm]

private lemma hasGradientAt_linearSum1D {N : ℕ} (c : Fin N → ℝ) (b : ℝ) (x : Joint1D N) :
    HasGradientAt (linearSum1D c b) (linearGrad1D c) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show linearSum1D c b =
    fun z : Joint1D N ↦ (innerSL ℝ (linearGrad1D c)) z + b from
      funext fun z ↦ by simp [linearSum1D, inner_linearGrad1D]]
  exact (innerSL ℝ (linearGrad1D c)).hasFDerivAt.add_const b

private lemma gradient_linearSum1D {N : ℕ} (c : Fin N → ℝ) (b : ℝ) (x : Joint1D N) :
    gradient (linearSum1D c b) x = linearGrad1D c :=
  (hasGradientAt_linearSum1D c b x).gradient

private lemma norm_sq_linearGrad1D {N : ℕ} (c : Fin N → ℝ) :
    ‖linearGrad1D c‖ ^ 2 = ∑ i : Fin N, c i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.norm_sq_eq_of_L2]; simp [linearGrad1D]

private lemma convexOn_linearSum1D {N : ℕ} (S : Set (Joint1D N)) (hS : Convex ℝ S)
    (c : Fin N → ℝ) (b : ℝ) : ConvexOn ℝ S (linearSum1D c b) := by
  rw [show linearSum1D c b = fun z : Joint1D N ↦ (innerₗ (Joint1D N) (linearGrad1D c)) z + b from
    funext fun z ↦ by simp [linearSum1D, inner_linearGrad1D]]
  exact ((innerₗ (Joint1D N) (linearGrad1D c)).convexOn hS).add (convexOn_const b hS)

private lemma lipschitzWith_gradient_linearSum1D {N : ℕ} (c : Fin N → ℝ) (b : ℝ) :
    LipschitzWith 0 (gradient (linearSum1D c b)) := by
  rw [show gradient (linearSum1D c b) = fun _ ↦ linearGrad1D c from
    funext (gradient_linearSum1D c b)]
  exact LipschitzWith.const _

private lemma linear1D_props {N : ℕ} (a b : ℝ) (c : Fin N → ℝ) (k₀ : ℝ) :
    let S := Optimization.productSet (fun _ : Fin N ↦ boxSet1D a b)
    let h := linearSum1D c k₀
    ConvexOn ℝ S h ∧ Differentiable ℝ h ∧
      (∀ u, ‖gradient h u‖ ^ 2 = ∑ i : Fin N, c i ^ 2) ∧
      LipschitzWith 0 (gradient h) :=
  ⟨convexOn_linearSum1D _
      (Optimization.convex_productSet fun _ : Fin N ↦ convex_boxSet1D a b) c k₀,
    fun u ↦ (hasGradientAt_linearSum1D c k₀ u).differentiableAt,
    fun u ↦ by rw [gradient_linearSum1D, norm_sq_linearGrad1D],
    lipschitzWith_gradient_linearSum1D c k₀⟩

mutual
  private noncomputable def dopbcP {N m : ℕ}
      (X : ∀ i : Fin N, Set (AgentSpace (fun _ : Fin N ↦ 1) i))
      (f : Joint1D N → ℝ) (g : Joint1D N → EuclideanSpace ℝ (Fin m))
      (W : Matrix (Fin N) (Fin N) ℝ) (α Λ_max : ℝ)
      (x₀ : PiLp 2 fun _ : Fin N ↦ Joint1D N) : ℕ → PiLp 2 fun _ : Fin N ↦ Joint1D N
    | 0 => x₀
    | t + 1 =>
      let xhat := Matrix.kronIdMap W (dopbcP X f g W α Λ_max x₀ t)
      let lamhat := Matrix.kronIdMap W (dopbcD X f g W α Λ_max x₀ t)
      WithLp.toLp 2 fun i ↦ Optimization.metricProj (Optimization.productSet X)
        (xhat i - α • Optimization.blockSingle i (Optimization.blockGradient f i (xhat i) +
          ∑ k : Fin m, lamhat i k • Optimization.blockGradient (fun z ↦ g z k) i (xhat i)))

  private noncomputable def dopbcD {N m : ℕ}
      (X : ∀ i : Fin N, Set (AgentSpace (fun _ : Fin N ↦ 1) i))
      (f : Joint1D N → ℝ) (g : Joint1D N → EuclideanSpace ℝ (Fin m))
      (W : Matrix (Fin N) (Fin N) ℝ) (α Λ_max : ℝ)
      (x₀ : PiLp 2 fun _ : Fin N ↦ Joint1D N) :
      ℕ → PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin m)
    | 0 => 0
    | t + 1 =>
      let xhat := Matrix.kronIdMap W (dopbcP X f g W α Λ_max x₀ t)
      let lamhat := Matrix.kronIdMap W (dopbcD X f g W α Λ_max x₀ t)
      WithLp.toLp 2 fun i ↦ Optimization.metricProj (Optimization.dualBox m Λ_max)
        (lamhat i + α • g (xhat i))
end

private lemma dopbcSeq_eq_dopbcPD {N m : ℕ} {a b : ℝ} (hab : a ≤ b)
    (f : Joint1D N → ℝ) (g : Joint1D N → EuclideanSpace ℝ (Fin m))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α Λ_max : ℝ) {x₀ : PiLp 2 fun _ : Fin N ↦ Joint1D N}
    (hx₀ : x₀ ∈ Optimization.productSet fun _ : Fin N ↦
      jointActionSet (d := fun _ : Fin N ↦ 1) (fun _ ↦ boxSet1D a b))
    (t : ℕ) :
    let X : ∀ i : Fin N, Set (AgentSpace (fun _ : Fin N ↦ 1) i) := fun _ ↦ boxSet1D a b
    dopbcPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀ t =
      dopbcP X f g W α Λ_max x₀ t ∧
    dopbcDualSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀ t =
      dopbcD X f g W α Λ_max x₀ t := by
  intro X
  have hX_ne : ∀ i : Fin N, (X i).Nonempty := fun _ ↦ nonempty_boxSet1D hab
  have hX_cl : ∀ i : Fin N, IsClosed (X i) := fun _ ↦ isClosed_boxSet1D a b
  have hX_cv : ∀ i : Fin N, Convex ℝ (X i) := fun _ ↦ convex_boxSet1D a b
  induction t with
  | zero => exact ⟨dopbcPrimalSeq_zero _ _ _ _ _ _ _, dopbcDualSeq_zero _ _ _ _ _ _ _⟩
  | succ t ih =>
    obtain ⟨ih_p, ih_d⟩ := ih
    have hxhat_mem := dopbcConsensusPrimalSeq_mem hX_ne hX_cl hX_cv
      (fun _ ↦ f) (fun _ ↦ g) hW (fun _ ↦ α) Λ_max hx₀ t
    have hxhat_eq : dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀ t =
        Matrix.kronIdMap W (dopbcP X f g W α Λ_max x₀ t) := by
      rw [dopbcConsensusPrimalSeq_def, consensusPrimal_def, ih_p]
    have hlamhat_eq : dopbcConsensusDualSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀ t =
        Matrix.kronIdMap W (dopbcD X f g W α Λ_max x₀ t) := by
      rw [dopbcConsensusDualSeq_def, consensusDual_def, ih_d]
    refine ⟨?_, ?_⟩
    · rw [dopbcPrimalSeq_succ, dopbcP]
      ext i j r
      dsimp only
      rw [primalBeliefUpdate_eq_metricProj hX_ne hX_cl hX_cv (hxhat_mem i),
        jointActionSet_def, primalPseudoGrad_def, hxhat_eq, hlamhat_eq]
    · rw [dopbcDualSeq_succ, dopbcD]
      ext i k
      dsimp only
      rw [dualBeliefUpdate_def, hxhat_eq, hlamhat_eq]

end Helpers

/-! ### 2. Counterexamples to Theorem 1: Linear Constraint Violation -/

section CounterexampleThm1

private lemma dualClipping_traj {α : ℝ} (hα : 0 ≤ α) :
    let X : ∀ i : Fin 2, Set (AgentSpace (fun _ : Fin 2 ↦ 1) i) := fun _ ↦ boxSet1D 0 1
    let f := linearSum1D (fun _ : Fin 2 ↦ (-1 : ℝ)) 0
    let g : Joint1D 2 → EuclideanSpace ℝ (Fin 1) :=
      fun u ↦ WithLp.toLp 2 ![u 0 0 + u 1 0 - 1]
    let W := completeAvgMatrix 2
    let x₀ : PiLp 2 fun _ : Fin 2 ↦ Joint1D 2 :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    ∀ t : ℕ,
      (∀ i j : Fin 2, (dopbcP X f g W α (1 / 2) x₀ t i) j 0 = 1) ∧
      (∀ i : Fin 2, (dopbcD X f g W α (1 / 2) x₀ t i) 0 ∈ Set.Icc (0 : ℝ) (1 / 2)) := by
  intro X f g W x₀ t
  have hX_prop : ∀ i : Fin 2, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun _ ↦ ⟨nonempty_boxSet1D zero_le_one, isClosed_boxSet1D 0 1, convex_boxSet1D 0 1⟩
  induction t with
  | zero => exact ⟨fun i j ↦ by simp [dopbcP, x₀], fun i ↦ by simp [dopbcD]⟩
  | succ t ih =>
    obtain ⟨ih_p, ih_d⟩ := ih
    set xhat_t := Matrix.kronIdMap W (dopbcP X f g W α (1 / 2) x₀ t)
    set lamhat_t := Matrix.kronIdMap W (dopbcD X f g W α (1 / 2) x₀ t)
    have hxhat : ∀ i j : Fin 2, (xhat_t i j) 0 = 1 := fun i j ↦ by
      change (∑ i' : Fin 2, W i i' • (dopbcP X f g W α (1 / 2) x₀ t i' j)) 0 = 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      rw [ih_p 0 j, ih_p 1 j]; simp [W, completeAvgMatrix]; norm_num
    have hxhat_mem : ∀ i : Fin 2, xhat_t i ∈ Optimization.productSet X := fun i j ↦ by
      change (xhat_t i j) 0 ∈ Set.Icc (0 : ℝ) 1; rw [hxhat i j]; norm_num
    have hlamhat : ∀ i : Fin 2, (lamhat_t i) 0 ∈ Set.Icc (0 : ℝ) (1 / 2) := fun i ↦ by
      have hW0 : W i 0 = 1 / 2 := by simp [W, completeAvgMatrix]
      have hW1 : W i 1 = 1 / 2 := by simp [W, completeAvgMatrix]
      change (∑ i' : Fin 2, W i i' • (dopbcD X f g W α (1 / 2) x₀ t i')) 0 ∈ Set.Icc (0 : ℝ) (1 / 2)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, hW0, hW1]
      exact ⟨by linarith [(ih_d 0).1, (ih_d 1).1], by linarith [(ih_d 0).2, (ih_d 1).2]⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ by
      change Optimization.metricProj (Optimization.dualBox 1 (1 / 2))
        (lamhat_t i + α • g (xhat_t i)) 0 ∈ Set.Icc (0 : ℝ) (1 / 2)
      rw [Optimization.metricProj_dualBox_apply (by norm_num)]
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩⟩
    rw [dopbcP]; simp only
    set d_i := Optimization.blockGradient f i (xhat_t i) +
      ∑ k : Fin 1, lamhat_t i k • Optimization.blockGradient (fun z ↦ g z k) i (xhat_t i)
    have hdi_le : d_i 0 ≤ -(1 / 2 : ℝ) := by
      have hg_eq : (fun z : Joint1D 2 ↦ g z 0) = linearSum1D (fun _ : Fin 2 ↦ (1 : ℝ)) (-1) := by
        ext z; simp [g, linearSum1D, Fin.sum_univ_two, sub_eq_add_neg]
      simp only [d_i, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show Optimization.blockGradient f i
          (xhat_t i) 0 = -1 by simp [f, gradient_linearSum1D, linearGrad1D],
        show Optimization.blockGradient (fun z ↦ g z 0) i (xhat_t i) 0 = 1 by
          rw [hg_eq]; simp [gradient_linearSum1D, linearGrad1D], mul_one]
      linarith [(hlamhat i).2]
    rw [Optimization.metricProj_productSet_sub_blockSingle hX_prop (hxhat_mem i) α i d_i j]
    split_ifs with hji
    · subst hji; rw [metricProj_boxSet1D zero_le_one]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one, hxhat j j]
      rw [min_eq_right (by nlinarith : 1 ≤ 1 - α * d_i 0), max_eq_left zero_le_one]
    · exact hxhat i j

/-- Dual-clipping linear violation counterexample: on `N = 2` agents over `[0, 1]` with dual box
radius `Λ_max = 1 / 2`, complete-graph mixing `W = (1 / 2) • J`, and strict Slater point `0`
(`g 0 0 = -1 < 0`), upper clipping of the dual multipliers keeps all primal iterates at `(1, 1)`,
incurring exact cumulative constraint violation `T` (which at `T = 100, c = 1 / 2` yields
`100 > 5 + 30 √2`). -/
theorem errata_thm1_dual_clipping_linear_ccv :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Set (AgentSpace d i) :=
      fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (0 : ℝ) 1}
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    let D : ℝ := Real.sqrt 2
    let Λ_max : ℝ := 1 / 2
    let G_f : ℝ := Real.sqrt 2
    let G_g : ℝ := Real.sqrt 2
    let L_g : ℝ := Real.sqrt 2
    let f : JointSpace d → ℝ := fun x ↦ -(x 0 0 + x 1 0)
    let g : JointSpace d → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x 0 0 + x 1 0 - 1]
    let x₀ : PiLp 2 fun _ : Fin 2 ↦ JointSpace d :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(1 : ℝ)]
    IsNetworkConsensusMatrix G W 0 ∧
      (∃ hPSD : W.PosSemidef, Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 0) ∧
      (∀ T : ℕ, IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max) ∧
      (∀ k : Fin 1, LipschitzWith ⟨L_g, Real.sqrt_nonneg 2⟩ (gradient fun z ↦ g z k)) ∧
      ((0 : JointSpace d) ∈ jointActionSet X ∧ g 0 0 < 0) ∧
      (∀ T : ℕ, 1 ≤ T → ∀ c : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 →
        let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-c)
        let x := dopbcPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
        let lam := dopbcDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
        let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
        IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max ∧
          (∀ t : ℕ, ∀ i j : Fin 2, (x t i) j 0 = 1 ∧ (lam t i) 0 ≤ 1 / 2) ∧
          cumConstraintViolation (fun _ : Fin T ↦ g) (fun t : Fin T ↦ a t.val) 0 = (T : ℝ) ∧
          (T = 100 → c = 1 / 2 →
            Λ_max * (T : ℝ) ^ c +
                ((L_g * Real.sqrt 2 * (G_f + Λ_max * G_g)) / (1 - 0)) * (T : ℝ) ^ (1 - c) <
              cumConstraintViolation (fun _ : Fin T ↦ g) (fun t : Fin T ↦ a t.val) 0)) := by
  intro d X G W D Λ_max G_f G_g L_g f g x₀
  have hf_eq : f = linearSum1D (fun _ : Fin 2 ↦ (-1 : ℝ)) 0 := by
    ext u; simp [f, linearSum1D, Fin.sum_univ_two]
  have hg_eq : ∀ k : Fin 1, (fun u : JointSpace d ↦ g u k) =
      linearSum1D (fun _ : Fin 2 ↦ (1 : ℝ)) (-1) := fun k ↦ by
    fin_cases k; ext u; simp [g, linearSum1D, Fin.sum_univ_two, sub_eq_add_neg]
  obtain ⟨hf1, hf2, hf3, _⟩ := linear1D_props 0 1 (fun _ : Fin 2 ↦ (-1 : ℝ)) 0
  obtain ⟨hg1, hg2, hg3, hg4⟩ := linear1D_props 0 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (-1)
  have hinst : ∀ T : ℕ, IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max :=
    fun T ↦ ⟨fun _ ↦ nonempty_boxSet1D zero_le_one,
      fun _ ↦ isCompact_boxSet1D 0 1,
      fun _ ↦ convex_boxSet1D 0 1,
      Real.sqrt_nonneg 2,
      fun u hu v hv ↦ by
        rw [jointActionSet_def] at hu hv
        simpa [D] using diameter_productSet_boxSet1D zero_le_one u hu v hv,
      fun _ _ ↦ by rw [jointActionSet_def]; exact hf_eq ▸ hf1,
      fun _ _ k ↦ by rw [jointActionSet_def]; exact (hg_eq k) ▸ hg1,
      fun _ _ z _ ↦ hf_eq ▸ hf2 z,
      fun _ _ k z _ ↦ (hg_eq k) ▸ hg2 z,
      fun _ _ u _ ↦ by
        have hsq : ‖gradient f u‖ ^ 2 = 2 := by rw [hf_eq, hf3 u]; simp
        rw [← Real.sqrt_sq (norm_nonneg _), hsq],
      fun _ _ u _ ↦ by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        have hsq : ‖gradient (fun z ↦ g z 0) u‖ ^ 2 = 2 := by rw [hg_eq 0, hg3 u]; simp
        rw [hsq, Real.sq_sqrt (by norm_num)],
      ⟨Real.sqrt_nonneg 2, Real.sqrt_nonneg 2⟩,
      by norm_num⟩
  refine ⟨isNetworkConsensusMatrix_completeAvgMatrix (by decide),
    ⟨posSemidef_completeAvgMatrix 2, secondLargestEigenvalueMax_completeAvgMatrix (by decide)⟩,
    hinst,
    fun k ↦ (hg_eq k) ▸ hg4.weaken (Subtype.mk_le_mk.mpr (Real.sqrt_nonneg 2)),
    ⟨fun _ ↦ by change (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1; norm_num, by simp [g]⟩,
    fun T _ c _ ↦ ?_⟩
  intro α x lam a
  have hα_nn : 0 ≤ (T : ℝ) ^ (-c) := Real.rpow_nonneg (Nat.cast_nonneg T) (-c)
  have hx0_mem : x₀ ∈ Optimization.productSet fun _ : Fin 2 ↦ jointActionSet X :=
    fun _ _ ↦ by change (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1; norm_num
  have hbridge := dopbcSeq_eq_dopbcPD zero_le_one f g
    (completeAvgMatrix_mem_doublyStochastic (by decide)) ((T : ℝ) ^ (-c)) Λ_max hx0_mem
  have htraj := dualClipping_traj hα_nn
  dsimp only at htraj hbridge
  rw [← hf_eq, show (fun _ : Fin 2 ↦ boxSet1D 0 1) = X from rfl,
    show completeAvgMatrix 2 = W from rfl,
    show (WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 ![(1 : ℝ)]) =
      x₀ from rfl] at htraj
  rw [show (fun _ : Fin 2 ↦ boxSet1D 0 1) = X from rfl,
    show completeAvgMatrix 2 = W from rfl] at hbridge
  have hxp : ∀ t : ℕ, x t = dopbcP X f g W ((T : ℝ) ^ (-c)) Λ_max x₀ t := fun t ↦ (hbridge t).1
  have hlamd : ∀ t : ℕ, lam t = dopbcD X f g W ((T : ℝ) ^ (-c)) Λ_max x₀ t := fun t ↦ (hbridge t).2
  have hterm : ∀ t : ℕ, max (g (a t) 0) 0 = 1 := fun t ↦ by
    have ha_one : ∀ i : Fin 2, (a t i) 0 = 1 := fun i ↦ by
      rw [dopbcActionSeq_apply, dopbcConsensusPrimalSeq_def, consensusPrimal_def]
      change (∑ i' : Fin 2, W i i' • (x t i' i)) 0 = 1
      rw [hxp t]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      rw [(htraj t).1 0 i, (htraj t).1 1 i]; simp [W]; norm_num
    simp only [g, Matrix.cons_val_fin_one, ha_one 0, ha_one 1]; norm_num
  have hccv : cumConstraintViolation (fun _ : Fin T ↦ g) (fun t : Fin T ↦ a t.val) 0 = (T : ℝ) := by
    rw [cumConstraintViolation_apply]; simp_rw [hterm]; simp
  refine ⟨hinst T, fun t i j ↦ ⟨by rw [hxp t]; exact (htraj t).1 i j,
      by rw [hlamd t]; exact ((htraj t).2 i).2⟩,
    hccv, fun hT100 hc12 ↦ ?_⟩
  rw [hccv]; subst hT100 hc12; simp only [Nat.cast_ofNat]
  rw [show (100 : ℝ) ^ (1 / 2 : ℝ) = 10 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num,
    show (100 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 10 by norm_num]
  have hsq2 : Real.sqrt 2 < 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  dsimp only [Λ_max, L_g, G_f, G_g]; nlinarith

mutual
  private noncomputable def oscU (α : ℝ) : ℕ → ℝ
    | 0 => 0
    | t + 1 => oscU α t - (α / 2) * (oscL α t - 1)

  private noncomputable def oscL (α : ℝ) : ℕ → ℝ
    | 0 => 0
    | t + 1 => max (oscL α t + α * oscU α t) 0
end

private lemma osc_alpha_props {T : ℕ} (hT : 1600 ≤ T) :
    let α : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
    (0 : ℝ) < T ∧ Real.sqrt T * α = 1 ∧ (T : ℝ) * α ^ 2 = 1 ∧ 0 < α ∧ α ≤ 1 / 40 := by
  intro α
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrt_alpha : Real.sqrt T * α = 1 := by
    dsimp only [α]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTpos]; norm_num
  have hT_alpha_sq : (T : ℝ) * α ^ 2 = 1 := by
    rw [← Real.sq_sqrt hTpos.le, ← mul_pow, hsqrt_alpha, one_pow]
  have h40 : (40 : ℝ) ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
  exact ⟨hTpos, hsqrt_alpha, hT_alpha_sq, Real.rpow_pos_of_pos hTpos _, by nlinarith⟩

private lemma osc_energy_le {T : ℕ} (hT : 1600 ≤ T) (t : ℕ) (ht : t ≤ T) :
    let α : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
    0 ≤ oscL α t ∧
      1 ≤ 2 * oscU α t ^ 2 + (oscL α t - 1) ^ 2 ∧
      2 * oscU α t ^ 2 + (oscL α t - 1) ^ 2 ≤ 3 := by
  intro α
  have hrec : ∀ s : ℕ, 0 ≤ oscL α s ∧
      1 ≤ 2 * oscU α s ^ 2 + (oscL α s - 1) ^ 2 ∧
      2 * oscU α s ^ 2 + (oscL α s - 1) ^ 2 ≤ (1 + α ^ 2 / 2) ^ s := fun s ↦ by
    induction s with
    | zero => simp [oscU, oscL]
    | succ s ih =>
      obtain ⟨_, ih_lo, ih_hi⟩ := ih
      refine ⟨le_max_right _ _, ?_, ?_⟩
      · rcases le_total (oscL α s + α * oscU α s) 0 with hneg | hpos
        · simp only [oscL, max_eq_right hneg]; nlinarith [sq_nonneg (oscU α (s + 1))]
        · rw [show 2 * oscU α (s + 1) ^ 2 + (oscL α (s + 1) - 1) ^ 2 =
              (1 + α ^ 2 / 2) * (2 * oscU α s ^ 2 + (oscL α s - 1) ^ 2) by
            simp only [oscU, oscL, max_eq_left hpos]; ring]
          nlinarith [sq_nonneg α]
      · have hmax : (oscL α (s + 1) - 1) ^ 2 ≤ (oscL α s - 1 + α * oscU α s) ^ 2 := by
          rcases le_total (oscL α s + α * oscU α s) 0 with hneg | hpos
          · simp only [oscL, max_eq_right hneg]; nlinarith
          · simp only [oscL, max_eq_left hpos]; rw [add_sub_right_comm]
        calc 2 * oscU α (s + 1) ^ 2 + (oscL α (s + 1) - 1) ^ 2
            ≤ (1 + α ^ 2 / 2) * (2 * oscU α s ^ 2 + (oscL α s - 1) ^ 2) := by
              have hU : 2 * oscU α (s + 1) ^ 2 + (oscL α s - 1 + α * oscU α s) ^ 2 =
                  (1 + α ^ 2 / 2) * (2 * oscU α s ^ 2 + (oscL α s - 1) ^ 2) := by
                simp only [oscU]; ring
              linarith
          _ ≤ (1 + α ^ 2 / 2) ^ (s + 1) := by
              rw [pow_succ' (1 + α ^ 2 / 2) s]
              exact mul_le_mul_of_nonneg_left ih_hi (by positivity)
  obtain ⟨h0, hlo, hhi⟩ := hrec t
  obtain ⟨hTpos, _, hT_alpha_sq, _, _⟩ := osc_alpha_props hT
  have hexp1 : 1 + α ^ 2 / 2 ≤ Real.exp (1 / (2 * (T : ℝ))) := by
    rw [show α ^ 2 / 2 = 1 / (2 * (T : ℝ)) by field_simp [hTpos.ne']; linarith, add_comm]
    exact Real.add_one_le_exp _
  have hexpT : (1 + α ^ 2 / 2) ^ t ≤ 3 := by
    calc (1 + α ^ 2 / 2) ^ t
        ≤ (1 + α ^ 2 / 2) ^ T := pow_le_pow_right₀ (by linarith [sq_nonneg α]) ht
      _ ≤ (Real.exp (1 / (2 * (T : ℝ)))) ^ T := pow_le_pow_left₀ (by positivity) hexp1 T
      _ = Real.exp (1 / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hTpos.ne']
      _ ≤ 3 := (Real.exp_le_exp.mpr (by norm_num)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  exact ⟨h0, hlo, hhi.trans hexpT⟩

private lemma osc_traj_eq {T : ℕ} (hT : 1600 ≤ T) :
    let X : ∀ i : Fin 2, Set (AgentSpace (fun _ : Fin 2 ↦ 1) i) := fun _ ↦ boxSet1D (-10) 10
    let f := linearSum1D (fun _ : Fin 2 ↦ -(1 / Real.sqrt 2)) 0
    let g : Joint1D 2 → EuclideanSpace ℝ (Fin 1) :=
      fun u ↦ WithLp.toLp 2 ![(u 0 0 + u 1 0) / Real.sqrt 2]
    let W := completeAvgMatrix 2
    let α : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
    ∀ t ≤ T,
      (∀ i : Fin 2, dopbcD X f g W α 3 0 t i = WithLp.toLp 2 ![oscL α t]) ∧
      (∀ i j : Fin 2,
        (Matrix.kronIdMap W (dopbcP X f g W α 3 0 t) i) j 0 = oscU α t / Real.sqrt 2) := by
  intro X f g W α t ht
  have hX_prop : ∀ i : Fin 2, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun _ ↦ ⟨nonempty_boxSet1D (by norm_num), isClosed_boxSet1D (-10) 10, convex_boxSet1D (-10) 10⟩
  obtain ⟨_, _, _, hα_pos, hα_le⟩ := osc_alpha_props hT
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  induction t with
  | zero =>
    exact ⟨fun i ↦ by ext r; fin_cases r; simp [dopbcD, oscL],
      fun i j ↦ by simp [dopbcP, oscU]⟩
  | succ t ih =>
    obtain ⟨ih_d, ih_hat⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨_, _, hF_hi⟩ := osc_energy_le hT t (Nat.le_of_succ_le ht)
    have hu_abs : -2 ≤ oscU α t ∧ oscU α t ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hl_abs : -2 ≤ oscL α t - 1 ∧ oscL α t - 1 ≤ 2 :=
      ⟨by nlinarith [sq_nonneg (oscU α t)], by nlinarith [sq_nonneg (oscU α t)]⟩
    set xhat_t := Matrix.kronIdMap W (dopbcP X f g W α 3 0 t)
    set lamhat_t := Matrix.kronIdMap W (dopbcD X f g W α 3 0 t)
    have hlamhat : ∀ i : Fin 2, (lamhat_t i) 0 = oscL α t := fun i ↦ by
      change (∑ i' : Fin 2, W i i' • (dopbcD X f g W α 3 0 t i')) 0 = oscL α t
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      rw [ih_d 0, ih_d 1]; simp [W, completeAvgMatrix]; ring
    have hg_xhat : ∀ i : Fin 2, g (xhat_t i) 0 = oscU α t := fun i ↦ by
      simp only [g, Matrix.cons_val_fin_one, ih_hat i 0, ih_hat i 1]
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
    have hdual_lt3 : oscL α t + α * oscU α t ≤ 3 := by
      nlinarith [sq_nonneg (α * (oscL α t - 1) - oscU α t)]
    have hxhat_mem : ∀ i : Fin 2, xhat_t i ∈ Optimization.productSet X := fun i j ↦ by
      change (xhat_t i j) 0 ∈ Set.Icc (-10 : ℝ) 10; rw [ih_hat i j]
      exact ⟨by rw [le_div_iff₀ (by positivity)]; nlinarith,
        by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
    refine ⟨fun i ↦ ?_, fun i₀ j ↦ ?_⟩
    · ext r; fin_cases r
      change Optimization.metricProj (Optimization.dualBox 1 3)
        (lamhat_t i + α • g (xhat_t i)) 0 = oscL α (t + 1)
      rw [Optimization.metricProj_dualBox_apply (by norm_num)]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hlamhat i, hg_xhat i]
      rw [min_eq_left hdual_lt3]; rfl
    · have hp_step : ∀ i : Fin 2, (dopbcP X f g W α 3 0 (t + 1) i) j 0 =
          if j = i then (oscU α t - α * (oscL α t - 1)) / Real.sqrt 2
          else oscU α t / Real.sqrt 2 := fun i ↦ by
        rw [dopbcP]; simp only
        set d_i := Optimization.blockGradient f i (xhat_t i) +
          ∑ k : Fin 1, lamhat_t i k • Optimization.blockGradient (fun z ↦ g z k) i (xhat_t i)
        have hg_eq : (fun z : Joint1D 2 ↦ g z 0) =
            linearSum1D (fun _ : Fin 2 ↦ 1 / Real.sqrt 2) 0 := by
          ext z; simp [g, linearSum1D, Fin.sum_univ_two]; ring
        have hdi : d_i 0 = (oscL α t - 1) / Real.sqrt 2 := by
          have h1 : Optimization.blockGradient f i (xhat_t i) 0 = -(1 / Real.sqrt 2) := by
            simp [f, gradient_linearSum1D, linearGrad1D]
          have h2 : Optimization.blockGradient (fun z ↦ g z 0) i (xhat_t i) 0 =
              1 / Real.sqrt 2 := by rw [hg_eq]; simp [gradient_linearSum1D, linearGrad1D]
          simp only [d_i, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
            Finset.sum_singleton, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, h2, hlamhat i]
          ring
        rw [Optimization.metricProj_productSet_sub_blockSingle hX_prop (hxhat_mem i) α i d_i j]
        split_ifs with hji
        · subst hji; rw [metricProj_boxSet1D (by norm_num)]
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one,
            ih_hat j j, hdi]
          rw [show oscU α t / Real.sqrt 2 - α * ((oscL α t - 1) / Real.sqrt 2) =
              (oscU α t - α * (oscL α t - 1)) / Real.sqrt 2 by ring,
            min_eq_left (by rw [div_le_iff₀ (by positivity)]; nlinarith),
            max_eq_left (by rw [le_div_iff₀ (by positivity)]; nlinarith)]
        · exact ih_hat i j
      rw [Matrix.kronIdMap_apply]
      change (∑ i : Fin 2, W i₀ i • (dopbcP X f g W α 3 0 (t + 1) i j)) 0 =
        oscU α (t + 1) / Real.sqrt 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      rw [hp_step 0, hp_step 1]
      simp only [W, completeAvgMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
        oscU]
      fin_cases j <;> simp <;> ring

private lemma osc_pos_sum_ge_aux {T : ℕ} (hT : 1600 ≤ T) (α : ℝ)
    (hTpos : (0 : ℝ) < T) (hsqrt_alpha : Real.sqrt T * α = 1)
    (hT_alpha_sq : (T : ℝ) * α ^ 2 = 1) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 40)
    (henergy : ∀ t ≤ T, 0 ≤ oscL α t ∧
      1 ≤ 2 * oscU α t ^ 2 + (oscL α t - 1) ^ 2 ∧
      2 * oscU α t ^ 2 + (oscL α t - 1) ^ 2 ≤ 3) :
    (T : ℝ) / 200 ≤ ∑ t : Fin T, max (oscU α t.val) 0 := by
  let Φ : ℕ → ℝ := fun t ↦ -oscL α t - (1 / 4 : ℝ) * oscU α t * (oscL α t - 1)
  have hstep : ∀ t < T,
      (1 / 16 : ℝ) * α - (1 / 2 : ℝ) * α ^ 2 ≤ 2 * α * max (oscU α t) 0 + (Φ (t + 1) - Φ t) := by
    intro t ht; obtain ⟨hl_nn, hF_lo, hF_hi⟩ := henergy t ht.le
    have hu_abs : -2 ≤ oscU α t ∧ oscU α t ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hl_abs : -2 ≤ oscL α t - 1 ∧ oscL α t - 1 ≤ 2 :=
      ⟨by nlinarith [sq_nonneg (oscU α t)], by nlinarith [sq_nonneg (oscU α t)]⟩
    rcases le_total 0 (oscL α t + α * oscU α t) with hpos | hneg
    · have hΦ : Φ (t + 1) - Φ t = -α * oscU α t +
          (α / 4) * ((1 / 2) * (oscL α t - 1) ^ 2 - oscU α t ^ 2) +
          (α ^ 2 / 8) * oscU α t * (oscL α t - 1) := by
        simp only [Φ, oscU, oscL, max_eq_left hpos]; ring
      have hmain : (1 / 8 : ℝ) ≤ 2 * max (oscU α t) 0 - oscU α t +
          (1 / 4 : ℝ) * ((1 / 2) * (oscL α t - 1) ^ 2 - oscU α t ^ 2) := by
        rcases le_total (oscU α t) 0 with hu_neg | hu_pos
        · rw [max_eq_right hu_neg]; nlinarith
        · rw [max_eq_left hu_pos]; nlinarith
      have herr : -(1 / 2 : ℝ) * α ^ 2 ≤ (α ^ 2 / 8) * oscU α t * (oscL α t - 1) := by
        nlinarith [sq_nonneg (oscU α t + (oscL α t - 1)), sq_nonneg α]
      rw [hΦ]; nlinarith
    · rw [show Φ (t + 1) - Φ t = oscL α t * (1 + (1 / 4 : ℝ) * oscU α t) +
          (α / 8) * (1 - oscL α t) by simp only [Φ, oscU, oscL, max_eq_right hneg]; ring]
      have hl_small : oscL α t ≤ 1 / 20 := by nlinarith
      nlinarith [mul_nonneg hl_nn (by linarith : 0 ≤ 1 + (1 / 4 : ℝ) * oscU α t),
        mul_le_mul_of_nonneg_left (by linarith : (1 / 2 : ℝ) ≤ 1 - oscL α t)
          (by positivity : 0 ≤ α / 8),
        le_max_right (oscU α t) 0, sq_nonneg α]
  have hsum_step : (1 / 16 : ℝ) * (T : ℝ) * α - (1 / 2 : ℝ) * ((T : ℝ) * α ^ 2) ≤
      2 * α * (∑ t : Fin T, max (oscU α t.val) 0) + (Φ T - Φ 0) := by
    have h1 : (∑ _ : Fin T, ((1 / 16 : ℝ) * α - (1 / 2 : ℝ) * α ^ 2)) ≤
        ∑ t : Fin T, (2 * α * max (oscU α t.val) 0 + (Φ (t.val + 1) - Φ t.val)) :=
      Finset.sum_le_sum fun t _ ↦ hstep t.val t.isLt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun s ↦ Φ (s + 1) - Φ s) T,
      Finset.sum_range_sub Φ T] at h1
    linarith
  obtain ⟨_, _, hFT_hi⟩ := henergy T le_rfl
  have hΦ0 : Φ 0 = 0 := by simp [Φ, oscU, oscL]
  have hΦT : Φ T ≤ 1 := by
    dsimp only [Φ]
    nlinarith [sq_nonneg (oscU α T), sq_nonneg (oscL α T - 1),
      sq_nonneg (oscU α T + (oscL α T - 1))]
  have hfinal := mul_le_mul_of_nonneg_right
    (by linarith : (1 / 16 : ℝ) * (T : ℝ) * α - 3 / 2 ≤ 2 * α * ∑ t : Fin T, max (oscU α t.val) 0)
    (by positivity : 0 ≤ Real.sqrt T / 2)
  rw [show (2 * α * ∑ t : Fin T, max (oscU α t.val) 0) * (Real.sqrt T / 2) =
      (Real.sqrt T * α) * ∑ t : Fin T, max (oscU α t.val) 0 by ring, hsqrt_alpha, one_mul,
    show ((1 / 16 : ℝ) * (T : ℝ) * α - 3 / 2) * (Real.sqrt T / 2) =
      (1 / 32 : ℝ) * (T : ℝ) * (Real.sqrt T * α) - (3 / 4 : ℝ) * Real.sqrt T by ring,
    hsqrt_alpha, mul_one] at hfinal
  have h40 : (40 : ℝ) ≤ Real.sqrt T :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)) ▸ Real.sqrt_le_sqrt (by exact_mod_cast hT)
  have hsqrt_le : 40 * Real.sqrt T ≤ (T : ℝ) :=
    (mul_le_mul_of_nonneg_right h40 (Real.sqrt_nonneg T)).trans_eq (Real.mul_self_sqrt hTpos.le)
  linarith

private lemma osc_pos_sum_ge {T : ℕ} (hT : 1600 ≤ T) :
    let α : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
    (T : ℝ) / 200 ≤ ∑ t : Fin T, max (oscU α t.val) 0 := by
  intro α; obtain ⟨hTpos, hsqrt_alpha, hT_alpha_sq, hα_pos, hα_le⟩ := osc_alpha_props hT
  exact osc_pos_sum_ge_aux hT α hTpos hsqrt_alpha hT_alpha_sq hα_pos hα_le (osc_energy_le hT)

/-- Unclipped primal-dual oscillation counterexample: on `N = 2` agents over `[-10, 10]` with dual
box radius `Λ_max = 3`, complete-graph mixing `W = (1 / 2) • J`, and strict Slater point `(-1, -1)`
(`g(-1, -1) = -√2 < 0`), for `1600 ≤ T` and `α = T^{-1/2}`, every pre-projection dual coordinate
remains strictly below `3` (never hitting the upper box bound) and the signed constraint sum is at
most `3 √T`, yet the positive-part cumulative constraint violation is at least `T / 200` (strictly
exceeding `11 √T` for `5000000 ≤ T`). -/
theorem errata_thm1_unclipped_oscillation_linear_ccv :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Set (AgentSpace d i) :=
      fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-10 : ℝ) 10}
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    let D : ℝ := 20 * Real.sqrt 2
    let Λ_max : ℝ := 3
    let G_f : ℝ := Real.sqrt 2
    let G_g : ℝ := Real.sqrt 2
    let L_g : ℝ := Real.sqrt 2
    let f : JointSpace d → ℝ := fun x ↦ -(x 0 0 + x 1 0) / Real.sqrt 2
    let g : JointSpace d → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![(x 0 0 + x 1 0) / Real.sqrt 2]
    let z_slater : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    IsNetworkConsensusMatrix G W 0 ∧
      (∃ hPSD : W.PosSemidef, Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 0) ∧
      (∀ T : ℕ, IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max) ∧
      (∀ k : Fin 1, LipschitzWith ⟨L_g, Real.sqrt_nonneg 2⟩ (gradient fun z ↦ g z k)) ∧
      (z_slater ∈ jointActionSet X ∧ g z_slater 0 < 0) ∧
      (∀ T : ℕ, 1600 ≤ T →
        let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))
        let lam := dopbcDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0
        let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0
        IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max ∧
          (∀ t ≤ T, 1 ≤ 2 * g (a t) 0 ^ 2 + ((lam t 0) 0 - 1) ^ 2 ∧
            g (a t) 0 ^ 2 + ((lam t 0) 0 - 1) ^ 2 ≤ 3) ∧
          (∀ t < T, ∀ i : Fin 2,
            (dopbcConsensusDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 t i) 0 +
              α t * g (dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 t i) 0 < 3) ∧
          signedConstraintSum (fun _ : Fin T ↦ g) (fun t : Fin T ↦ a t.val) 0 ≤ 3 * Real.sqrt T ∧
          (T : ℝ) / 200 ≤
            cumConstraintViolation (fun _ : Fin T ↦ g) (fun t : Fin T ↦ a t.val) 0 ∧
          (5000000 ≤ T → 11 * Real.sqrt T <
            cumConstraintViolation (fun _ : Fin T ↦ g) (fun t : Fin T ↦ a t.val) 0)) := by
  intro d X G W D Λ_max G_f G_g L_g f g z_slater
  have hf_eq : f = linearSum1D (fun _ : Fin 2 ↦ -(1 / Real.sqrt 2)) 0 := by
    ext u; simp [f, linearSum1D, Fin.sum_univ_two]; ring
  have hg_eq : ∀ k : Fin 1, (fun u : JointSpace d ↦ g u k) =
      linearSum1D (fun _ : Fin 2 ↦ 1 / Real.sqrt 2) 0 := fun k ↦ by
    fin_cases k; ext u; simp [g, linearSum1D, Fin.sum_univ_two]; ring
  obtain ⟨hf1, hf2, hf3, _⟩ := linear1D_props (-10) 10 (fun _ : Fin 2 ↦ -(1 / Real.sqrt 2)) 0
  obtain ⟨hg1, hg2, hg3, hg4⟩ := linear1D_props (-10) 10 (fun _ : Fin 2 ↦ 1 / Real.sqrt 2) 0
  have hinst : ∀ T : ℕ, IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max :=
    fun T ↦ ⟨fun _ ↦ nonempty_boxSet1D (by norm_num),
      fun _ ↦ isCompact_boxSet1D (-10) 10,
      fun _ ↦ convex_boxSet1D (-10) 10,
      by positivity,
      fun u hu v hv ↦ by
        rw [jointActionSet_def] at hu hv
        simpa [D, show (10 : ℝ) - -10 = 20 by norm_num, mul_comm] using
          diameter_productSet_boxSet1D (by norm_num : (-10 : ℝ) ≤ 10) u hu v hv,
      fun _ _ ↦ by rw [jointActionSet_def]; exact hf_eq ▸ hf1,
      fun _ _ k ↦ by rw [jointActionSet_def]; exact (hg_eq k) ▸ hg1,
      fun _ _ z _ ↦ hf_eq ▸ hf2 z,
      fun _ _ k z _ ↦ (hg_eq k) ▸ hg2 z,
      fun _ _ u _ ↦ by
        have hsq : ‖gradient f u‖ ^ 2 = 1 := by rw [hf_eq, hf3 u]; simp
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]; exact Real.sqrt_le_sqrt (by norm_num),
      fun _ _ u _ ↦ by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        have hsq : ‖gradient (fun z ↦ g z 0) u‖ ^ 2 = 1 := by rw [hg_eq 0, hg3 u]; simp
        rw [hsq, Real.sq_sqrt (by norm_num)]; norm_num,
      ⟨Real.sqrt_nonneg 2, Real.sqrt_nonneg 2⟩,
      by norm_num⟩
  refine ⟨isNetworkConsensusMatrix_completeAvgMatrix (by decide),
    ⟨posSemidef_completeAvgMatrix 2, secondLargestEigenvalueMax_completeAvgMatrix (by decide)⟩,
    hinst,
    fun k ↦ (hg_eq k) ▸ hg4.weaken (Subtype.mk_le_mk.mpr (Real.sqrt_nonneg 2)),
    ⟨fun _ ↦ by change (-1 : ℝ) ∈ Set.Icc (-10 : ℝ) 10; norm_num,
      by simp only [g, z_slater, Matrix.cons_val_fin_one]
         exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))⟩,
    fun T hT ↦ ?_⟩
  intro α lam a
  let α_val : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
  have hx0_mem : (0 : PiLp 2 fun _ : Fin 2 ↦ JointSpace d) ∈
      Optimization.productSet fun _ : Fin 2 ↦ jointActionSet X :=
    fun _ _ ↦ by change (0 : ℝ) ∈ Set.Icc (-10 : ℝ) 10; norm_num
  have hbridge := dopbcSeq_eq_dopbcPD (by norm_num : (-10 : ℝ) ≤ 10) f g
    (completeAvgMatrix_mem_doublyStochastic (by decide)) α_val Λ_max hx0_mem
  have htraj := osc_traj_eq hT
  dsimp only at htraj hbridge
  rw [← hf_eq, show (fun _ : Fin 2 ↦ boxSet1D (-10) 10) = X from rfl,
    show completeAvgMatrix 2 = W from rfl,
    show (fun u : Joint1D 2 ↦ WithLp.toLp 2 ![(u 0 0 + u 1 0) / Real.sqrt 2]) = g from rfl,
    show (T : ℝ) ^ (-(1 / 2 : ℝ)) = α_val from rfl,
    show (3 : ℝ) = Λ_max from rfl] at htraj
  rw [show (fun _ : Fin 2 ↦ boxSet1D (-10) 10) = X from rfl,
    show completeAvgMatrix 2 = W from rfl,
    show (fun _ : ℕ ↦ α_val) = α from rfl] at hbridge
  obtain ⟨hTpos, hsqrt_alpha, _, _, _⟩ := osc_alpha_props hT
  have hxhat_eq : ∀ t : ℕ,
      dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 t =
        Matrix.kronIdMap W (dopbcP X f g W α_val Λ_max 0 t) := fun t ↦ by
    rw [dopbcConsensusPrimalSeq_def, consensusPrimal_def, (hbridge t).1]
  have hlamhat_eq : ∀ t : ℕ,
      dopbcConsensusDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 t =
        Matrix.kronIdMap W (dopbcD X f g W α_val Λ_max 0 t) := fun t ↦ by
    rw [dopbcConsensusDualSeq_def, consensusDual_def, (hbridge t).2]
  have hga : ∀ t ≤ T, g (a t) 0 = oscU α_val t := fun t ht ↦ by
    have hp_t := (htraj t ht).2
    have ha_i : ∀ i : Fin 2, (a t i) 0 = oscU α_val t / Real.sqrt 2 := fun i ↦ by
      rw [dopbcActionSeq_apply, hxhat_eq t]; exact hp_t i i
    simp only [g, Matrix.cons_val_fin_one, ha_i 0, ha_i 1]
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  have hlam0 : ∀ t ≤ T, (lam t 0) 0 = oscL α_val t := fun t ht ↦ by
    change (dopbcDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 t 0) 0 = oscL α_val t
    rw [(hbridge t).2, (htraj t ht).1 0]; rfl
  refine ⟨hinst T, fun t ht ↦ by
      rw [hga t ht, hlam0 t ht]; obtain ⟨_, hlo, hhi⟩ := osc_energy_le hT t ht
      exact ⟨hlo, by nlinarith [sq_nonneg (oscU α_val t)]⟩,
    fun t ht i ↦ by
      obtain ⟨_, _, hhi⟩ := osc_energy_le hT t ht.le
      have hd_t := (htraj t ht.le).1; have hp_t := (htraj t ht.le).2
      rw [hxhat_eq t, hlamhat_eq t]
      have hlamhat : (Matrix.kronIdMap W (dopbcD X f g W α_val Λ_max 0 t) i) 0 = oscL α_val t := by
        change (∑ i' : Fin 2, W i i' • (dopbcD X f g W α_val Λ_max 0 t i')) 0 = oscL α_val t
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        rw [hd_t 0, hd_t 1]; simp only [Matrix.cons_val_fin_one]; dsimp only [W]
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]; ring
      have hgxhat : g (Matrix.kronIdMap W (dopbcP X f g W α_val Λ_max 0 t) i) 0 = oscU α_val t := by
        have hp0 := hp_t i 0; have hp1 := hp_t i 1
        simp only [g, Matrix.cons_val_fin_one] at hp0 hp1 ⊢
        rw [hp0, hp1]
        field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
      rw [hlamhat, hgxhat]
      dsimp only [α, α_val]
      nlinarith [sq_nonneg (α_val * (oscL α_val t - 1) - oscU α_val t), sq_nonneg (oscU α_val t)],
    ?_,
    by rw [cumConstraintViolation_apply,
         Finset.sum_congr rfl fun t _ ↦ by rw [hga t.val t.isLt.le]]
       exact osc_pos_sum_ge hT,
    fun hT5M ↦ ?_⟩
  · rw [signedConstraintSum_apply, Finset.sum_congr rfl fun t _ ↦ hga t.val t.isLt.le]
    have htele : α_val * ∑ t : Fin T, oscU α_val t.val ≤ oscL α_val T - oscL α_val 0 := by
      rw [Finset.mul_sum]
      calc ∑ t : Fin T, α_val * oscU α_val t.val
          ≤ ∑ t : Fin T, (oscL α_val (t.val + 1) - oscL α_val t.val) :=
            Finset.sum_le_sum fun t _ ↦ by
              simp only [oscL]
              linarith [le_max_left (oscL α_val t.val + α_val * oscU α_val t.val) 0]
        _ = oscL α_val T - oscL α_val 0 := by
            rw [Fin.sum_univ_eq_sum_range (fun s ↦ oscL α_val (s + 1) - oscL α_val s) T,
              Finset.sum_range_sub (oscL α_val) T]
    obtain ⟨_, _, hFT⟩ := osc_energy_le hT T le_rfl
    have hlT : oscL α_val T ≤ 3 := by nlinarith [sq_nonneg (oscU α_val T)]
    have hl0 : oscL α_val 0 = 0 := rfl
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : α_val * ∑ t : Fin T, oscU α_val t.val ≤ 3) (Real.sqrt_nonneg T)
    rw [← mul_assoc, hsqrt_alpha, one_mul, mul_comm (Real.sqrt T) 3] at hmul; exact hmul
  · rw [cumConstraintViolation_apply, Finset.sum_congr rfl fun t _ ↦ by rw [hga t.val t.isLt.le]]
    have hge := osc_pos_sum_ge hT
    have h2200 : (2200 : ℝ) < Real.sqrt T :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2200)) ▸
        Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 2200 ^ 2 < T))
    have hlt : 2200 * Real.sqrt T < Real.sqrt T * Real.sqrt T :=
      mul_lt_mul_of_pos_right h2200 (Real.sqrt_pos.mpr hTpos)
    rw [Real.mul_self_sqrt hTpos.le] at hlt; linarith

end CounterexampleThm1

/-! ### 3. Counterexample to Proposition 1 -/

section CounterexampleProp1

/-- Non-contraction of mean `ℓ¹` consensus dispersion in a single symmetric positive semidefinite
doubly stochastic mixing step: on `Fin 4`, `W = (1 / 4) J + (1 / 20) v₀ v₀ᵀ`
(`v₀ = ![2, 1, -1, -2]`) satisfies `IsNetworkConsensusMatrix ⊤ W (1 / 2)` with second-largest
eigenvalue `σ = 1 / 2`, yet for the zero-mean disagreement vector `z = ![1, 0, 0, -1]`, the mean
`ℓ¹` dispersion `3 / 10` after mixing strictly exceeds `σ · ((1 / 4) ∑ i, |z i|) = 1 / 4`. -/
theorem errata_prop1_l1_dispersion_contraction :
    let v₀ : Fin 4 → ℝ := ![2, 1, -1, -2]
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ (1 / 4 : ℝ) + (1 / 20 : ℝ) * v₀ i * v₀ j
    let z : Fin 4 → ℝ := ![1, 0, 0, -1]
    let z_vec : PiLp 2 fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 ![z i]
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 4)) W (1 / 2) ∧
      W ∈ doublyStochastic ℝ (Fin 4) ∧
      (∃ hPSD : W.PosSemidef,
        Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 1 / 2) ∧
      (∑ i : Fin 4, z i = 0) ∧
      Optimization.agentAvg z_vec = 0 ∧
      (1 / 4 : ℝ) * ∑ i : Fin 4, |(W *ᵥ z) i| = 3 / 10 ∧
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ∑ i : Fin 4, |z i|) = 1 / 4 ∧
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ∑ i : Fin 4, |z i|) <
        (1 / 4 : ℝ) * ∑ i : Fin 4, |(W *ᵥ z) i| := by
  intro v₀ W z z_vec
  have hds : W ∈ doublyStochastic ℝ (Fin 4) := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W, v₀] <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [W, v₀, Fin.sum_univ_four] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [W, v₀, Fin.sum_univ_four] <;> norm_num⟩
  have hPSD : W.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [W, v₀]) fun v ↦ ?_
    rw [star_trivial, show v ⬝ᵥ (W *ᵥ v) =
        (1 / 4 : ℝ) * (∑ i : Fin 4, v i) ^ 2 + (1 / 20 : ℝ) * (∑ i : Fin 4, v₀ i * v i) ^ 2 by
      simp only [W, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four, v₀]; ring]
    positivity
  have hσ : Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 1 / 2 := by
    rw [Optimization.secondLargestEigenvalueMax_def, dite_eq_left (by decide)]
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 2, 1, -1], ![1, 1, -2, 1], ![1, -1, 2, 1], ![1, -2, -1, -1]]
    let d : Fin 4 → ℝ := ![1, 1 / 2, 0, 0]
    let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1 / 4, 1 / 10, 1 / 10, 1 / 4] * Pᵀ
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, P, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
    have hW_eq : W = P * Matrix.diagonal d * Q := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, v₀, P, d, Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_four] <;>
        norm_num
    have hroots : W.charpoly.roots = Multiset.map d Finset.univ.val := by
      rw [hW_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
        Matrix.charpoly_diagonal, Polynomial.roots_prod] <;>
        simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have hlist : List.ofFn hPSD.isHermitian.eigenvalues₀ = [1, 1 / 2, 0, 0] := by
      rw [← hPSD.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hroots,
        show (Finset.univ : Finset (Fin 4)).val = ↑[(0 : Fin 4), 1, 2, 3] from rfl]
      simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real,
        Multiset.coe_sort, d]
      apply List.mergeSort_of_pairwise; simp; norm_num
    rw [List.ofFn_congr (Fintype.card_fin 4) hPSD.isHermitian.eigenvalues₀,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hlist
    simp only [List.cons.injEq] at hlist; exact hlist.2.1
  exact ⟨⟨SimpleGraph.connected_top, fun _ _ hij hadj ↦ (hadj hij).elim, hds, hPSD, hσ.le,
      by norm_num⟩,
    hds, ⟨hPSD, hσ⟩, by simp [z, Fin.sum_univ_four],
    by ext r; fin_cases r; rw [Optimization.agentAvg_def]; simp [z_vec, z, Fin.sum_univ_four],
    by simp [W, v₀, z, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num,
    by simp [z, Fin.sum_univ_four]; norm_num,
    by simp [W, v₀, z, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num⟩

end CounterexampleProp1

end Papers.arxiv_2602_10452
