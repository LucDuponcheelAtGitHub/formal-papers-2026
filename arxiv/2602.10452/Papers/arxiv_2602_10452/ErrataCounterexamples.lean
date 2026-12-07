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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Machine-Checked Counterexamples for Consensus Recursion, Drift Smoothness, and Agent Scaling

Self-contained, genuine-carrier counterexamples in Lean with standard axioms demonstrating exact
discrepancies in Lemma 1, Lemma 2, and Theorem 2 of Pan, Lei, Zuo, Bian, and Li (*Distributed
Online Convex Optimization with Nonseparable Costs and Constraints*, `arXiv:2602.10452v2`) while
satisfying every standing regularity, network connectivity, and strict Slater feasibility
assumption of the paper.

## Main declarations

- `Papers.arxiv_2602_10452.errata_lemma1_multi_constraint_gd`
- `Papers.arxiv_2602_10452.errata_lemma2_nonseparable_needs_grad_smoothness`
- `Papers.arxiv_2602_10452.errata_lemma2_and_thm2_missing_agent_factor`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.10452v2`):

- Lemma 1 (`\label{lemma:consensus_recur}`, lines 221–229; Appendix A, lines 417–418):
  `errata_lemma1_multi_constraint_gd`.
- Lemma 2 (`\label{lemma:drift}`, lines 231–253; Appendix B, lines 432–461):
  `errata_lemma2_nonseparable_needs_grad_smoothness`.
- Lemma 2 and Theorem 2 (`\label{thm:static_regret}`, lines 316–329;
  Appendix C, lines 757–791): `errata_lemma2_and_thm2_missing_agent_factor`.

## Formalization Notes

All counterexamples are formalized on canonical carriers (`IsNetworkConsensusMatrix`,
`IsRegularOnlineInstance`, `dopbcPrimalSeq`, `dopbcDualSeq`, `dopbcActionSeq`) satisfying every
standing regularity, connectivity, and strict Slater feasibility assumption of `arXiv:2602.10452v2`
and compiled without axioms beyond standard Lean foundations.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_10452

/-! ### 1. Shared Euclidean, Network, and Affine Function Helpers -/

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
          have habs : |x i 0 - y i 0| ≤ b - a :=
            abs_sub_le_iff.mpr ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hx i).1, (hy i).2]⟩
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
    rw [htr1, hsum] at htr2; exact htr2.symm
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

private lemma isRegularOnlineInstance_box1D_linear {N m : ℕ} (T : ℕ) {a b : ℝ} (hab : a ≤ b)
    {f : Joint1D N → ℝ} {g : Joint1D N → EuclideanSpace ℝ (Fin m)}
    (c_f : Fin N → ℝ) (b_f : ℝ) (hf_eq : f = linearSum1D c_f b_f)
    (c_g : Fin m → Fin N → ℝ) (b_g : Fin m → ℝ)
    (hg_eq : ∀ k : Fin m, (fun z : Joint1D N ↦ g z k) = linearSum1D (c_g k) (b_g k))
    {D G_f G_g Λ_max : ℝ} (hD : Real.sqrt N * (b - a) ≤ D)
    (hGf_nn : 0 ≤ G_f) (hGf : ∑ i : Fin N, c_f i ^ 2 ≤ G_f ^ 2)
    (hGg_nn : 0 ≤ G_g) (hGg : ∑ k : Fin m, ∑ i : Fin N, c_g k i ^ 2 ≤ G_g ^ 2)
    (hΛ : 0 ≤ Λ_max) :
    IsRegularOnlineInstance T (d := fun _ : Fin N ↦ 1) (fun _ ↦ boxSet1D a b)
      (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max := by
  obtain ⟨hf1, hf2, hf3, _⟩ := linear1D_props a b c_f b_f
  refine ⟨fun _ ↦ nonempty_boxSet1D hab, fun _ ↦ isCompact_boxSet1D a b,
    fun _ ↦ convex_boxSet1D a b, (mul_nonneg (Real.sqrt_nonneg N) (sub_nonneg.mpr hab)).trans hD,
    fun u hu v hv ↦ by
      rw [jointActionSet_def] at hu hv; exact (diameter_productSet_boxSet1D hab u hu v hv).trans hD,
    fun _ _ ↦ by rw [jointActionSet_def]; exact hf_eq ▸ hf1,
    fun _ _ k ↦ by
      rw [jointActionSet_def]; exact (hg_eq k) ▸ (linear1D_props a b (c_g k) (b_g k)).1,
    fun _ _ u _ ↦ hf_eq ▸ hf2 u,
    fun _ _ k u _ ↦ (hg_eq k) ▸ (linear1D_props a b (c_g k) (b_g k)).2.1 u,
    fun _ _ u _ ↦ le_of_sq_le_sq (by rw [hf_eq, hf3 u]; exact hGf) hGf_nn,
    fun _ _ u _ ↦ (Finset.sum_le_sum fun k _ ↦ by
      rw [hg_eq k, (linear1D_props a b (c_g k) (b_g k)).2.2.1 u]).trans hGg,
    ⟨hGf_nn, hGg_nn⟩, hΛ⟩

end Helpers

/-! ### 2. Counterexample to Lemma 1: Missing `√m` Factor -/

section CounterexampleLemma1

/-- Multi-constraint primal consensus dispersion counterexample with strict Slater feasibility:
on `N = 10` agents over `[-10, 10]` with complete-graph mixing `W = (1 / 10) • J`, `m = 100`
constraints `g_k(x) = (1 / √1000) ∑ i, x_i + 1` (strictly negative at `x_slater = (-10, ..., -10)`,
where `g_k(x_slater) = 1 - √10 < 0`), horizon `T = 4`, step size `α = 4^{-1/2} = 1 / 2`, dual box
radius `Λ_max = 1 / 2`, `G_f = 1 / 100`, `G_g = 1`, and `β = 1000`, after step `1`
(`lam 1 i k = 1 / 2`, `consensusDispersionSq (x 1) = 0`) and step `2` (`x 2 i i 0 = -√10 / 4`),
the squared consensus dispersion equals `45 / 8`, strictly exceeding
`(1 + 1 / β) * α² * 10 * (G_f + Λ_max * G_g)²`, while satisfying the bound with
`G_f + √100 * Λ_max * G_g`. -/
theorem errata_lemma1_multi_constraint_gd :
    let d : Fin 10 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 10, Set (AgentSpace d i) :=
      fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-10 : ℝ) 10}
    let G : SimpleGraph (Fin 10) := ⊤
    let W : Matrix (Fin 10) (Fin 10) ℝ := (1 / 10 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
    let D : ℝ := 20 * Real.sqrt 10
    let G_f : ℝ := 1 / 100
    let G_g : ℝ := 1
    let Λ_max : ℝ := 1 / 2
    let c : ℝ := 1 / 2
    let α : ℕ → ℝ := fun _ ↦ (4 : ℝ) ^ (-c)
    let β : ℝ := 1000
    let f : JointSpace d → ℝ := fun _ ↦ 0
    let g : JointSpace d → EuclideanSpace ℝ (Fin 100) :=
      fun x ↦ WithLp.toLp 2 fun _ : Fin 100 ↦ (1 / Real.sqrt 1000) * (∑ i : Fin 10, x i 0) + 1
    let x_slater : JointSpace d := WithLp.toLp 2 fun _ : Fin 10 ↦ WithLp.toLp 2 ![(-10 : ℝ)]
    let x := dopbcPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0
    let lam := dopbcDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0
    IsNetworkConsensusMatrix G W 0 ∧
      (∃ hPSD : W.PosSemidef, Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 0) ∧
      IsRegularOnlineInstance 4 X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max ∧
      LipschitzWith 0 (gradient f) ∧
      (∀ k : Fin 100, LipschitzWith 0 (gradient fun z ↦ g z k)) ∧
      c ∈ Set.Ioo (0 : ℝ) 1 ∧ α 1 = 1 / 2 ∧
      x_slater ∈ jointActionSet X ∧ (∀ k : Fin 100, g x_slater k < 0) ∧
      x_slater ∈ feasibleComparatorSet X (fun _ : Fin 4 ↦ g) ∧
      x 1 = 0 ∧ Optimization.consensusDispersionSq (x 1) = 0 ∧
      (∀ i : Fin 10, ∀ k : Fin 100, lam 1 i k = 1 / 2) ∧
      (∀ i j : Fin 10, x 2 i j 0 = if j = i then -Real.sqrt 10 / 4 else 0) ∧
      (∀ j : Fin 10, Optimization.agentAvg (x 2) j 0 = -Real.sqrt 10 / 40) ∧
      Optimization.consensusDispersionSq (x 2) = 45 / 8 ∧
      (1 + β) * (0 : ℝ) ^ 2 * Optimization.consensusDispersionSq (x 1) +
          (1 + 1 / β) * (α 1) ^ 2 * 10 * (G_f + Λ_max * G_g) ^ 2 <
        Optimization.consensusDispersionSq (x 2) ∧
      Optimization.consensusDispersionSq (x 2) ≤
        (1 + β) * (0 : ℝ) ^ 2 * Optimization.consensusDispersionSq (x 1) +
          (1 + 1 / β) * (α 1) ^ 2 * 10 * (G_f + Real.sqrt 100 * Λ_max * G_g) ^ 2 := by
  intro d X G W D G_f G_g Λ_max c α β f g x_slater x lam
  have hα_eq : ∀ t : ℕ, α t = 1 / 2 := fun _ ↦ by
    dsimp only [α, c]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt1000 : Real.sqrt 1000 = 10 * Real.sqrt 10 := by
    rw [show (1000 : ℝ) = 10 ^ 2 * 10 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hf_eq : f = linearSum1D (fun _ : Fin 10 ↦ (0 : ℝ)) 0 := by ext z; simp [f, linearSum1D]
  have hg_eq : ∀ k : Fin 100, (fun z : JointSpace d ↦ g z k) =
      linearSum1D (fun _ : Fin 10 ↦ 1 / Real.sqrt 1000) 1 := fun k ↦ by
    ext z; simp [g, linearSum1D, Finset.mul_sum]
  have hgrad_f : ∀ z : JointSpace d, gradient f z = 0 := fun z ↦ by
    rw [hf_eq, gradient_linearSum1D]; ext i r; fin_cases r; simp [linearGrad1D]
  have hgrad_g : ∀ k : Fin 100, ∀ z : JointSpace d,
      gradient (fun u : JointSpace d ↦ g u k) z =
        linearGrad1D (fun _ : Fin 10 ↦ 1 / Real.sqrt 1000) :=
    fun k z ↦ by rw [hg_eq k, gradient_linearSum1D]
  have hinst : IsRegularOnlineInstance 4 X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max :=
    isRegularOnlineInstance_box1D_linear 4 (by norm_num) _ _ hf_eq _ _ hg_eq
      (by dsimp only [D]; push_cast; linarith) (by norm_num [G_f]) (by norm_num [G_f])
      (by norm_num [G_g]) (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num [G_g])
      (by norm_num [Λ_max])
  have hslater_mem : x_slater ∈ jointActionSet X := fun _ ↦ by
    change (-10 : ℝ) ∈ Set.Icc (-10 : ℝ) 10; norm_num
  have hslater_neg : ∀ k : Fin 100, g x_slater k < 0 := fun k ↦ by
    simp only [g, x_slater, Matrix.cons_val_fin_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hsqrt1000]
    have hsq10_gt1 : (1 : ℝ) < Real.sqrt 10 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq10_ne : Real.sqrt 10 ≠ 0 := by positivity
    have hval : 1 / (10 * Real.sqrt 10) * (10 * -10) + 1 = -Real.sqrt 10 + 1 := by
      field_simp; linear_combination Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 10)
    linarith
  have hxhat0 : dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 0 = 0 := by
    rw [dopbcConsensusPrimalSeq_def, consensusPrimal_def, dopbcPrimalSeq_zero, map_zero]
  have hlamhat0 : dopbcConsensusDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 0 = 0 := by
    rw [dopbcConsensusDualSeq_def, consensusDual_def, dopbcDualSeq_zero, map_zero]
  have hx1_eq : x 1 = 0 := by
    dsimp only [x]; rw [dopbcPrimalSeq_succ, hxhat0, hlamhat0]
    ext i j r; fin_cases r; rw [primalBeliefUpdate_apply]
    have hd0 : primalPseudoGrad f g i 0 0 = 0 := by
      ext r'; fin_cases r'; simp [primalPseudoGrad_apply, hgrad_f]
    split_ifs with hji
    · subst hji
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X j := by
        change (0 : ℝ) ∈ Set.Icc (-10 : ℝ) 10; norm_num
      simp [hd0, Optimization.metricProj_eq_self h0_mem]
    · simp
  have hdisp1 : Optimization.consensusDispersionSq (x 1) = 0 := by
    rw [hx1_eq, Optimization.consensusDispersionSq_eq_sum]; simp
  have hlam1_eq : ∀ i : Fin 10, ∀ k : Fin 100, lam 1 i k = 1 / 2 := fun i k ↦ by
    dsimp only [lam]; rw [dopbcDualSeq_succ, hlamhat0, hxhat0]
    change dualBeliefUpdate Λ_max (α 0) 0 (g 0) k = 1 / 2
    rw [dualBeliefUpdate_apply (by norm_num [Λ_max]), hα_eq 0]; simp [g, Λ_max]
  have hxhat1 : dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 1 = 0 := by
    rw [dopbcConsensusPrimalSeq_def, consensusPrimal_def]
    change Matrix.kronIdMap W (x 1) = 0; rw [hx1_eq, map_zero]
  set lamhat₁ := dopbcConsensusDualSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max 0 1
  have hlamhat1 : ∀ i : Fin 10, ∀ k : Fin 100, lamhat₁ i k = 1 / 2 := fun i k ↦ by
    dsimp only [lamhat₁]; rw [dopbcConsensusDualSeq_apply]
    change (∑ j : Fin 10, W i j • lam 1 j) k = 1 / 2
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hlam1_eq, W, Matrix.smul_apply,
      Matrix.of_apply, mul_one]; norm_num
  let d₁ : Fin 10 → EuclideanSpace ℝ (Fin 1) := fun i ↦ primalPseudoGrad f g i 0 (lamhat₁ i)
  have hd1_eq : ∀ i : Fin 10, d₁ i 0 = Real.sqrt 10 / 2 := fun i ↦ by
    dsimp only [d₁]; rw [primalPseudoGrad_apply]
    have hgf : Optimization.blockGradient f i 0 0 = 0 := by
      rw [Optimization.blockGradient_apply, hgrad_f]; rfl
    have hgg : ∀ k : Fin 100, Optimization.blockGradient (fun z ↦ g z k) i 0 0 =
        1 / Real.sqrt 1000 := fun k ↦ by rw [Optimization.blockGradient_apply, hgrad_g k]; rfl
    simp_rw [hgf, zero_add, hlamhat1 i, hgg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, hsqrt1000]
    have hsq10 : Real.sqrt 10 ≠ 0 := by positivity
    have hsq10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    field_simp; rw [hsq10_sq]; ring
  have hstep2_all : x 2 = WithLp.toLp 2 fun i ↦ primalBeliefUpdate X (α 1) i 0 (d₁ i) := by
    dsimp only [x]; rw [dopbcPrimalSeq_succ, hxhat1]; rfl
  have hx2_eq : ∀ i j : Fin 10, x 2 i j 0 = if j = i then -Real.sqrt 10 / 4 else 0 := fun i j ↦ by
    rw [hstep2_all]; change primalBeliefUpdate X (α 1) i 0 (d₁ i) j 0 = _
    rw [primalBeliefUpdate_apply]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceDIte, ↓reduceIte, PiLp.zero_apply, zero_sub]
      change (Optimization.metricProj (boxSet1D (-10) 10) (-(α 1 • d₁ j))) 0 = -Real.sqrt 10 / 4
      rw [metricProj_boxSet1D (by norm_num)]
      simp only [Matrix.cons_val_fin_one, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        hα_eq 1, hd1_eq j]
      have hsq10_le : Real.sqrt 10 ≤ 10 :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)) ▸ Real.sqrt_le_sqrt (by norm_num)
      rw [show -(1 / 2 * (Real.sqrt 10 / 2)) = -Real.sqrt 10 / 4 by ring,
        min_eq_left (by linarith [Real.sqrt_nonneg 10]), max_eq_left (by linarith)]
    · simp [hji]
  have havg_eq : ∀ j : Fin 10, Optimization.agentAvg (x 2) j 0 = -Real.sqrt 10 / 40 := fun j ↦ by
    rw [Optimization.agentAvg_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul]
    have hsumj : (∑ i : Fin 10, x 2 i) j 0 = ∑ i : Fin 10, x 2 i j 0 := by
      change ((WithLp.ofLp (∑ i : Fin 10, x 2 i) j).ofLp 0) = ∑ i : Fin 10, x 2 i j 0
      rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsumj]; simp_rw [hx2_eq]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.card_fin, Nat.cast_ofNat]
    ring
  have hdisp2 : Optimization.consensusDispersionSq (x 2) = 45 / 8 := by
    rw [Optimization.consensusDispersionSq_eq_sum]
    have hterm : ∀ i : Fin 10, ‖x 2 i - Optimization.agentAvg (x 2)‖ ^ 2 = 9 / 16 := fun i ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ j : Fin 10, ‖(x 2 i - Optimization.agentAvg (x 2)) j‖ ^ 2 =
          if j = i then (81 / 160 : ℝ) else 1 / 160 := fun j ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs]
        rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, hx2_eq i j, havg_eq j]
        have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
        split_ifs
        · rw [show -Real.sqrt 10 / 4 - -Real.sqrt 10 / 40 = -(9 / 40) * Real.sqrt 10 by ring,
            mul_pow, hsq10]; norm_num
        · rw [show (0 : ℝ) - -Real.sqrt 10 / 40 = (1 / 40) * Real.sqrt 10 by ring,
            mul_pow, hsq10]; norm_num
      simp_rw [hcoord]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl,
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]; norm_num
    simp [hterm]; norm_num
  exact ⟨isNetworkConsensusMatrix_completeAvgMatrix (by decide),
    ⟨posSemidef_completeAvgMatrix 10, secondLargestEigenvalueMax_completeAvgMatrix (by decide)⟩,
    hinst, hf_eq ▸ lipschitzWith_gradient_linearSum1D _ _,
    fun k ↦ (hg_eq k) ▸ lipschitzWith_gradient_linearSum1D _ _,
    by norm_num [c], hα_eq 1, hslater_mem, hslater_neg,
    ⟨hslater_mem, fun _ k ↦ (hslater_neg k).le⟩, hx1_eq, hdisp1, hlam1_eq, hx2_eq, havg_eq, hdisp2,
    by rw [hdisp1, hdisp2, hα_eq 1]; norm_num [β, G_f, Λ_max, G_g],
    by rw [hdisp1, hdisp2, hα_eq 1, show Real.sqrt 100 = 10 by
         rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
       norm_num [β, G_f, Λ_max, G_g]⟩

end CounterexampleLemma1

/-! ### 3. Counterexample to Lemma 2: Gradient Smoothness Necessity -/

section CounterexampleLemma2Smoothness

private noncomputable def lazyTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]

private lemma lazyTwoMatrix_mem_doublyStochastic :
    lazyTwoMatrix ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [lazyTwoMatrix] <;> norm_num,
    fun i ↦ by fin_cases i <;> simp [lazyTwoMatrix, Fin.sum_univ_two] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [lazyTwoMatrix, Fin.sum_univ_two] <;> norm_num⟩

private lemma posSemidef_lazyTwoMatrix : lazyTwoMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [lazyTwoMatrix]) fun v ↦ ?_
  rw [star_trivial, show v ⬝ᵥ (lazyTwoMatrix *ᵥ v) =
      (1 / 2 : ℝ) * (v 0 + v 1) ^ 2 + (1 / 4 : ℝ) * (v 0 - v 1) ^ 2 by
    simp only [lazyTwoMatrix, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring]
  positivity

private lemma secondLargestEigenvalueMax_lazyTwoMatrix :
    Optimization.secondLargestEigenvalueMax lazyTwoMatrix
      posSemidef_lazyTwoMatrix.isHermitian = 1 / 2 := by
  rw [Optimization.secondLargestEigenvalueMax_def, dite_eq_left (by decide)]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  let ev : Fin 2 → ℝ := ![1, 1 / 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, -(1 / 2)]]
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, P, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hW_eq : lazyTwoMatrix = P * Matrix.diagonal ev * Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lazyTwoMatrix, P, ev, Q, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      norm_num
  have hroots : lazyTwoMatrix.charpoly.roots = Multiset.map ev Finset.univ.val := by
    rw [hW_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      Matrix.charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Polynomial.X_sub_C_ne_zero]
  have hlist : List.ofFn posSemidef_lazyTwoMatrix.isHermitian.eigenvalues₀ = [1, 1 / 2] := by
    rw [← posSemidef_lazyTwoMatrix.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hroots,
      show (Finset.univ : Finset (Fin 2)).val = ↑[(0 : Fin 2), 1] from rfl]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real,
      Multiset.coe_sort, ev]
    apply List.mergeSort_of_pairwise; simp; norm_num
  rw [List.ofFn_congr (Fintype.card_fin 2) posSemidef_lazyTwoMatrix.isHermitian.eigenvalues₀,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hlist
  simp only [List.cons.injEq] at hlist; exact hlist.2.1

private lemma isNetworkConsensusMatrix_lazyTwoMatrix :
    IsNetworkConsensusMatrix (⊤ : SimpleGraph (Fin 2)) lazyTwoMatrix (1 / 2) :=
  ⟨SimpleGraph.connected_top, fun _ _ hij hadj ↦ (hadj hij).elim,
    lazyTwoMatrix_mem_doublyStochastic, posSemidef_lazyTwoMatrix,
    secondLargestEigenvalueMax_lazyTwoMatrix.le, by norm_num⟩

private noncomputable def smoothDiffCost (ε : ℝ) (x : Joint1D 2) : ℝ :=
  Real.sqrt ((x 0 0 - x 1 0) ^ 2 + ε ^ 2)

private lemma convexOn_smoothDiffCost (ε : ℝ) (S : Set (Joint1D 2)) (hS : Convex ℝ S) :
    ConvexOn ℝ S (smoothDiffCost ε) := by
  let embed : Joint1D 2 → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0 0 - x 1 0, ε]
  have hnorm : ∀ x : Joint1D 2, smoothDiffCost ε x = ‖embed x‖ := fun x ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp [embed, smoothDiffCost, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [hnorm, smul_eq_mul]
  have hlin : embed (a • x + b • y) = a • embed x + b • embed y := by
    ext r; fin_cases r
    · simp [embed]; ring
    · simp [embed]; linear_combination -ε * hab
  rw [hlin]
  calc ‖a • embed x + b • embed y‖
      ≤ ‖a • embed x‖ + ‖b • embed y‖ := norm_add_le _ _
    _ = a * ‖embed x‖ + b * ‖embed y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

private lemma hasGradientAt_smoothDiffCost {ε : ℝ} (hε : 0 < ε) (x : Joint1D 2) :
    let u := x 0 0 - x 1 0
    let S := Real.sqrt (u ^ 2 + ε ^ 2)
    HasGradientAt (smoothDiffCost ε) (linearGrad1D ![u / S, -(u / S)]) x := by
  intro u S
  have hpos : 0 < u ^ 2 + ε ^ 2 := by positivity
  have hSne : S ≠ 0 := by positivity
  let L : Joint1D 2 → ℝ := linearSum1D ![1, -1] 0
  have hL_eq : ∀ z : Joint1D 2, L z = z 0 0 - z 1 0 := fun z ↦ by
    simp [L, linearSum1D, Fin.sum_univ_two]; ring
  have hLx : L x = u := hL_eq x
  have hd_quad : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (ε ^ 2)
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * S)) (u ^ 2 + ε ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hd_phi : HasDerivAt (Real.sqrt ∘ fun r : ℝ ↦ r ^ 2 + ε ^ 2) (u / S) (L x) := by
    rw [hLx]
    exact (hd_sqrt.comp u hd_quad).congr_deriv (by field_simp)
  have hfd_L : HasFDerivAt L
      (InnerProductSpace.toDual ℝ (Joint1D 2) (linearGrad1D ![1, -1])) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_linearSum1D ![1, -1] 0 x)
  have hcomp := hd_phi.comp_hasFDerivAt x hfd_L
  have hfeq : ((Real.sqrt ∘ fun r : ℝ ↦ r ^ 2 + ε ^ 2) ∘ L) = smoothDiffCost ε := by
    ext z; simp [Function.comp_apply, hL_eq, smoothDiffCost]
  rw [hfeq] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply, inner_linearGrad1D, Fin.sum_univ_two]
  ring

private lemma norm_gradient_smoothDiffCost_le {ε : ℝ} (hε : 0 < ε) (x : Joint1D 2) :
    ‖gradient (smoothDiffCost ε) x‖ ≤ Real.sqrt 2 := by
  rw [(hasGradientAt_smoothDiffCost hε x).gradient]
  set u := x 0 0 - x 1 0
  set S := Real.sqrt (u ^ 2 + ε ^ 2)
  have hpos : 0 < u ^ 2 + ε ^ 2 := by positivity
  have hsq : ‖linearGrad1D ![u / S, -(u / S)]‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [norm_sq_linearGrad1D, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq,
      div_pow, S, Real.sq_sqrt hpos.le]
    rw [← add_div, div_le_iff₀ hpos]
    nlinarith [sq_nonneg ε]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)

private lemma smoothDiff_step_zero_eval {ε α_val : ℝ} (hε : 0 < ε) (hε_q : ε ≤ 1 / 4)
    (hα : 0 < α_val) (hα_half : α_val ≤ 1 / 2) :
    let X : ∀ i : Fin 2, Set (AgentSpace (fun _ : Fin 2 ↦ 1) i) := fun _ ↦ boxSet1D (-2) 2
    let g : ℕ → Joint1D 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let x₀ : PiLp 2 fun _ : Fin 2 ↦ Joint1D 2 :=
      WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦
        WithLp.toLp 2 ![if i = j then 2 * ε else 0]
    let x_star : Joint1D 2 := WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let α : ℕ → ℝ := fun _ ↦ α_val
    let x := dopbcPrimalSeq X (fun _ ↦ smoothDiffCost ε) g lazyTwoMatrix α 1 x₀
    let lam := dopbcDualSeq X (fun _ ↦ smoothDiffCost ε) g lazyTwoMatrix α 1 x₀
    let a := dopbcActionSeq X (fun _ ↦ smoothDiffCost ε) g lazyTwoMatrix α 1 x₀
    lam 0 = 0 ∧
      lam 1 = 0 ∧
      smoothDiffCost ε (a 0) = ε ∧
      smoothDiffCost ε (Optimization.agentAvg (x 0)) = ε ∧
      Optimization.consensusDispersion (x 0) = 2 * ε ∧
      ‖Optimization.agentAvg (x 0) - x_star‖ ^ 2 = 2 * (ε - 1) ^ 2 ∧
      ‖Optimization.agentAvg (x 1) - x_star‖ ^ 2 =
        2 * (ε - α_val * Real.sqrt 2 / 4 - 1) ^ 2 ∧
      (∑ i : Fin 2, ‖x 0 i - x_star‖ ^ 2) = 2 * ((2 * ε - 1) ^ 2 + 1) ∧
      (∑ i : Fin 2, ‖x 1 i - x_star‖ ^ 2) =
        2 * (((3 / 2 : ℝ) * ε - α_val * Real.sqrt 2 / 2 - 1) ^ 2 +
          ((1 / 2 : ℝ) * ε - 1) ^ 2) := by
  intro X g x₀ x_star α x lam a
  have hlam0 : lam 0 = 0 := dopbcDualSeq_zero _ _ _ _ _ _ _
  have hlamhat0 : dopbcConsensusDualSeq X (fun _ ↦ smoothDiffCost ε) g lazyTwoMatrix α 1 x₀ 0 =
      0 := by
    rw [dopbcConsensusDualSeq_def, consensusDual_def]
    change Matrix.kronIdMap lazyTwoMatrix (lam 0) = 0
    rw [hlam0, map_zero]
  set xhat₀ := dopbcConsensusPrimalSeq X (fun _ ↦ smoothDiffCost ε) g lazyTwoMatrix α 1 x₀ 0
  have hlam1 : lam 1 = 0 := by
    dsimp only [lam]; rw [dopbcDualSeq_succ, hlamhat0]
    ext i k; fin_cases k
    change dualBeliefUpdate 1 (α 0) 0 (g 0 (xhat₀ i)) 0 = 0
    rw [dualBeliefUpdate_apply zero_le_one]
    simp only [PiLp.zero_apply, zero_add, g, Matrix.cons_val_fin_one, mul_neg, mul_one, α]
    have hneg : -α_val ≤ 0 := by linarith
    rw [min_eq_left (hneg.trans zero_le_one), max_eq_right hneg]
  have hx0 : x 0 = x₀ := dopbcPrimalSeq_zero _ _ _ _ _ _ _
  have hxbar0 : ∀ j : Fin 2, Optimization.agentAvg (x 0) j 0 = ε := fun j ↦ by
    rw [hx0, Optimization.agentAvg_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, x₀, Matrix.cons_val_fin_one]
    fin_cases j <;> simp
  have hdisp0 : Optimization.consensusDispersion (x 0) = 2 * ε := by
    have hsq : Optimization.consensusDispersionSq (x 0) = (2 * ε) ^ 2 := by
      rw [Optimization.consensusDispersionSq_eq_sum, Fin.sum_univ_two]
      have h0 : ‖x 0 0 - Optimization.agentAvg (x 0)‖ ^ 2 = 2 * ε ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [hxbar0 0, hxbar0 1, hx0]
        simp only [x₀, Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one]; ring
      have h1 : ‖x 0 1 - Optimization.agentAvg (x 0)‖ ^ 2 = 2 * ε ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [hxbar0 0, hxbar0 1, hx0]
        simp only [x₀, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero]; ring
      rw [h0, h1]; ring
    rw [Optimization.consensusDispersion_def, hsq, Real.sqrt_sq (by positivity)]
  have hxhat0_val : ∀ i j : Fin 2,
      xhat₀ i j 0 = if i = j then (3 / 2 : ℝ) * ε else (1 / 2 : ℝ) * ε := fun i j ↦ by
    dsimp only [xhat₀]; rw [dopbcConsensusPrimalSeq_apply, dopbcPrimalSeq_zero]
    change (∑ k : Fin 2, lazyTwoMatrix i k • x₀ k) j 0 = _
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lazyTwoMatrix, x₀,
      Matrix.of_apply, Matrix.cons_val_fin_one]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have ha0 : ∀ i : Fin 2, a 0 i 0 = (3 / 2 : ℝ) * ε := fun i ↦ by
    dsimp only [a]; rw [dopbcActionSeq_apply]
    exact (hxhat0_val i i).trans (by simp)
  have hfa0 : smoothDiffCost ε (a 0) = ε := by
    rw [smoothDiffCost, ha0 0, ha0 1, sub_self]; simp [Real.sqrt_sq hε.le]
  have hfxbar0 : smoothDiffCost ε (Optimization.agentAvg (x 0)) = ε := by
    rw [smoothDiffCost, hxbar0 0, hxbar0 1, sub_self]; simp [Real.sqrt_sq hε.le]
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_le2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
  let d₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ primalPseudoGrad (smoothDiffCost ε) (g 0) i (xhat₀ i) 0
  have hd0_val : ∀ i : Fin 2, d₀ i 0 = Real.sqrt 2 / 2 := fun i ↦ by
    dsimp only [d₀]; rw [primalPseudoGrad_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      PiLp.zero_apply, zero_mul, add_zero, Optimization.blockGradient_apply]
    rw [(hasGradientAt_smoothDiffCost hε (xhat₀ i)).gradient]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · have h00 : xhat₀ 0 0 0 = (3 / 2 : ℝ) * ε := by rw [hxhat0_val]; simp
      have h01 : xhat₀ 0 1 0 = (1 / 2 : ℝ) * ε := by rw [hxhat0_val]; simp
      have hS0 : Real.sqrt (((3 / 2 : ℝ) * ε - (1 / 2 : ℝ) * ε) ^ 2 + ε ^ 2) = Real.sqrt 2 * ε := by
        rw [show ((3 / 2 : ℝ) * ε - (1 / 2 : ℝ) * ε) ^ 2 + ε ^ 2 = 2 * ε ^ 2 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq hε.le]
      simp only [linearGrad1D, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      rw [h00, h01, hS0]; field_simp [hε.ne']; rw [hsq2_sq]; ring
    · have h10 : xhat₀ 1 0 0 = (1 / 2 : ℝ) * ε := by rw [hxhat0_val]; simp
      have h11 : xhat₀ 1 1 0 = (3 / 2 : ℝ) * ε := by rw [hxhat0_val]; simp
      have hS1 : Real.sqrt (((1 / 2 : ℝ) * ε - (3 / 2 : ℝ) * ε) ^ 2 + ε ^ 2) = Real.sqrt 2 * ε := by
        rw [show ((1 / 2 : ℝ) * ε - (3 / 2 : ℝ) * ε) ^ 2 + ε ^ 2 = 2 * ε ^ 2 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq hε.le]
      simp only [linearGrad1D, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [h10, h11, hS1]; field_simp [hε.ne']; rw [hsq2_sq]; ring
  have hstep1_all : x 1 = WithLp.toLp 2 fun i ↦ primalBeliefUpdate X α_val i (xhat₀ i) (d₀ i) := by
    dsimp only [x]; rw [dopbcPrimalSeq_succ, hlamhat0]; rfl
  have hx1_val : ∀ i j : Fin 2, x 1 i j 0 =
      if j = i then (3 / 2 : ℝ) * ε - α_val * Real.sqrt 2 / 2 else (1 / 2 : ℝ) * ε := fun i j ↦ by
    rw [hstep1_all]; change primalBeliefUpdate X α_val i (xhat₀ i) (d₀ i) j 0 = _
    rw [primalBeliefUpdate_apply]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceDIte, ↓reduceIte]
      change (Optimization.metricProj (boxSet1D (-2) 2) (xhat₀ j j - α_val • d₀ j)) 0 = _
      rw [metricProj_boxSet1D (by norm_num)]
      simp only [Matrix.cons_val_fin_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        hxhat0_val j j, ↓reduceIte, hd0_val j]
      have hstep_nn : 0 ≤ α_val * Real.sqrt 2 / 2 := by positivity
      have hstep_le : α_val * Real.sqrt 2 / 2 ≤ 1 / 2 := by nlinarith
      rw [show (3 / 2 : ℝ) * ε - α_val * (Real.sqrt 2 / 2) =
            (3 / 2 : ℝ) * ε - α_val * Real.sqrt 2 / 2 by ring,
        min_eq_left (by linarith), max_eq_left (by linarith)]
    · simp only [hji, ↓reduceDIte, ↓reduceIte]; rw [hxhat0_val i j, ite_eq_right (Ne.symm hji)]
  have hxbar1 : ∀ j : Fin 2,
      Optimization.agentAvg (x 1) j 0 = ε - α_val * Real.sqrt 2 / 4 := fun j ↦ by
    rw [Optimization.agentAvg_def]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, hx1_val]
    fin_cases j <;> simp <;> ring
  have hn0 : ‖Optimization.agentAvg (x 0) - x_star‖ ^ 2 = 2 * (ε - 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hxbar0, x_star, Matrix.cons_val_fin_one]; ring
  have hn1 : ‖Optimization.agentAvg (x 1) - x_star‖ ^ 2 =
      2 * (ε - α_val * Real.sqrt 2 / 4 - 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hxbar1, x_star, Matrix.cons_val_fin_one]; ring
  have hs0 : (∑ i : Fin 2, ‖x 0 i - x_star‖ ^ 2) = 2 * ((2 * ε - 1) ^ 2 + 1) := by
    rw [Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Fin.sum_univ_two, hx0]
    simp only [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, x₀, x_star,
      Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero]; ring
  have hs1 : (∑ i : Fin 2, ‖x 1 i - x_star‖ ^ 2) =
      2 * (((3 / 2 : ℝ) * ε - α_val * Real.sqrt 2 / 2 - 1) ^ 2 + ((1 / 2 : ℝ) * ε - 1) ^ 2) := by
    rw [Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hx1_val, x_star,
      Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero]; ring
  exact ⟨hlam0, hlam1, hfa0, hfxbar0, hdisp0, hn0, hn1, hs0, hs1⟩

/-- Necessity of objective gradient Lipschitz smoothness for nonseparable one-step primal-dual
drift bounds: on `N = 2` agents over `[-2, 2]` (`D = 4 √2`) with complete-graph lazy consensus
matrix `W = ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]` (`σ = 1 / 2`) and strictly Slater-feasible
constraint `g _ _ = ![-1]` (`G_g = 1`, `Λ_max = 1`), the smooth convex nonseparable family
`f_ε(x) = √((x₀ - x₁)² + ε²)` (`ε > 0`) satisfies `IsRegularOnlineInstance` uniformly with fixed
constants `(4 √2, √2, 1, 1)`. Yet for every pair of candidate constants `(K_c, C_E)`, there exist
`T ≥ 4`, `ε > 0`, and feasible initial beliefs `x₀` such that at `t = 0` (`α = T^{-1/2}`, feasible
comparator `x_star = (1, 1)`, `lam_star = 0`), the Lagrangian difference vanishes (`= 0`) both at
`dopbcActionSeq` and at `agentAvg`, whereas both the network-average drift bound and the
sum-of-agents Lyapunov drift bound are strictly below `-1 / 4`. -/
theorem errata_lemma2_nonseparable_needs_grad_smoothness :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Set (AgentSpace d i) :=
      fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-2 : ℝ) 2}
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let D : ℝ := 4 * Real.sqrt 2
    let G_f : ℝ := Real.sqrt 2
    let G_g : ℝ := 1
    let Λ_max : ℝ := 1
    let f_ε : ℝ → JointSpace d → ℝ := fun ε x ↦ Real.sqrt ((x 0 0 - x 1 0) ^ 2 + ε ^ 2)
    let g : ℕ → JointSpace d → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let x_star : JointSpace d := WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 ![(1 : ℝ)]
    let lam_star : EuclideanSpace ℝ (Fin 1) := 0
    IsNetworkConsensusMatrix G W (1 / 2) ∧
      (∃ hPSD : W.PosSemidef, Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 1 / 2) ∧
      (∀ T : ℕ, ∀ ε : ℝ, 0 < ε → IsRegularOnlineInstance T X (fun _ ↦ f_ε ε) g D G_f G_g Λ_max) ∧
      (x_star ∈ jointActionSet X ∧ g 0 x_star 0 < 0) ∧
      (∀ K_c C_E : ℝ, ∃ T : ℕ, 4 ≤ T ∧ ∃ ε : ℝ, 0 < ε ∧
        ∃ x₀ ∈ (Optimization.productSet fun _ : Fin 2 ↦ jointActionSet X),
          let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))
          let x := dopbcPrimalSeq X (fun _ ↦ f_ε ε) g W α Λ_max x₀
          let lam := dopbcDualSeq X (fun _ ↦ f_ε ε) g W α Λ_max x₀
          let a := dopbcActionSeq X (fun _ ↦ f_ε ε) g W α Λ_max x₀
          let xbar := fun t ↦ Optimization.agentAvg (x t)
          let lambar := fun t ↦ Optimization.agentAvg (lam t)
          IsRegularOnlineInstance T X (fun _ ↦ f_ε ε) g D G_f G_g Λ_max ∧
            x_star ∈ feasibleComparatorSet X (fun t : Fin T ↦ g t.val) ∧
            lam_star ∈ Optimization.dualBox 1 Λ_max ∧ lam 0 = 0 ∧ lam 1 = 0 ∧
            f_ε ε (a 0) - f_ε ε x_star + ⟪lambar 0 - lam_star, g 0 (a 0)⟫_ℝ = 0 ∧
            f_ε ε (xbar 0) - f_ε ε x_star + ⟪lambar 0 - lam_star, g 0 (xbar 0)⟫_ℝ = 0 ∧
            (1 / (2 * α 0)) * (‖xbar 0 - x_star‖ ^ 2 - ‖xbar 1 - x_star‖ ^ 2) +
                (1 / (2 * α 0)) * (‖lambar 0 - lam_star‖ ^ 2 - ‖lambar 1 - lam_star‖ ^ 2) +
                (α 0 / 2) * K_c + C_E * Optimization.consensusDispersion (x 0) < -(1 / 4 : ℝ) ∧
            (1 / (2 * α 0)) *
                  ((∑ i : Fin 2, ‖x 0 i - x_star‖ ^ 2) - (∑ i : Fin 2, ‖x 1 i - x_star‖ ^ 2)) +
                (1 / (2 * α 0)) *
                  ((∑ i : Fin 2, ‖lam 0 i - lam_star‖ ^ 2) -
                    (∑ i : Fin 2, ‖lam 1 i - lam_star‖ ^ 2)) +
                (α 0 / 2) * K_c + C_E * Optimization.consensusDispersion (x 0) < -(1 / 4 : ℝ)) := by
  intro d X G W D G_f G_g Λ_max f_ε g x_star lam_star
  have hg_eq : ∀ t : ℕ, ∀ k : Fin 1, (fun z : JointSpace d ↦ g t z k) =
      linearSum1D (fun _ : Fin 2 ↦ (0 : ℝ)) (-1) := fun _ k ↦ by
    fin_cases k; ext z; simp [g, linearSum1D]
  obtain ⟨hg1, hg2, hg3, _⟩ := linear1D_props (-2) 2 (fun _ : Fin 2 ↦ (0 : ℝ)) (-1)
  have hinst : ∀ T : ℕ, ∀ ε : ℝ, 0 < ε →
      IsRegularOnlineInstance T X (fun _ ↦ f_ε ε) g D G_f G_g Λ_max := fun T ε hε ↦
    ⟨fun _ ↦ nonempty_boxSet1D (by norm_num), fun _ ↦ isCompact_boxSet1D (-2) 2,
      fun _ ↦ convex_boxSet1D (-2) 2, by positivity,
      fun u hu v hv ↦ by
        rw [jointActionSet_def] at hu hv
        simpa [D, show (2 : ℝ) - -2 = 4 by norm_num, mul_comm] using
          diameter_productSet_boxSet1D (by norm_num : (-2 : ℝ) ≤ 2) u hu v hv,
      fun _ _ ↦ convexOn_smoothDiffCost ε (jointActionSet X)
        (convex_jointActionSet fun _ ↦ convex_boxSet1D (-2) 2),
      fun t _ k ↦ by rw [jointActionSet_def]; exact (hg_eq t k) ▸ hg1,
      fun _ _ z _ ↦ (hasGradientAt_smoothDiffCost hε z).differentiableAt,
      fun t _ k z _ ↦ (hg_eq t k) ▸ hg2 z,
      fun _ _ z _ ↦ norm_gradient_smoothDiffCost_le hε z,
      fun t _ z _ ↦ by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        rw [hg_eq t 0, hg3 z]; simp [G_g],
      ⟨Real.sqrt_nonneg 2, zero_le_one⟩, zero_le_one⟩
  have hxstar_mem : x_star ∈ jointActionSet X := fun _ ↦ by
    change (1 : ℝ) ∈ Set.Icc (-2 : ℝ) 2; norm_num
  refine ⟨isNetworkConsensusMatrix_lazyTwoMatrix,
    ⟨posSemidef_lazyTwoMatrix, secondLargestEigenvalueMax_lazyTwoMatrix⟩,
    hinst, ⟨hxstar_mem, by simp [g]⟩, fun K_c C_E ↦ ?_⟩
  let B_rad : ℝ := max 2 (4 * (max K_c 0 + 1))
  obtain ⟨T, hT_gt⟩ := exists_nat_gt (B_rad ^ 2)
  have hB_ge2 : (2 : ℝ) ≤ B_rad := le_max_left _ _
  have h4_lt_T : (4 : ℝ) < (T : ℝ) := lt_of_le_of_lt (by nlinarith : (4 : ℝ) ≤ B_rad ^ 2) hT_gt
  have hT_ge4 : 4 ≤ T := by exact_mod_cast h4_lt_T.le
  have hTpos : (0 : ℝ) < T := by positivity
  let α_val : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
  have hα_pos : 0 < α_val := Real.rpow_pos_of_pos hTpos _
  have hsqrt_alpha : Real.sqrt T * α_val = 1 := by
    dsimp only [α_val]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTpos]; norm_num
  have hB_lt_sqrtT : B_rad < Real.sqrt T :=
    (Real.sqrt_sq (by linarith : 0 ≤ B_rad)) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hT_gt
  have hα_le_half : α_val ≤ 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_right (hB_ge2.trans_lt hB_lt_sqrtT) hα_pos
    rw [hsqrt_alpha] at hmul; linarith
  have hKc_term : (α_val / 2) * K_c < 1 / 8 := by
    have hB_Kc : 4 * (max K_c 0 + 1) ≤ B_rad := le_max_right _ _
    have hmul := mul_lt_mul_of_pos_right (hB_Kc.trans_lt hB_lt_sqrtT) hα_pos
    rw [hsqrt_alpha] at hmul; nlinarith [le_max_left K_c 0, le_max_right K_c 0]
  have hCE_pos : 0 < 16 * (max C_E 0 + 1) := by
    have : 0 ≤ max C_E 0 := le_max_right C_E 0; positivity
  let ε : ℝ := min (1 / 4) (min (α_val / 4) (1 / (16 * (max C_E 0 + 1))))
  have hε_pos : 0 < ε := by positivity
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_alpha : ε ≤ α_val / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_CE : ε ≤ 1 / (16 * (max C_E 0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hCE_term : C_E * (2 * ε) < 1 / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hε_le_CE hCE_pos.le
    rw [mul_one_div_cancel hCE_pos.ne'] at hmul
    nlinarith [le_max_left C_E 0, le_max_right C_E 0]
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have havg_ineq :
      (1 / (2 * α_val)) * (2 * (ε - 1) ^ 2 - 2 * (ε - α_val * Real.sqrt 2 / 4 - 1) ^ 2) +
        (1 / (2 * α_val)) * (0 - 0) + (α_val / 2) * K_c + C_E * (2 * ε) < -(1 / 4 : ℝ) := by
    have hid : (1 / (2 * α_val)) * (2 * (ε - 1) ^ 2 - 2 * (ε - α_val * Real.sqrt 2 / 4 - 1) ^ 2) =
        -((1 - ε) * Real.sqrt 2 / 2) - α_val / 8 := by
      field_simp [hα_pos.ne']; linear_combination -(16 * α_val ^ 2) * hsq2_sq
    have hfrac : (1 / 2 : ℝ) < (1 - ε) * Real.sqrt 2 / 2 := by nlinarith
    rw [hid]; linarith
  have hlyap_ineq :
      (1 / (2 * α_val)) * (2 * ((2 * ε - 1) ^ 2 + 1) -
          2 * (((3 / 2 : ℝ) * ε - α_val * Real.sqrt 2 / 2 - 1) ^ 2 + ((1 / 2 : ℝ) * ε - 1) ^ 2)) +
        (1 / (2 * α_val)) * (0 - 0) + (α_val / 2) * K_c + C_E * (2 * ε) < -(1 / 4 : ℝ) := by
    have hid : (1 / (2 * α_val)) * (2 * ((2 * ε - 1) ^ 2 + 1) -
          2 * (((3 / 2 : ℝ) * ε - α_val * Real.sqrt 2 / 2 - 1) ^ 2 + ((1 / 2 : ℝ) * ε - 1) ^ 2)) =
        (3 * ε ^ 2) / (2 * α_val) - Real.sqrt 2 * (1 - (3 / 2 : ℝ) * ε) - α_val / 2 := by
      field_simp [hα_pos.ne']; linear_combination -(α_val ^ 2) * hsq2_sq
    have heps_term : (3 * ε ^ 2) / (2 * α_val) ≤ 3 / 32 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hmain_gt : (7 / 8 : ℝ) < Real.sqrt 2 * (1 - (3 / 2 : ℝ) * ε) := by nlinarith
    rw [hid]; linarith
  let x₀ : PiLp 2 fun _ : Fin 2 ↦ JointSpace d :=
    WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ WithLp.toLp 2 ![if i = j then 2 * ε else 0]
  have hx₀_mem : x₀ ∈ Optimization.productSet fun _ : Fin 2 ↦ jointActionSet X := fun i j ↦ by
    change (if i = j then 2 * ε else 0) ∈ Set.Icc (-2 : ℝ) 2; split_ifs <;> constructor <;> linarith
  refine ⟨T, hT_ge4, ε, hε_pos, x₀, hx₀_mem, ?_⟩
  intro α x lam a xbar lambar
  have hstep :
      lam 0 = 0 ∧ lam 1 = 0 ∧ f_ε ε (a 0) = ε ∧ f_ε ε (xbar 0) = ε ∧
        Optimization.consensusDispersion (x 0) = 2 * ε ∧
        ‖xbar 0 - x_star‖ ^ 2 = 2 * (ε - 1) ^ 2 ∧
        ‖xbar 1 - x_star‖ ^ 2 = 2 * (ε - α_val * Real.sqrt 2 / 4 - 1) ^ 2 ∧
        (∑ i : Fin 2, ‖x 0 i - x_star‖ ^ 2) = 2 * ((2 * ε - 1) ^ 2 + 1) ∧
        (∑ i : Fin 2, ‖x 1 i - x_star‖ ^ 2) =
          2 * (((3 / 2 : ℝ) * ε - α_val * Real.sqrt 2 / 2 - 1) ^ 2 + ((1 / 2 : ℝ) * ε - 1) ^ 2) :=
    smoothDiff_step_zero_eval hε_pos hε_le_quarter hα_pos hα_le_half
  obtain ⟨hlam0, hlam1, hfa0, hfxbar0, hdisp0, hn0, hn1, hs0, hs1⟩ := hstep
  have hfxstar : f_ε ε x_star = ε := by dsimp only [f_ε, x_star]; simp [Real.sqrt_sq hε_pos.le]
  have hα0 : α 0 = α_val := rfl
  have hlambar0 : lambar 0 = 0 := by dsimp only [lambar]; rw [hlam0, Optimization.agentAvg_zero]
  have hlambar1 : lambar 1 = 0 := by dsimp only [lambar]; rw [hlam1, Optimization.agentAvg_zero]
  refine ⟨hinst T ε hε_pos, ⟨hxstar_mem, fun _ k ↦ by fin_cases k; simp [g]⟩,
    fun k ↦ by fin_cases k; simp [lam_star, Λ_max], hlam0, hlam1,
    by rw [hfa0, hfxstar, hlambar0]; simp [lam_star],
    by rw [hfxbar0, hfxstar, hlambar0]; simp [lam_star], ?_, ?_⟩
  · rw [hα0, hn0, hn1, hlambar0, hlambar1, hdisp0]; simpa [lam_star] using havg_ineq
  · rw [hα0, hs0, hs1, hlam0, hlam1, hdisp0]; simpa [lam_star] using hlyap_ineq

end CounterexampleLemma2Smoothness

/-! ### 4. Counterexamples to Lemma 2 & Theorem 2: Missing Agent Factor `N` on `D²` -/

section CounterexampleLemma2AndThm2

private lemma sum_fin_cast_eq (T : ℕ) :
    (∑ t : Fin T, (t : ℝ)) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]; ring

private lemma dopbc_constLinear_traj {N : ℕ} (hN : 1 ≤ N) {R c_f α Λ_max : ℝ}
    (hR : 0 ≤ R) (hcf : 0 ≤ c_f) (hα : 0 ≤ α) (hΛ : 0 ≤ Λ_max)
    (T : ℕ) (hclip : ∀ t < T, -R ≤ R - ((t : ℝ) + N) * α * c_f / N) :
    let X : ∀ i : Fin N, Set (AgentSpace (fun _ : Fin N ↦ 1) i) := fun _ ↦ boxSet1D (-R) R
    let f := linearSum1D (fun _ : Fin N ↦ c_f) 0
    let g : Joint1D N → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let W := completeAvgMatrix N
    let x₀ : PiLp 2 fun _ : Fin N ↦ Joint1D N :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
    let x := dopbcPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀
    let lam := dopbcDualSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀
    ∀ t ≤ T,
      lam t = 0 ∧
      (∀ i j : Fin N, (x t i) j 0 ∈ Set.Icc (-R) R) ∧
      (∀ i j : Fin N,
        (dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀ t i) j 0 =
          R - (t : ℝ) * α * c_f / N) := by
  intro X f g W x₀ x lam t ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  induction t with
  | zero =>
    refine ⟨dopbcDualSeq_zero _ _ _ _ _ _ _,
      fun i j ↦ by dsimp only [x]; rw [dopbcPrimalSeq_zero]; simp [x₀, hR],
      fun i j ↦ ?_⟩
    rw [dopbcConsensusPrimalSeq_def, consensusPrimal_def, dopbcPrimalSeq_zero]
    simp [Matrix.kronIdMap_apply, W, completeAvgMatrix, x₀, mul_inv_cancel_left₀ hNne]
  | succ t ih =>
    obtain ⟨ih_d, _, ih_hat⟩ := ih (Nat.le_of_succ_le ht)
    have hclip_t := hclip t (Nat.lt_of_succ_le ht)
    set xhat_t := dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀ t
    have hlamhat : dopbcConsensusDualSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀ t =
        0 := by
      rw [dopbcConsensusDualSeq_def, consensusDual_def]
      change Matrix.kronIdMap W (lam t) = 0
      rw [ih_d, map_zero]
    have hd_next : lam (t + 1) = 0 := by
      dsimp only [lam]; rw [dopbcDualSeq_succ, hlamhat]
      ext i k; fin_cases k
      change dualBeliefUpdate Λ_max α 0 (g (xhat_t i)) 0 = 0
      rw [dualBeliefUpdate_apply hΛ]
      simp only [PiLp.zero_apply, zero_add, g, Matrix.cons_val_fin_one]
      have hle0 : α * -1 ≤ 0 := by nlinarith
      rw [min_eq_left (hle0.trans hΛ), max_eq_right hle0]
    have hxhat_mem : ∀ i j : Fin N, (xhat_t i j) 0 ∈ Set.Icc (-R) R := fun i j ↦ by
      rw [ih_hat i j]
      have h1 : R - ((t : ℝ) + N) * α * c_f / N ≤ R - (t : ℝ) * α * c_f / N := by
        rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right hNpos]
        nlinarith [mul_nonneg hα hcf]
      exact ⟨hclip_t.trans h1, sub_le_self R (by positivity)⟩
    let d_i : Fin N → EuclideanSpace ℝ (Fin 1) := fun i ↦ primalPseudoGrad f g i (xhat_t i) 0
    have hstep_all : x (t + 1) =
        WithLp.toLp 2 fun i ↦ primalBeliefUpdate X α i (xhat_t i) (d_i i) := by
      dsimp only [x]; rw [dopbcPrimalSeq_succ, hlamhat]; rfl
    have hgrad_step : ∀ i j : Fin N, (x (t + 1) i) j 0 =
        if j = i then R - ((t : ℝ) + N) * α * c_f / N else R - (t : ℝ) * α * c_f / N := fun i j ↦ by
      have hdi : d_i i = WithLp.toLp 2 ![c_f] := by
        ext r; fin_cases r; simp [d_i, primalPseudoGrad_apply, f, gradient_linearSum1D,
          linearGrad1D]
      rw [hstep_all]
      change primalBeliefUpdate X α i (xhat_t i) (d_i i) j 0 = _
      rw [primalBeliefUpdate_apply]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceDIte, ↓reduceIte]
        change (Optimization.metricProj (boxSet1D (-R) R) (xhat_t j j - α • d_i j)) 0 = _
        rw [metricProj_boxSet1D (by linarith)]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hdi, Matrix.cons_val_fin_one,
          ih_hat j j]
        rw [show R - (t : ℝ) * α * c_f / N - α * c_f = R - ((t : ℝ) + N) * α * c_f / N by
            field_simp; ring,
          min_eq_left (sub_le_self R (by positivity)), max_eq_left hclip_t]
      · simp only [hji, ↓reduceDIte, ↓reduceIte]; exact ih_hat i j
    refine ⟨hd_next, fun i j ↦ ?_, fun i₀ j ↦ ?_⟩
    · rw [hgrad_step i j]; split_ifs
      · exact ⟨hclip_t, sub_le_self R (by positivity)⟩
      · have hmem := hxhat_mem i j; rwa [ih_hat i j] at hmem
    · rw [dopbcConsensusPrimalSeq_apply]
      change (∑ i : Fin N, W i₀ i • x (t + 1) i) j 0 = _
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hgrad_step, W, completeAvgMatrix, Matrix.smul_apply, Matrix.of_apply, mul_one]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
      have herase : ∑ i ∈ Finset.univ.erase j,
          (1 / (N : ℝ)) * (if j = i then R - ((t : ℝ) + N) * α * c_f / N
            else R - (t : ℝ) * α * c_f / N) =
          ((N : ℝ) - 1) * ((1 / (N : ℝ)) * (R - (t : ℝ) * α * c_f / N)) := by
        rw [Finset.sum_congr rfl fun i hi ↦ by
          rw [ite_eq_right]; exact Ne.symm (Finset.ne_of_mem_erase hi)]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      rw [herase, show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 from Nat.cast_succ t]
      field_simp; ring

private lemma dopbc_constLinear_regret {N : ℕ} (hN : 1 ≤ N) {R c_f α Λ_max : ℝ}
    (hR : 0 ≤ R) (hcf : 0 ≤ c_f) (hα : 0 ≤ α) (hΛ : 0 ≤ Λ_max)
    (T : ℕ) (hclip : ∀ t < T, -R ≤ R - ((t : ℝ) + N) * α * c_f / N) :
    let X : ∀ i : Fin N, Set (AgentSpace (fun _ : Fin N ↦ 1) i) := fun _ ↦ boxSet1D (-R) R
    let f := linearSum1D (fun _ : Fin N ↦ c_f) 0
    let g : Joint1D N → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let W := completeAvgMatrix N
    let x₀ : PiLp 2 fun _ : Fin N ↦ Joint1D N :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
    let x_star : Joint1D N := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-R]
    let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) Λ_max x₀
    staticRegret (fun _ : Fin T ↦ f) (fun t : Fin T ↦ a t.val) x_star =
      2 * (N : ℝ) * c_f * R * (T : ℝ) - α * c_f ^ 2 * ((T : ℝ) * ((T : ℝ) - 1) / 2) := by
  intro X f g W x₀ x_star a
  have htraj := dopbc_constLinear_traj hN hR hcf hα hΛ T hclip
  have hterm : ∀ t : Fin T, f (a t.val) - f x_star =
      2 * (N : ℝ) * c_f * R - (t.val : ℝ) * (α * c_f ^ 2) := fun t ↦ by
    simp only [f, linearSum1D, add_zero, a, dopbcActionSeq_apply, x_star, Matrix.cons_val_fin_one]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [(htraj t.val (Nat.le_of_lt t.isLt)).2.2 i i]]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    field_simp; ring
  rw [staticRegret_apply, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun t _ ↦ hterm t,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, sum_fin_cast_eq]; ring

private lemma partA_regret {T : ℕ} (hT : 1 ≤ T) :
    let R : ℝ := (T : ℝ) ^ (1 / 2 : ℝ) / (2 * Real.sqrt 2)
    let X : ∀ i : Fin 2, Set (AgentSpace (fun _ : Fin 2 ↦ 1) i) := fun _ ↦ boxSet1D (-R) R
    let f : Joint1D 2 → ℝ := linearSum1D (fun _ : Fin 2 ↦ 1 / Real.sqrt 2) 0
    let g : Joint1D 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let W : Matrix (Fin 2) (Fin 2) ℝ := completeAvgMatrix 2
    let α : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
    let x₀ : PiLp 2 fun _ : Fin 2 ↦ Joint1D 2 :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
    let x_star : Joint1D 2 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-R]
    let x := dopbcPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) 1 x₀
    let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) 1 x₀
    (∀ t ≤ T, ∀ i j : Fin 2,
      (x t i) j 0 ∈ Set.Icc (-R) R ∧
      (dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) 1 x₀ t i) j 0 =
        R - (t : ℝ) * α / (2 * Real.sqrt 2)) ∧
    staticRegret (fun _ : Fin T ↦ f) (fun t : Fin T ↦ a t.val) x_star =
      (3 / 4 : ℝ) * (T : ℝ) ^ (3 / 2 : ℝ) + (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
  intro R X f g W α x₀ x_star x a
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hR : 0 ≤ R := by positivity
  have hTmul : α * (T : ℝ) = (T : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [α]; rw [Optimization.tpow_neg_mul_nat_eq hT (1 / 2)]; norm_num
  have hclip : ∀ t < T, -R ≤ R - ((t : ℝ) + 2) * α * (1 / Real.sqrt 2) / 2 := fun t ht ↦ by
    have ht1 : (t : ℝ) + 2 ≤ 2 * (T : ℝ) := by exact_mod_cast (by omega : t + 2 ≤ 2 * T)
    have hsub : 2 * R = (T : ℝ) * α / Real.sqrt 2 := by
      dsimp only [R]; rw [← hTmul]
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
    have hstep_le : ((t : ℝ) + 2) * α * (1 / Real.sqrt 2) / 2 ≤ (T : ℝ) * α / Real.sqrt 2 := by
      rw [show ((t : ℝ) + 2) * α * (1 / Real.sqrt 2) / 2 =
          ((t : ℝ) + 2) * α / (2 * Real.sqrt 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hα_nn : 0 ≤ α := by positivity
      nlinarith [mul_nonneg hα_nn (Real.sqrt_nonneg 2)]
    linarith
  have htraj := dopbc_constLinear_traj (by decide : 1 ≤ 2) hR (by positivity) (by positivity)
    zero_le_one T hclip
  refine ⟨fun t ht i j ↦ ?_, ?_⟩
  · obtain ⟨_, hp, hhat⟩ := htraj t ht
    refine ⟨hp i j, ?_⟩
    have hhat_ij := hhat i j; dsimp only at hhat_ij
    rw [hhat_ij]; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · rw [dopbc_constLinear_regret (by decide : 1 ≤ 2) hR (by positivity) (by positivity)
      zero_le_one T hclip]
    have hR2 : 2 * ((2 : ℕ) : ℝ) * (1 / Real.sqrt 2) * R = (T : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [R]; rw [Nat.cast_ofNat]; have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    have hT32 : (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) = (T : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hTpos, Real.rpow_one]
    rw [hR2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    calc (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) - α * (1 / 2) * ((T : ℝ) * ((T : ℝ) - 1) / 2)
        = (T : ℝ) ^ (3 / 2 : ℝ) - (1 / 4 : ℝ) * ((α * (T : ℝ)) * (T : ℝ) - α * (T : ℝ)) := by
          rw [← hT32]; ring
      _ = (3 / 4 : ℝ) * (T : ℝ) ^ (3 / 2 : ℝ) + (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hTmul, hT32]; ring

private lemma partB_regret {k : ℕ} (hk : 2 ≤ k) :
    let N : ℕ := k ^ 2
    let T : ℕ := k ^ 4
    let R : ℝ := 1 / Real.sqrt N
    let X : ∀ i : Fin N, Set (AgentSpace (fun _ : Fin N ↦ 1) i) := fun _ ↦ boxSet1D (-R) R
    let f : Joint1D N → ℝ := linearSum1D (fun _ : Fin N ↦ 1 / Real.sqrt N) 0
    let g : Joint1D N → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
    let W : Matrix (Fin N) (Fin N) ℝ := completeAvgMatrix N
    let α : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
    let x₀ : PiLp 2 fun _ : Fin N ↦ Joint1D N :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
    let x_star : Joint1D N := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-R]
    let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W (fun _ ↦ α) 1 x₀
    staticRegret (fun _ : Fin T ↦ f) (fun t : Fin T ↦ a t.val) x_star =
      (3 / 2 : ℝ) * (T : ℝ) + 1 / 2 := by
  intro N T R X f g W α x₀ x_star a
  have hN_ge4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hT_eq : (T : ℝ) = (N : ℝ) ^ 2 := by dsimp only [N, T]; push_cast; ring
  have hα_eq : α = 1 / (N : ℝ) := by
    dsimp only [α]
    rw [hT_eq, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, Nat.cast_ofNat,
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hclip : ∀ t < T, -R ≤ R - ((t : ℝ) + N) * α * (1 / Real.sqrt N) / N := fun t ht ↦ by
    have hN_le_sq : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
    have ht_le_sq : (t : ℝ) ≤ (N : ℝ) ^ 2 := by rw [← hT_eq]; exact Nat.cast_le.mpr ht.le
    have hN_le_sqR : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hN_le_sq
    have htN : (t : ℝ) + N ≤ 2 * (N : ℝ) ^ 2 := by linarith
    have hstep : ((t : ℝ) + N) * α * (1 / Real.sqrt N) / N ≤ 2 * R := by
      rw [hα_eq]; dsimp only [R]; have hsqN_pos : 0 < Real.sqrt N := by positivity
      rw [show (2 : ℝ) * (1 / Real.sqrt N) = 2 / Real.sqrt N by ring,
        div_le_div_iff₀ (by positivity) hsqN_pos]
      calc (((t : ℝ) + N) * (1 / (N : ℝ)) * (1 / Real.sqrt N)) * Real.sqrt N
          = ((t : ℝ) + N) / (N : ℝ) := by field_simp
        _ ≤ (2 * (N : ℝ) ^ 2) / (N : ℝ) := div_le_div_of_nonneg_right htN hNpos.le
        _ = 2 * (N : ℝ) := by field_simp
    linarith
  rw [dopbc_constLinear_regret (by omega : 1 ≤ N) (by positivity) (by positivity) (by positivity)
    zero_le_one T hclip,
    show 2 * (N : ℝ) * (1 / Real.sqrt N) * R = 2 by
      dsimp only [R]; have hsqN_ne : Real.sqrt N ≠ 0 := by positivity
      field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg N)],
    show α * (1 / Real.sqrt N) ^ 2 = 1 / (T : ℝ) by
      rw [hα_eq, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N), hT_eq]; ring]
  have hTne : (T : ℝ) ≠ 0 := hTpos.ne'; field_simp; ring

/-- Agent-scaling counterexamples showing the factor `N` on `D²` in static regret bounds:
- Part (a): On `N = 2` agents with diameter `D = √T`, the unclipped trajectory remains in `[-R, R]`
  and incurs exact static regret `(3 / 4) T^{3/2} + (1 / 4) √T`, strictly exceeding
  `(D² + Λ_max²) / 2 · √T + ((K_c + G_g²) / 2 + C_net √2) √T` for all sufficiently large `T`.
- Part (b): On `N = k²` agents with `N`-independent unit-diameter sets (`D = 2`) over horizon
  `T = k⁴` (`2 ≤ k`), exact static regret equals `(3 / 2) T + 1 / 2 = Ω(T)`, strictly exceeding
  `(D² + Λ_max²) / 2 · √T + ((K_c + G_g²) / 2 + C_net √N) √T` for all sufficiently large `k`. -/
theorem errata_lemma2_and_thm2_missing_agent_factor :
    (∀ T : ℕ, 1 ≤ T →
      let d : Fin 2 → ℕ := fun _ ↦ 1
      let R : ℝ := (T : ℝ) ^ (1 / 2 : ℝ) / (2 * Real.sqrt 2)
      let D : ℝ := 2 * Real.sqrt 2 * R
      let X : ∀ i : Fin 2, Set (AgentSpace d i) :=
        fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-R) R}
      let G : SimpleGraph (Fin 2) := ⊤
      let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
      let Λ_max : ℝ := 1
      let G_f : ℝ := 1
      let G_g : ℝ := 1
      let f : JointSpace d → ℝ := fun x ↦ (1 / Real.sqrt 2) * (x 0 0 + x 1 0)
      let g : JointSpace d → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
      let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))
      let x₀ : PiLp 2 fun _ : Fin 2 ↦ JointSpace d :=
        WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
      let x_star : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-R]
      let x := dopbcPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
      let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
      IsNetworkConsensusMatrix G W 0 ∧
        (∃ hPSD : W.PosSemidef, Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 0) ∧
        IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max ∧
        D = (T : ℝ) ^ (1 / 2 : ℝ) ∧
        x_star ∈ feasibleComparatorSet X (fun _ : Fin T ↦ g) ∧
        g x_star 0 < 0 ∧
        (∀ t ≤ T, ∀ i j : Fin 2, (x t i) j 0 ∈ Set.Icc (-R) R ∧
          (dopbcConsensusPrimalSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀ t i) j 0 =
            R - (t : ℝ) * α t / (2 * Real.sqrt 2)) ∧
        staticRegret (fun _ : Fin T ↦ f) (fun t : Fin T ↦ a t.val) x_star =
          (3 / 4 : ℝ) * (T : ℝ) ^ (3 / 2 : ℝ) + (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ K_c C_net : ℝ, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let d : Fin 2 → ℕ := fun _ ↦ 1
      let R : ℝ := (T : ℝ) ^ (1 / 2 : ℝ) / (2 * Real.sqrt 2)
      let D : ℝ := 2 * Real.sqrt 2 * R
      let X : ∀ i : Fin 2, Set (AgentSpace d i) :=
        fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-R) R}
      let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
      let Λ_max : ℝ := 1
      let G_g : ℝ := 1
      let f : JointSpace d → ℝ := fun x ↦ (1 / Real.sqrt 2) * (x 0 0 + x 1 0)
      let g : JointSpace d → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
      let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))
      let x₀ : PiLp 2 fun _ : Fin 2 ↦ JointSpace d :=
        WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
      let x_star : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-R]
      let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
      (D ^ 2 + Λ_max ^ 2) / 2 * (T : ℝ) ^ (1 / 2 : ℝ) +
          ((K_c + G_g ^ 2) / 2 + C_net * Real.sqrt 2) * (T : ℝ) ^ (1 / 2 : ℝ) <
        staticRegret (fun _ : Fin T ↦ f) (fun t : Fin T ↦ a t.val) x_star) ∧
    (∀ k : ℕ, 2 ≤ k →
      let N : ℕ := k ^ 2
      let T : ℕ := k ^ 4
      let d : Fin N → ℕ := fun _ ↦ 1
      let R : ℝ := 1 / Real.sqrt N
      let D : ℝ := 2
      let X : ∀ i : Fin N, Set (AgentSpace d i) :=
        fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-R) R}
      let G : SimpleGraph (Fin N) := ⊤
      let W : Matrix (Fin N) (Fin N) ℝ := (1 / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))
      let Λ_max : ℝ := 1
      let G_f : ℝ := 1
      let G_g : ℝ := 1
      let f : JointSpace d → ℝ := fun x ↦ (1 / Real.sqrt N) * ∑ i : Fin N, x i 0
      let g : JointSpace d → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
      let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))
      let x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d :=
        WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
      let x_star : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-R]
      let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
      IsNetworkConsensusMatrix G W 0 ∧
        (∃ hPSD : W.PosSemidef, Optimization.secondLargestEigenvalueMax W hPSD.isHermitian = 0) ∧
        IsRegularOnlineInstance T X (fun _ ↦ f) (fun _ ↦ g) D G_f G_g Λ_max ∧
        x_star ∈ feasibleComparatorSet X (fun _ : Fin T ↦ g) ∧
        g x_star 0 < 0 ∧
        staticRegret (fun _ : Fin T ↦ f) (fun t : Fin T ↦ a t.val) x_star =
          (3 / 2 : ℝ) * (T : ℝ) + 1 / 2) ∧
    (∀ K_c C_net : ℝ, ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let N : ℕ := k ^ 2
      let T : ℕ := k ^ 4
      let d : Fin N → ℕ := fun _ ↦ 1
      let R : ℝ := 1 / Real.sqrt N
      let D : ℝ := 2
      let X : ∀ i : Fin N, Set (AgentSpace d i) :=
        fun _ ↦ {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Set.Icc (-R) R}
      let W : Matrix (Fin N) (Fin N) ℝ := (1 / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))
      let Λ_max : ℝ := 1
      let G_g : ℝ := 1
      let f : JointSpace d → ℝ := fun x ↦ (1 / Real.sqrt N) * ∑ i : Fin N, x i 0
      let g : JointSpace d → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ)]
      let α : ℕ → ℝ := fun _ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))
      let x₀ : PiLp 2 fun _ : Fin N ↦ JointSpace d :=
        WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![R]
      let x_star : JointSpace d := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![-R]
      let a := dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α Λ_max x₀
      (D ^ 2 + Λ_max ^ 2) / 2 * (T : ℝ) ^ (1 / 2 : ℝ) +
          ((K_c + G_g ^ 2) / 2 + C_net * Real.sqrt N) * (T : ℝ) ^ (1 / 2 : ℝ) <
        staticRegret (fun _ : Fin T ↦ f) (fun t : Fin T ↦ a t.val) x_star) := by
  refine ⟨fun T hT ↦ ?_, ?_, ?_, ?_⟩
  · intro d R D X G W Λ_max G_f G_g f g α x₀ x_star x a
    have hR : 0 ≤ R := by positivity
    have hD : D = (T : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [D, R]; rw [mul_div_cancel₀ _ (by positivity)]
    have hf_eq : f = linearSum1D (fun _ : Fin 2 ↦ 1 / Real.sqrt 2) 0 := by
      ext u; simp [f, linearSum1D, Fin.sum_univ_two]; ring
    have hg_eq : ∀ k : Fin 1, (fun u : Joint1D 2 ↦ g u k) =
        linearSum1D (fun _ : Fin 2 ↦ (0 : ℝ)) (-1) := fun k ↦ by
      fin_cases k; ext u; simp [g, linearSum1D]
    have hA := partA_regret hT; dsimp only at hA
    rw [← hf_eq, show (fun _ : Fin 2 ↦ boxSet1D (-R) R) = X from rfl,
      show completeAvgMatrix 2 = W from rfl,
      show (fun _ : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) = α from rfl] at hA
    refine ⟨isNetworkConsensusMatrix_completeAvgMatrix (by decide),
      ⟨posSemidef_completeAvgMatrix 2, secondLargestEigenvalueMax_completeAvgMatrix (by decide)⟩,
      isRegularOnlineInstance_box1D_linear T (by linarith) _ _ hf_eq _ _ hg_eq
        (by dsimp only [D]; push_cast; linarith) zero_le_one
        (by rw [Fin.sum_univ_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num [G_f])
        zero_le_one (by simp [G_g]) zero_le_one,
      hD,
      ⟨fun _ ↦ by change -R ∈ Set.Icc (-R) R; exact ⟨le_rfl, by linarith⟩,
        fun _ k ↦ by fin_cases k; simp [g]⟩,
      by simp [g], hA.1, hA.2⟩
  · intro K_c C_net
    obtain ⟨T₀, hT₀⟩ := exists_nat_gt (max 1 (4 * (1 + (K_c + 1) / 2 + C_net * Real.sqrt 2)))
    have hT₀_ge : 1 ≤ T₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hT₀).le
    refine ⟨T₀, hT₀_ge, ?_⟩
    intro T hT d R D X W Λ_max G_g f g α x₀ x_star a
    have hT1 : 1 ≤ T := hT₀_ge.trans hT
    have hf_eq : f = linearSum1D (fun _ : Fin 2 ↦ 1 / Real.sqrt 2) 0 := by
      ext u; simp [f, linearSum1D, Fin.sum_univ_two]; ring
    have hA := partA_regret hT1; dsimp only at hA
    rw [← hf_eq, show (fun _ : Fin 2 ↦ boxSet1D (-R) R) = X from rfl,
      show completeAvgMatrix 2 = W from rfl,
      show (fun _ : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) = α from rfl] at hA
    change (D ^ 2 + Λ_max ^ 2) / 2 * (T : ℝ) ^ (1 / 2 : ℝ) +
        ((K_c + G_g ^ 2) / 2 + C_net * Real.sqrt 2) * (T : ℝ) ^ (1 / 2 : ℝ) <
      staticRegret (fun _ : Fin T ↦ f)
        (fun t : Fin T ↦
          dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α 1 x₀ t.val) x_star
    rw [hA.2,
      show D = (T : ℝ) ^ (1 / 2 : ℝ) by dsimp only [D, R]; rw [mul_div_cancel₀ _ (by positivity)]]
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    have hTsqrt_pos : 0 < (T : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hTpos _
    rw [show ((T : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (T : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; norm_num,
      show (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTpos, Real.rpow_one]]
    have hT_gt : 4 * (1 + (K_c + 1) / 2 + C_net * Real.sqrt 2) < (T : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hT₀) (Nat.cast_le.mpr hT)
    have hlt := mul_lt_mul_of_pos_right (by linarith :
      ((T : ℝ) + 1) / 2 + ((K_c + 1 ^ 2) / 2 + C_net * Real.sqrt 2) <
        (3 / 4 : ℝ) * (T : ℝ) + 1 / 4) hTsqrt_pos
    dsimp only [Λ_max, G_g]; linarith
  · intro k hk N T d R D X G W Λ_max G_f G_g f g α x₀ x_star a
    have hN_ge4 : 4 ≤ N := by dsimp only [N]; nlinarith
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hR : 0 ≤ R := by positivity
    have hf_eq : f = linearSum1D (fun _ : Fin N ↦ 1 / Real.sqrt N) 0 := by
      ext u; simp [f, linearSum1D, Finset.mul_sum]
    have hg_eq : ∀ m' : Fin 1, (fun u : Joint1D N ↦ g u m') =
        linearSum1D (fun _ : Fin N ↦ (0 : ℝ)) (-1) := fun m' ↦ by
      fin_cases m'; ext u; simp [g, linearSum1D]
    have hB := partB_regret hk; dsimp only at hB
    rw [← hf_eq, show (fun _ : Fin N ↦ boxSet1D (-R) R) = X from rfl,
      show completeAvgMatrix N = W from rfl,
      show (fun _ : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) = α from rfl] at hB
    have h2R : Real.sqrt N * (R - -R) ≤ D := by
      rw [show R - -R = 2 * (1 / Real.sqrt N) by dsimp only [R]; ring, ← mul_assoc,
        mul_comm (Real.sqrt N) 2, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    refine ⟨isNetworkConsensusMatrix_completeAvgMatrix (by omega),
      ⟨posSemidef_completeAvgMatrix N, secondLargestEigenvalueMax_completeAvgMatrix (by omega)⟩,
      isRegularOnlineInstance_box1D_linear T (by linarith) _ _ hf_eq _ _ hg_eq h2R zero_le_one
        (by simp [Real.sq_sqrt (Nat.cast_nonneg N), mul_inv_cancel₀ hNpos.ne', G_f])
        zero_le_one (by simp [G_g]) zero_le_one,
      ⟨fun _ ↦ by change -R ∈ Set.Icc (-R) R; exact ⟨le_rfl, by linarith⟩,
        fun _ m' ↦ by fin_cases m'; simp [g]⟩,
      by simp [g], hB⟩
  · intro K_c C_net
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max 2 (3 + max K_c 0 + max C_net 0))
    have hk₀_ge : 2 ≤ k₀ := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk₀).le
    refine ⟨k₀, hk₀_ge, ?_⟩
    intro k hk N T d R D X W Λ_max G_g f g α x₀ x_star a
    have hk2 : 2 ≤ k := hk₀_ge.trans hk
    have hf_eq : f = linearSum1D (fun _ : Fin N ↦ 1 / Real.sqrt N) 0 := by
      ext u; simp [f, linearSum1D, Finset.mul_sum]
    have hB := partB_regret hk2; dsimp only at hB
    rw [← hf_eq, show (fun _ : Fin N ↦ boxSet1D (-R) R) = X from rfl,
      show completeAvgMatrix N = W from rfl,
      show (fun _ : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) = α from rfl] at hB
    change (D ^ 2 + Λ_max ^ 2) / 2 * (T : ℝ) ^ (1 / 2 : ℝ) +
        ((K_c + G_g ^ 2) / 2 + C_net * Real.sqrt N) * (T : ℝ) ^ (1 / 2 : ℝ) <
      staticRegret (fun _ : Fin T ↦ f)
        (fun t : Fin T ↦
          dopbcActionSeq X (fun _ ↦ f) (fun _ ↦ g) W α 1 x₀ t.val) x_star
    rw [hB]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hN_cast : (N : ℝ) = (k : ℝ) ^ 2 := by dsimp only [N]; push_cast; ring
    have hT_cast : (T : ℝ) = (k : ℝ) ^ 4 := by dsimp only [T]; push_cast; ring
    have hsqrtN : Real.sqrt (N : ℝ) = (k : ℝ) := by rw [hN_cast, Real.sqrt_sq hk_pos.le]
    have hTsqrt : (T : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ 2 := by
      rw [hT_cast, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    rw [hsqrtN, hTsqrt, hT_cast]
    have hk_gt : 3 + max K_c 0 + max C_net 0 < (k : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hk₀) (Nat.cast_le.mpr hk)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hcoef : (2 ^ 2 + 1 ^ 2 : ℝ) / 2 + ((K_c + 1 ^ 2) / 2 + C_net * (k : ℝ)) <
        (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
      have hKc : K_c ≤ max K_c 0 := le_max_left _ _
      have hKc0 : 0 ≤ max K_c 0 := le_max_right _ _
      have hCn : C_net ≤ max C_net 0 := le_max_left _ _
      have hCn0 : 0 ≤ max C_net 0 := le_max_right _ _
      have h1 : 3 + K_c / 2 + C_net * (k : ℝ) ≤ (3 + max K_c 0 + max C_net 0) * (k : ℝ) := by
        nlinarith
      nlinarith
    have hmul := mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hk_pos)
    dsimp only [D, Λ_max, G_g]
    nlinarith

end CounterexampleLemma2AndThm2

end Papers.arxiv_2602_10452
