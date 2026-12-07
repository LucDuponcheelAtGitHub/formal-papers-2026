module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v1), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2602_05790.RateDistortionCurves
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Metric Covering Numbers for the Orthogonal Group and Eigenvalue Simplex

This module formalizes the metric covering-number bounds from Appendix C.2 (`\label{fact:covering}`
and `\label{fact:covering_Lambda}`) of `arXiv:2602.05790v2` under standard Lean axioms:

* Operator-norm covering numbers of the orthogonal group $\mathcal{O}_n$ via Haar-measure ball
  packing (`exists_orthogonalGroup_net_of_pos`, `exists_orthogonalGroup_net`,
  `coveringNumber_orthogonalGroup_le`).
* Constructive quantized-grid Euclidean covering numbers of the $\ell_1$ unit ball $B_1^d$,
  sub-simplex, and trace-$n$ eigenvalue simplex (`exists_l1Ball_net`, `coveringNumber_l1Ball_le`,
  `exists_subsimplex_net`, `simplexProj`, `sq_dist_simplexProj_le`, `exists_simplex_net`).

## Main declarations

* `Papers.arxiv_2602_05790.exists_orthogonalGroup_net_of_pos`
* `Papers.arxiv_2602_05790.exists_orthogonalGroup_net`
* `Papers.arxiv_2602_05790.coveringNumber_orthogonalGroup_le`
* `Papers.arxiv_2602_05790.exists_l1Ball_net`
* `Papers.arxiv_2602_05790.coveringNumber_l1Ball_le`
* `Papers.arxiv_2602_05790.exists_subsimplex_net`
* `Papers.arxiv_2602_05790.simplexProj`
* `Papers.arxiv_2602_05790.sq_dist_simplexProj_le`
* `Papers.arxiv_2602_05790.exists_simplex_net`

## Source correspondence

* `random_coding_gaussian.tex` (`\label{fact:covering}`, lines 198–224).

## Formalization Notes

* In `random_coding_gaussian.tex` line 221 (Corollary of Fact C.2), the covering guarantee is
  printed with equality $\min_{i \in N'} \|s_i - \lambda\|_2 = \gamma \sqrt{n}$ rather than
  $\le \gamma \sqrt{n}$; in lines 201, 206, 215, and 222, the pure ratio bounds $(c / \gamma)^{n^2}$
  and $(c / \gamma)^n$ implicitly assume $\gamma \in (0, 1]$ (whereas $(1 + 2 / \gamma)^{n^2}$ and
  $(8 + 8 / \delta)^d$ hold for all $\gamma, \delta > 0$). Counterexamples to the literal
  unrestricted statements are proved in `Papers.arxiv_2602_05790.Errata`.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory Metric Matrix Real BigOperators
open scoped NNReal ENNReal Matrix.Norms.L2Operator

/-! ### Internal Metric and Covering Helpers -/

private lemma exists_coveringNumber_le_of_finset {X : Type*} [SeminormedAddCommGroup X]
    {A : Set X} {ε : ℝ≥0} {B : ℝ} {net : Finset X}
    (hsub : ∀ y ∈ net, y ∈ A) (hcard : (net.card : ℝ) ≤ B)
    (hcov : ∀ x ∈ A, ∃ y ∈ net, ‖y - x‖ ≤ (ε : ℝ)) :
    ∃ N : ℕ, Metric.coveringNumber ε A = (N : ℕ∞) ∧ (N : ℝ) ≤ B := by
  have hC_sub : (net : Set X) ⊆ A := fun y hy ↦ hsub y hy
  have hC_cov : Metric.IsCover ε A (net : Set X) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    obtain ⟨y, hy, hdist⟩ := hcov x hx
    exact Set.mem_iUnion₂.mpr ⟨y, hy, by rwa [Metric.mem_closedBall, dist_eq_norm_sub']⟩
  have hle : Metric.coveringNumber ε A ≤ (net.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hC_cov.coveringNumber_le_encard hC_sub
  have hlt : Metric.coveringNumber ε A < ⊤ := hle.trans_lt (WithTop.coe_lt_top net.card)
  refine ⟨(Metric.coveringNumber ε A).toNat, (ENat.natCast_toNat hlt.ne).symm, ?_⟩
  have hnat : (Metric.coveringNumber ε A).toNat ≤ net.card := by
    rwa [← ENat.natCast_le_natCast, ENat.natCast_toNat hlt.ne]
  exact (Nat.cast_le.mpr hnat).trans hcard

/-! ### Covering of the Orthogonal Group -/

private lemma orthogonalGroup_opNorm_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖U‖ ≤ 1 := by
  have hmul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by rwa [← Matrix.l2_opNorm_conjTranspose_mul_self U, hmul]
  nlinarith [norm_nonneg U]

/-- Global operator-norm covering of $\mathcal{O}_n$ valid for every radius $\gamma > 0$: there
exists a nonempty internal $\gamma$-net in $\mathcal{O}_n$ of size at most
$(1 + 2 / \gamma)^{n^2}$. -/
theorem exists_orthogonalGroup_net_of_pos (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ net : Finset (Matrix (Fin n) (Fin n) ℝ),
      net.Nonempty ∧
      (∀ U ∈ net, U ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (net.card : ℝ) ≤ (1 + 2 / γ) ^ (n ^ 2) ∧
      ∀ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ U₀ ∈ net, ‖U₀ - U‖ ≤ γ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{1}, Finset.singleton_nonempty 1, fun U hU ↦ ?_, by simp, fun U _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hU]; exact OneMemClass.one_mem _
    · refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
      rw [Subsingleton.elim U 1]; simp [hγ.le]
  · classical
    let E := Matrix (Fin n) (Fin n) ℝ
    let A : Set E := (Matrix.orthogonalGroup (Fin n) ℝ : Set E)
    have h1_mem : (1 : E) ∈ A := OneMemClass.one_mem _
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial E := ⟨⟨1, 0, one_ne_zero⟩⟩
    have hsub_cb : A ⊆ Metric.closedBall (0 : E) 1 := fun U hU ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact orthogonalGroup_opNorm_le_one hU
    let ε : ℝ≥0 := ⟨γ, hγ.le⟩
    have hε_pos : (0 : ℝ≥0) < ε := Subtype.mk_lt_mk.mpr hγ
    have hε2_ne : ε / 2 ≠ 0 := (half_pos hε_pos).ne'
    have htb : TotallyBounded A := (isCompact_closedBall (0 : E) 1).totallyBounded.subset hsub_cb
    obtain ⟨N₀, _, hN₀_fin, hN₀_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hε2_ne htb
    have hpack_lt : Metric.packingNumber ε A < ⊤ := calc
      Metric.packingNumber ε A = Metric.packingNumber (2 * (ε / 2)) A := by
        congr 1; exact (mul_div_cancel₀ ε two_ne_zero).symm
      _ ≤ Metric.externalCoveringNumber (ε / 2) A :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A
      _ ≤ N₀.encard := hN₀_cov.externalCoveringNumber_le_encard
      _ < ⊤ := hN₀_fin.encard_lt_top
    let S : Set E := Metric.maximalSeparatedSet ε A
    have hS_sub : S ⊆ A := Metric.maximalSeparatedSet_subset
    have hS_sep : Metric.IsSeparated (ε : ℝ≥0∞) S := Metric.isSeparated_maximalSeparatedSet
    have hS_cov : Metric.IsCover ε A S := Metric.isCover_maximalSeparatedSet hpack_lt.ne
    have hS_fin : S.Finite := by
      rw [← Set.encard_lt_top_iff, Metric.encard_maximalSeparatedSet hpack_lt.ne]; exact hpack_lt
    let net : Finset E := hS_fin.toFinset
    have hcov_ball : ∀ U ∈ A, ∃ U₀ ∈ net, ‖U₀ - U‖ ≤ γ := by
      intro U hU
      rcases Set.mem_iUnion₂.mp (Metric.isCover_iff_subset_iUnion_closedBall.mp hS_cov hU) with
        ⟨U₀, hU₀S, hU_cb⟩
      refine ⟨U₀, hS_fin.mem_toFinset.mpr hU₀S, ?_⟩
      rwa [Metric.mem_closedBall, dist_eq_norm_sub'] at hU_cb
    obtain ⟨U₁, hU₁_mem, _⟩ := hcov_ball 1 h1_mem
    have hdisj : (net : Set E).PairwiseDisjoint (fun U ↦ Metric.ball U (γ / 2)) := by
      intro U₁ hU₁ U₂ hU₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      have hsep_pair : ¬ edist U₁ U₂ ≤ (ε : ℝ≥0∞) :=
        (Metric.isSeparated_iff_setRelIsSeparated.mp hS_sep)
          (hS_fin.mem_toFinset.mp hU₁) (hS_fin.mem_toFinset.mp hU₂) hne
      have hgt_e : ENNReal.ofReal γ < ENNReal.ofReal (dist U₁ U₂) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hγ.le, ← edist_dist]; exact lt_of_not_ge hsep_pair
      have hgt : γ < dist U₁ U₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hγ.le).mp hgt_e
      have hlt : dist U₁ U₂ < γ := calc
        dist U₁ U₂ ≤ dist U₁ x + dist x U₂ := dist_triangle U₁ x U₂
        _ = dist x U₁ + dist x U₂ := by rw [dist_comm U₁ x]
        _ < γ / 2 + γ / 2 := add_lt_add (Metric.mem_ball.mp hx₁) (Metric.mem_ball.mp hx₂)
        _ = γ := add_halves γ
      exact (lt_irrefl γ (hgt.trans hlt)).elim
    let μ : Measure E := (Module.finBasis ℝ E).addHaar
    have hfinrank : Module.finrank ℝ E = n ^ 2 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
    have hunion_sub : (⋃ U ∈ net, Metric.ball U (γ / 2)) ⊆ Metric.ball (0 : E) (1 + γ / 2) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨U, hU_net, hxU⟩
      have hU_norm := orthogonalGroup_opNorm_le_one (hS_sub (hS_fin.mem_toFinset.mp hU_net))
      have hx_dist : ‖x - U‖ < γ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxU
      rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖x‖ = ‖(x - U) + U‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - U‖ + ‖U‖ := norm_add_le _ _
        _ < 1 + γ / 2 := by linarith
    have hμ_pos : μ (Metric.ball (0 : E) 1) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    have hμ_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ :=
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : E) 1).measure_lt_top).ne
    have hmeas_ineq :
        ∑ U ∈ net, μ (Metric.ball U (γ / 2)) ≤ μ (Metric.ball (0 : E) (1 + γ / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      exact measure_mono hunion_sub
    have hball_s : ∀ U : E, μ (Metric.ball U (γ / 2)) =
        ENNReal.ofReal ((γ / 2) ^ (n ^ 2)) * μ (Metric.ball (0 : E) 1) := fun U ↦ by
      rw [μ.addHaar_ball_of_pos U (half_pos hγ), hfinrank]
    have hball_b : μ (Metric.ball (0 : E) (1 + γ / 2)) =
        ENNReal.ofReal ((1 + γ / 2) ^ (n ^ 2)) * μ (Metric.ball (0 : E) 1) := by
      rw [μ.addHaar_ball_of_pos 0 (by positivity), hfinrank]
    simp_rw [hball_s, hball_b, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas_ineq
    have hcancel := (ENNReal.mul_le_mul_iff_left hμ_pos hμ_top).mp hmeas_ineq
    have hreal_ineq : (net.card : ℝ) * (γ / 2) ^ (n ^ 2) ≤ (1 + γ / 2) ^ (n ^ 2) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hcard_le : (net.card : ℝ) ≤ (1 + 2 / γ) ^ (n ^ 2) := by
      rw [← le_div_iff₀ (pow_pos (half_pos hγ) _), ← div_pow] at hreal_ineq
      have hdiv : (1 + γ / 2) / (γ / 2) = 1 + 2 / γ := by field_simp [hγ.ne']; ring
      rwa [hdiv] at hreal_ineq
    exact ⟨net, ⟨U₁, hU₁_mem⟩, fun U hU ↦ hS_sub (hS_fin.mem_toFinset.mp hU), hcard_le, hcov_ball⟩

/-- Fact C.1 (`\label{fact:covering}`, `random_coding_gaussian.tex`, lines 200–207): for
$\gamma \in (0, 1]$, $\mathcal{O}_n$ admits a nonempty internal $\gamma$-net in spectral operator
norm of cardinality at most $(3 / \gamma)^{n^2}$. -/
theorem exists_orthogonalGroup_net (n : ℕ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ net : Finset (Matrix (Fin n) (Fin n) ℝ),
      net.Nonempty ∧
      (∀ U ∈ net, U ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (net.card : ℝ) ≤ (3 / γ) ^ (n ^ 2) ∧
      ∀ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ U₀ ∈ net, ‖U₀ - U‖ ≤ γ := by
  obtain ⟨net, hne, hsub, hcard, hcov⟩ := exists_orthogonalGroup_net_of_pos n hγ₀
  refine ⟨net, hne, hsub, hcard.trans (pow_le_pow_left₀ (by positivity) ?_ (n ^ 2)), hcov⟩
  have h1 : 1 ≤ 1 / γ := (one_le_div hγ₀).mpr hγ₁
  linarith [show 1 + 2 / γ = 1 + 2 * (1 / γ) by ring, show 3 / γ = 3 * (1 / γ) by ring]

/-- Metric covering-number form of Fact C.1: for $\gamma \in (0, 1]$,
$N(\gamma, \mathcal{O}_n, \|\cdot\|_{\mathrm{op}}) \le (3 / \gamma)^{n^2}$. -/
theorem coveringNumber_orthogonalGroup_le (n : ℕ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ N : ℕ,
      Metric.coveringNumber ⟨γ, hγ₀.le⟩
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) = (N : ℕ∞) ∧
      (N : ℝ) ≤ (3 / γ) ^ (n ^ 2) := by
  obtain ⟨net, _, hsub, hcard, hcov⟩ := exists_orthogonalGroup_net n hγ₀ hγ₁
  exact exists_coveringNumber_le_of_finset hsub hcard hcov

/-! ### Covering of the $\ell_1$ Ball and Eigenvalue Simplex -/

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2 : ℝ)).le]
  have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma card_natSimplex_le (d M : ℕ) :
    ((Finset.univ.filter fun m : Fin d → Fin (M + 1) ↦ ∑ i : Fin d, (m i : ℕ) ≤ M).card : ℝ) ≤
      (4 : ℝ) ^ d * (1 + (M : ℝ) / (d : ℝ)) ^ d := by
  set S := Finset.univ.filter fun m : Fin d → Fin (M + 1) ↦ ∑ i : Fin d, (m i : ℕ) ≤ M
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hcard : (S.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
    simpa using hcard
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hcard : (S.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
    simpa using hcard.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set r : ℝ := (M : ℝ) / ((M : ℝ) + (d : ℝ))
  have hr_pos : 0 < r := div_pos hM_pos (add_pos hM_pos hd_pos)
  have hr_lt1 : r < 1 := (div_lt_one (add_pos hM_pos hd_pos)).mpr (by linarith)
  have h1mr : 1 - r = (d : ℝ) / ((M : ℝ) + (d : ℝ)) := by
    simp only [r]; field_simp [(add_pos hM_pos hd_pos).ne']; ring
  have h1mr_pos : 0 < 1 - r := by rw [h1mr]; positivity
  have hgeom : ∑ j : Fin (M + 1), r ^ (j : ℕ) ≤ 1 + (M : ℝ) / (d : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k)]
    have hle1 : (∑ k ∈ Finset.range (M + 1), r ^ k) * (1 - r) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [pow_nonneg hr_pos.le (M + 1)]
    have hdiv := (le_div_iff₀ h1mr_pos).mpr hle1
    have h1div : 1 / (1 - r) = 1 + (M : ℝ) / (d : ℝ) := by
      rw [h1mr]; field_simp [hd_pos.ne', (add_pos hM_pos hd_pos).ne']; ring
    rwa [h1div] at hdiv
  have hsum_S : (S.card : ℝ) * r ^ M ≤ (1 + (M : ℝ) / (d : ℝ)) ^ d := calc
    (S.card : ℝ) * r ^ M = ∑ _m ∈ S, r ^ M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, ∏ i : Fin d, r ^ (m i : ℕ) := Finset.sum_le_sum fun m hm ↦ by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Finset.mem_filter.mp hm).2
    _ ≤ ∑ m : Fin d → Fin (M + 1), ∏ i : Fin d, r ^ (m i : ℕ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _
    _ = (∑ j : Fin (M + 1), r ^ (j : ℕ)) ^ d := by
      rw [← Fintype.prod_sum fun (_ : Fin d) (j : Fin (M + 1)) ↦ r ^ (j : ℕ)]; simp
    _ ≤ (1 + (M : ℝ) / (d : ℝ)) ^ d :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _) hgeom d
  have hrM_pos : 0 < r ^ M := pow_pos hr_pos M
  have hinv_rM : 1 / r ^ M ≤ (4 : ℝ) ^ d := by
    have h1r : 1 / r = 1 + (d : ℝ) / (M : ℝ) := by
      simp only [r]; field_simp [hM_pos.ne', (add_pos hM_pos hd_pos).ne']
    calc
      1 / r ^ M = (1 + (d : ℝ) / (M : ℝ)) ^ M := by rw [← _root_.one_div_pow, h1r]
      _ ≤ (Real.exp ((d : ℝ) / (M : ℝ))) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((d : ℝ) / (M : ℝ))]) M
      _ = Real.exp (d : ℝ) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hM_pos.ne']
      _ = (Real.exp 1) ^ d := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_four d
  calc
    (S.card : ℝ) = (1 / r ^ M) * ((S.card : ℝ) * r ^ M) := by field_simp [hrM_pos.ne']
    _ ≤ (4 : ℝ) ^ d * (1 + (M : ℝ) / (d : ℝ)) ^ d :=
      mul_le_mul hinv_rM hsum_S (by positivity) (by positivity)

/-- Explicit internal covering of the $\ell_1$ unit ball $B_1^d \subseteq \mathbb{R}^d$ in
Euclidean norm $\|\cdot\|_2$ at radius $\delta / \sqrt{d}$ (`\label{fact:covering_Lambda}`,
`random_coding_gaussian.tex`, line 210), with universal constant $c = 8$. -/
theorem exists_l1Ball_net (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ net : Finset (EuclideanSpace ℝ (Fin d)),
      net.Nonempty ∧
      (∀ y ∈ net, ∑ i : Fin d, |y.ofLp i| ≤ 1) ∧
      (net.card : ℝ) ≤ (8 + 8 / δ) ^ d ∧
      ∀ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin d, |x.ofLp i| ≤ 1) →
        ∃ y ∈ net, ‖y - x‖ ≤ δ / √(d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨{0}, Finset.singleton_nonempty 0, fun y hy ↦ ?_, by simp, fun x _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hy]; simp
    · refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      rw [Subsingleton.elim x 0]; simp
  · classical
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    let M : ℕ := ⌊(d : ℝ) / δ⌋₊
    let h : ℝ := δ / (d : ℝ)
    have hh_pos : 0 < h := div_pos hδ hd_pos
    let S_nat : Finset (Fin d → Fin (M + 1)) :=
      Finset.univ.filter fun m : Fin d → Fin (M + 1) ↦ ∑ i : Fin d, (m i : ℕ) ≤ M
    let gridPt : (Fin d → Bool) × (Fin d → Fin (M + 1)) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ WithLp.toLp 2 fun i ↦
        (if p.1 i then ((p.2 i : ℕ) : ℝ) else -((p.2 i : ℕ) : ℝ)) * h
    let net : Finset (EuclideanSpace ℝ (Fin d)) :=
      ((Finset.univ : Finset (Fin d → Bool)) ×ˢ S_nat).image gridPt
    have h0_mem_S : (0 : Fin d → Fin (M + 1)) ∈ S_nat := by simp [S_nat]
    have hne : net.Nonempty :=
      ⟨gridPt (fun _ ↦ true, 0), Finset.mem_image_of_mem gridPt (by simp [h0_mem_S])⟩
    have hM_le : (M : ℝ) ≤ (d : ℝ) / δ := Nat.floor_le (by positivity)
    have hsub : ∀ y ∈ net, ∑ i : Fin d, |y.ofLp i| ≤ 1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨b, m⟩, hbm, rfl⟩
      have hm_sum : ∑ i : Fin d, (m i : ℕ) ≤ M :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hbm).2).2
      have habs : ∀ i : Fin d, |(gridPt (b, m)).ofLp i| = ((m i : ℕ) : ℝ) * h := fun i ↦ by
        simp only [gridPt, abs_mul, abs_of_pos hh_pos]; split_ifs <;> simp
      simp_rw [habs, ← Finset.sum_mul]
      calc
        (∑ i : Fin d, ((m i : ℕ) : ℝ)) * h
          ≤ ((d : ℝ) / δ) * (δ / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right ((by exact_mod_cast hm_sum : _ ≤ (M : ℝ)).trans hM_le)
              hh_pos.le
        _ = 1 := by field_simp [hd_pos.ne', hδ.ne']
    have hcard : (net.card : ℝ) ≤ (8 + 8 / δ) ^ d := by
      have himg : net.card ≤ 2 ^ d * S_nat.card :=
        Finset.card_image_le.trans (by simp [Finset.card_product])
      have hMd : (M : ℝ) / (d : ℝ) ≤ 1 / δ :=
        (div_le_iff₀ hd_pos).mpr (hM_le.trans_eq (by ring))
      calc
        (net.card : ℝ) ≤ (2 : ℝ) ^ d * (S_nat.card : ℝ) := by exact_mod_cast himg
        _ ≤ (2 : ℝ) ^ d * ((4 : ℝ) ^ d * (1 + (M : ℝ) / (d : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left (card_natSimplex_le d M) (by positivity)
        _ ≤ (2 : ℝ) ^ d * ((4 : ℝ) ^ d * (1 + 1 / δ) ^ d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)) (by positivity)
        _ = (8 + 8 / δ) ^ d := by rw [← mul_pow, ← mul_pow]; congr 1; ring
    have hcov : ∀ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin d, |x.ofLp i| ≤ 1) →
        ∃ y ∈ net, ‖y - x‖ ≤ δ / √(d : ℝ) := by
      intro x hx
      let k : Fin d → ℕ := fun i ↦ ⌊|x.ofLp i| / h⌋₊
      have hk_mul_le : ∀ i : Fin d, (k i : ℝ) * h ≤ |x.ofLp i| := fun i ↦
        (le_div_iff₀ hh_pos).mp (Nat.floor_le (by positivity))
      have hk_sum_le_M : ∑ i : Fin d, k i ≤ M := by
        refine Nat.le_floor ((le_div_iff₀ hδ).mpr ?_)
        have h1 : (∑ i : Fin d, (k i : ℝ)) * (δ / (d : ℝ)) ≤ 1 := by
          rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun i _ ↦ hk_mul_le i).trans hx
        have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hd_pos.ne', one_mul] at h2
        simpa [Nat.cast_sum] using h2
      have hk_lt : ∀ i : Fin d, k i < M + 1 := fun i ↦
        Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hk_sum_le_M)
      let m : Fin d → Fin (M + 1) := fun i ↦ ⟨k i, hk_lt i⟩
      let b : Fin d → Bool := fun i ↦ decide (0 ≤ x.ofLp i)
      have hm_S : m ∈ S_nat := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_sum_le_M⟩
      refine ⟨gridPt (b, m), Finset.mem_image_of_mem gridPt (by simp [hm_S]), ?_⟩
      have herr : ∀ i : Fin d, |(gridPt (b, m)).ofLp i - x.ofLp i| ≤ h := by
        intro i
        have hlt : |x.ofLp i| < ((k i : ℝ) + 1) * h :=
          (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one _)
        have hle := hk_mul_le i
        simp only [gridPt, b, m]
        by_cases hxi : 0 ≤ x.ofLp i
        · simp only [decide_eq_true_eq.mpr hxi, ↓reduceIte]
          rw [abs_of_nonneg hxi] at hle hlt; rw [abs_le]; constructor <;> linarith
        · push Not at hxi
          simp only [decide_eq_false (not_le.mpr hxi), Bool.false_eq_true, ↓reduceIte, neg_mul]
          rw [abs_of_neg hxi] at hle hlt; rw [abs_le]; constructor <;> linarith
      rw [PiLp.norm_eq_of_L2]
      have hsq_sum : ∑ i : Fin d, ‖(gridPt (b, m) - x).ofLp i‖ ^ 2 ≤ (δ / √(d : ℝ)) ^ 2 := calc
        ∑ i : Fin d, ‖(gridPt (b, m) - x).ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, h ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (herr i) 2
        _ = (δ / √(d : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, h, div_pow,
            Real.sq_sqrt hd_pos.le]
          field_simp [hd_pos.ne']
      exact (Real.sqrt_le_sqrt hsq_sum).trans_eq (Real.sqrt_sq (by positivity))
    exact ⟨net, hne, hsub, hcard, hcov⟩

/-- Metric covering-number form of Fact C.2 (`\label{fact:covering_Lambda}`,
`random_coding_gaussian.tex`, line 210):
$N(\delta / \sqrt{d}; B_1^d, \|\cdot\|_2) \le (8 + 8 / \delta)^d$ for all $d \ge 0$ and
$\delta > 0$. -/
theorem coveringNumber_l1Ball_le (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ,
      Metric.coveringNumber ⟨δ / √(d : ℝ), by positivity⟩
        {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, |x.ofLp i| ≤ 1} = (N : ℕ∞) ∧
      (N : ℝ) ≤ (8 + 8 / δ) ^ d := by
  obtain ⟨net, _, hsub, hcard, hcov⟩ := exists_l1Ball_net d hδ
  exact exists_coveringNumber_le_of_finset hsub hcard hcov

/-- Sub-simplex consequence of Fact C.2 (`\label{fact:covering_Lambda}`,
`random_coding_gaussian.tex`, lines 212–215): for $\gamma \in (0, 1]$,
$\{s \in \mathbb{R}_+^n : \sum_j s_j \le n\}$ admits a nonempty $(\gamma \sqrt{n})$-covering in
$\|\cdot\|_2$ of size at most $(16 / \gamma)^n$. -/
theorem exists_subsimplex_net (n : ℕ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ net : Finset (Fin n → ℝ),
      net.Nonempty ∧
      (∀ s ∈ net, (∀ j : Fin n, 0 ≤ s j) ∧ ∑ j : Fin n, s j ≤ (n : ℝ)) ∧
      (net.card : ℝ) ≤ (16 / γ) ^ n ∧
      ∀ lam : Fin n → ℝ, (∀ j : Fin n, 0 ≤ lam j) → ∑ j : Fin n, lam j ≤ (n : ℝ) →
        ∃ s ∈ net, √(∑ j : Fin n, (s j - lam j) ^ 2) ≤ γ * √(n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{0}, Finset.singleton_nonempty 0, fun s hs ↦ ?_, by simp, fun _ _ _ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hs]; simp
    · exact ⟨0, Finset.mem_singleton_self 0, by simp⟩
  · classical
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨net₁, hne₁, hsub₁, hcard₁, hcov₁⟩ := exists_l1Ball_net n hγ₀
    let scalePos : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) :=
      fun y j ↦ (n : ℝ) * max 0 (y.ofLp j)
    refine ⟨net₁.image scalePos, hne₁.image scalePos, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
      refine ⟨fun _ ↦ by positivity, ?_⟩
      simp only [scalePos, ← Finset.mul_sum]
      have hmax : ∑ j : Fin n, max 0 (y.ofLp j) ≤ 1 :=
        (Finset.sum_le_sum fun j _ ↦ max_le (abs_nonneg _) (le_abs_self _)).trans (hsub₁ y hy)
      linarith [mul_le_of_le_one_right hn_pos.le hmax]
    · have h1div : 1 ≤ 1 / γ := (one_le_div hγ₀).mpr hγ₁
      refine (Nat.cast_le.mpr Finset.card_image_le).trans (hcard₁.trans ?_)
      refine pow_le_pow_left₀ (by positivity) ?_ n
      linarith [show 8 + 8 / γ = 8 + 8 * (1 / γ) by ring, show 16 / γ = 16 * (1 / γ) by ring]
    · intro lam hlam hsum_lam
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ lam j / (n : ℝ)
      have hx_l1 : ∑ j : Fin n, |x.ofLp j| ≤ 1 := by
        have hnn : ∀ j : Fin n, |x.ofLp j| = lam j / (n : ℝ) := fun j ↦
          abs_of_nonneg (div_nonneg (hlam j) hn_pos.le)
        simp_rw [hnn, ← Finset.sum_div]
        exact (div_le_one hn_pos).mpr hsum_lam
      obtain ⟨y, hy, hdist⟩ := hcov₁ x hx_l1
      refine ⟨scalePos y, Finset.mem_image_of_mem scalePos hy, ?_⟩
      have hsq : ∑ j : Fin n, (scalePos y j - lam j) ^ 2 ≤ (n : ℝ) ^ 2 * ‖y - x‖ ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hxj : 0 ≤ x.ofLp j := div_nonneg (hlam j) hn_pos.le
        have hlip : |max 0 (y.ofLp j) - x.ofLp j| ≤ |y.ofLp j - x.ofLp j| := by
          rcases le_total 0 (y.ofLp j) with hyj | hyj
          · rw [max_eq_right hyj]
          · rw [max_eq_left hyj, zero_sub, abs_neg, abs_of_nonneg hxj,
              abs_of_nonpos (by linarith)]
            linarith
        have hmul_eq : scalePos y j - lam j = (n : ℝ) * (max 0 (y.ofLp j) - x.ofLp j) := by
          simp only [scalePos, x]; field_simp [hn_pos.ne']
        rw [hmul_eq, mul_pow, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs (max 0 (y.ofLp j) - _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
      calc
        √(∑ j : Fin n, (scalePos y j - lam j) ^ 2)
          ≤ √((n : ℝ) ^ 2 * ‖y - x‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (n : ℝ) * ‖y - x‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le, Real.sqrt_sq (norm_nonneg _)]
        _ ≤ (n : ℝ) * (γ / √(n : ℝ)) := mul_le_mul_of_nonneg_left hdist hn_pos.le
        _ = γ * √(n : ℝ) := by
          have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
          rw [mul_div_assoc', mul_comm (n : ℝ) γ, mul_div_assoc]
          congr 1
          exact (div_eq_iff hsqrtn_pos.ne').mpr (Real.mul_self_sqrt hn_pos.le).symm

/-- Euclidean projection of a sub-simplex vector $\tilde{s} \in \mathbb{R}_+^n$ ($\sum_j \tilde{s}_j
\le n$) onto the trace-$n$ simplex $\{s \in \mathbb{R}_+^n : \sum_j s_j = n\}$
(`random_coding_gaussian.tex`, line 217). -/
noncomputable def simplexProj {n : ℕ} (s : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ s j + ((n : ℝ) - ∑ k : Fin n, s k) / (n : ℝ)

theorem simplexProj_def {n : ℕ} (s : Fin n → ℝ) :
    simplexProj s = fun j ↦ s j + ((n : ℝ) - ∑ k : Fin n, s k) / (n : ℝ) := by
  rfl

@[simp]
theorem simplexProj_apply {n : ℕ} (s : Fin n → ℝ) (j : Fin n) :
    simplexProj s j = s j + ((n : ℝ) - ∑ k : Fin n, s k) / (n : ℝ) := by
  rfl

theorem simplexProj_nonneg {n : ℕ} {s : Fin n → ℝ} (hs : ∀ j, 0 ≤ s j)
    (hsum : ∑ j : Fin n, s j ≤ (n : ℝ)) (j : Fin n) :
    0 ≤ simplexProj s j := by
  rw [simplexProj_apply]
  exact add_nonneg (hs j) (div_nonneg (sub_nonneg.mpr hsum) (Nat.cast_nonneg n))

theorem sum_simplexProj {n : ℕ} (s : Fin n → ℝ) :
    ∑ j : Fin n, simplexProj s j = (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [simplexProj_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp [hn_ne]; ring

/-- Orthogonal-projection Pythagorean identity confirming `simplexProj s` minimizes
$\|s' - s\|_2^2$ over $\{s' \in \mathbb{R}^n : \sum_j s'_j = n\}$ (`random_coding_gaussian.tex`,
line 217) and contracts Euclidean distance to every $\lambda$ with $\sum_j \lambda_j = n$. -/
theorem sq_dist_simplexProj_le {n : ℕ} (s lam : Fin n → ℝ)
    (hlam_sum : ∑ j : Fin n, lam j = (n : ℝ)) :
    ∑ j : Fin n, (simplexProj s j - lam j) ^ 2 +
        ∑ j : Fin n, (s j - simplexProj s j) ^ 2 =
      ∑ j : Fin n, (s j - lam j) ^ 2 := by
  set c := ((n : ℝ) - ∑ k : Fin n, s k) / (n : ℝ)
  have hdiff : ∀ j : Fin n, s j - simplexProj s j = -c := fun j ↦ by simp [simplexProj_apply, c]
  have hsum_zero : ∑ j : Fin n, (simplexProj s j - lam j) = 0 := by
    rw [Finset.sum_sub_distrib, sum_simplexProj, hlam_sum, sub_self]
  have hexp : ∑ j : Fin n, (s j - lam j) ^ 2 =
      ∑ j : Fin n, (simplexProj s j - lam j) ^ 2 +
        (-2 * c) * ∑ j : Fin n, (simplexProj s j - lam j) +
        ∑ j : Fin n, (s j - simplexProj s j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : s j - lam j = (simplexProj s j - lam j) + (s j - simplexProj s j) := by ring
    rw [hsplit, hdiff j]; ring
  rw [hexp, hsum_zero, mul_zero, add_zero]

/-- Corollary of Fact C.2 (`random_coding_gaussian.tex`, lines 218–223, with `=` on line 221
repaired to `≤`; see `Papers.arxiv_2602_05790.Errata`): for $\gamma \in (0, 1]$,
$\{s \in \mathbb{R}_+^n : \sum_j s_j = n\}$ admits a nonempty $(\gamma \sqrt{n})$-covering in
$\|\cdot\|_2$ of size at most $(16 / \gamma)^n$. -/
theorem exists_simplex_net (n : ℕ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    ∃ net : Finset (Fin n → ℝ),
      net.Nonempty ∧
      (∀ s ∈ net, (∀ j : Fin n, 0 ≤ s j) ∧ ∑ j : Fin n, s j = (n : ℝ)) ∧
      (net.card : ℝ) ≤ (16 / γ) ^ n ∧
      ∀ lam : Fin n → ℝ, (∀ j : Fin n, 0 ≤ lam j) → ∑ j : Fin n, lam j = (n : ℝ) →
        ∃ s ∈ net, √(∑ j : Fin n, (s j - lam j) ^ 2) ≤ γ * √(n : ℝ) := by
  classical
  obtain ⟨net₀, hne₀, hsub₀, hcard₀, hcov₀⟩ := exists_subsimplex_net n hγ₀ hγ₁
  refine ⟨net₀.image simplexProj, hne₀.image simplexProj, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, rfl⟩
    exact ⟨simplexProj_nonneg (hsub₀ s₀ hs₀).1 (hsub₀ s₀ hs₀).2, sum_simplexProj s₀⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hcard₀
  · intro lam hlam hlam_sum
    obtain ⟨s₀, hs₀, hdist₀⟩ := hcov₀ lam hlam hlam_sum.le
    refine ⟨simplexProj s₀, Finset.mem_image_of_mem simplexProj hs₀, ?_⟩
    have hpyth := sq_dist_simplexProj_le s₀ lam hlam_sum
    have hnn : 0 ≤ ∑ j : Fin n, (s₀ j - simplexProj s₀ j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (Real.sqrt_le_sqrt (by linarith)).trans hdist₀

end Papers.arxiv_2602_05790
