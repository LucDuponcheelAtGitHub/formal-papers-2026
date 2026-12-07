module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain-Sol Sznitman, Klaus Widmayer, "On
   Large Drift Enhancement for the Relaxation Time of Averages", arXiv:2610.12425,
   https://arxiv.org/abs/2610.12425v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12425.SemigroupGeneration
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Sequences

/-!
# Main Results: Singular Value Gap and Relaxation Time of Averages

Formalizes the main theorems of Section 1 of Sznitman and Widmayer (`arXiv:2610.12425`):

- **Lemma 1.1 (`(1.6)`)**: `AbstractSetup.exists_minimizer_singularValueGapSq` — attainment of the
  infimum `γ_a = inf { ‖L_a f‖² : f ∈ H², ‖f‖ = 1 }` at a unit vector `f_a ∈ H²`.
- **Proposition 1.2 (`(1.11)`–`(1.12)`)**: `AbstractSetup.singularValueGapSq_ge_sub_sq_add` and
  `AbstractSetup.singularValueGapSq_add_ge` — quantitative lower and upper coercivity estimates at a
  minimizer `f_a`.
- **Theorem 1.3 (`(1.17)`–`(1.19)`)**: `AbstractSetup.tendsto_singularValueGapSq_atTop_iff` and
  `AbstractSetup.bddAbove_singularValueGapSq_of_not_tendsto` — dichotomy `lim_{a → ∞} γ_a = ∞` iff
  `ker(B) ∩ H¹ = {0}`, and `sup_{a ≥ 0} γ_a < ∞` otherwise.
- **Theorem 1.4 (`(1.35)`–`(1.37)`)**: `AbstractSetup.tendsto_relaxationTimeAvg_atTop_iff` and
  `AbstractSetup.exists_pos_lower_bound_relaxationTimeAvg` — dichotomy
  `lim_{a → ∞} \overline{τ}_{rel}((Q^a_t)_{t ≥ 0}) = 0` iff `ker(B) ∩ H¹ = {0}`, and
  `inf_{a ≥ 0} \overline{τ}_{rel}((Q^a_t)_{t ≥ 0}) > 0` otherwise.

## Source correspondence

- Lemma 1.1 (`(1.6)`–`(1.10)`): `AbstractSetup.exists_minimizer_singularValueGapSq`.
- Proposition 1.2 (`(1.11)`–`(1.16)`): `AbstractSetup.singularValueGapSq_ge_sub_sq_add`,
  `AbstractSetup.singularValueGapSq_add_ge`.
- Theorem 1.3 (`(1.17)`–`(1.30)`): `AbstractSetup.tendsto_singularValueGapSq_atTop_iff`,
  `AbstractSetup.bddAbove_singularValueGapSq_of_not_tendsto`.
- Theorem 1.4 (`(1.35)`–`(1.37)`): `AbstractSetup.tendsto_relaxationTimeAvg_atTop_iff`,
  `AbstractSetup.exists_pos_lower_bound_relaxationTimeAvg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2610_12425

namespace AbstractSetup

private theorem tendsto_sum_range {α : Type*} {f : ℕ → α → ℝ} {c : ℕ → ℝ} {l : Filter α}
    (hf : ∀ k, Tendsto (fun n ↦ f k n) l (𝓝 (c k))) (K : ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range K, f k n) l (𝓝 (∑ k ∈ Finset.range K, c k)) := by
  induction K with
  | zero => simp [tendsto_const_nhds]
  | succ K ih =>
    simpa [Finset.sum_range_succ] using ih.add (hf K)

variable (S : AbstractSetup)

/-! ### Lemma 1.1: Attainment of the Singular Value Gap `(1.6)` -/

private theorem abs_mul_norm_B_le (a : ℝ) :
    ∃ c_a : ℝ, 0 < c_a ∧
      ∀ g : S.H2, |a| * ‖S.B (S.toH1 g)‖ ≤ (1 / 2) * ‖S.D g‖ + c_a * ‖(g : S.H)‖ := by
  let c_tilde : ℝ := (S.c₁ * |a|) ^ 2
  have hct_nonneg : 0 ≤ c_tilde := sq_nonneg _
  refine ⟨c_tilde + 1, by positivity, fun g ↦ ?_⟩
  have hB1 : ‖S.B (S.toH1 g)‖ ≤ S.c₁ * normH1 S.eigenval S.basis (g : S.H) :=
    S.B_bound_H1 (S.toH1 g)
  have hB_sq : (|a| * ‖S.B (S.toH1 g)‖) ^ 2 ≤
      c_tilde * normSqH1 S.eigenval S.basis (g : S.H) := by
    have hmul :
        |a| * ‖S.B (S.toH1 g)‖ ≤ (S.c₁ * |a|) * normH1 S.eigenval S.basis (g : S.H) := by
      calc |a| * ‖S.B (S.toH1 g)‖ ≤ |a| * (S.c₁ * normH1 S.eigenval S.basis (g : S.H)) :=
            mul_le_mul_of_nonneg_left hB1 (abs_nonneg a)
        _ = (S.c₁ * |a|) * normH1 S.eigenval S.basis (g : S.H) := by ring
    calc (|a| * ‖S.B (S.toH1 g)‖) ^ 2
        ≤ ((S.c₁ * |a|) * normH1 S.eigenval S.basis (g : S.H)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (abs_nonneg a) (norm_nonneg _)) hmul 2
      _ = c_tilde * (normH1 S.eigenval S.basis (g : S.H)) ^ 2 := by dsimp [c_tilde]; ring
      _ = c_tilde * normSqH1 S.eigenval S.basis (g : S.H) := by
          rw [normH1_sq S.eigenval_zero_pos S.eigenval_monotone]
  have hsum1 : Summable fun k ↦ c_tilde * (S.eigenval k * (S.basis.repr (g : S.H) k) ^ 2) :=
    (S.memH1_of_H2 g).mul_left c_tilde
  have hsum2 : Summable fun k ↦
      (1 / 4) * ((S.eigenval k) ^ 2 * (S.basis.repr (g : S.H) k) ^ 2) +
        c_tilde ^ 2 * (S.basis.repr (g : S.H) k) ^ 2 :=
    (g.2.mul_left (1 / 4)).add ((summable_repr_sq S.basis (g : S.H)).mul_left (c_tilde ^ 2))
  have hseries : c_tilde * normSqH1 S.eigenval S.basis (g : S.H) ≤
      (1 / 4) * normSqH2 S.eigenval S.basis (g : S.H) + c_tilde ^ 2 * ‖(g : S.H)‖ ^ 2 := by
    simp only [normSqH1_def, normSqH2_def]
    rw [norm_sq_eq_tsum_repr S.basis, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (g.2.mul_left (1 / 4)).tsum_add
        ((summable_repr_sq S.basis (g : S.H)).mul_left (c_tilde ^ 2))]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum1 hsum2
    nlinarith [sq_nonneg (S.eigenval k / 2 - c_tilde), sq_nonneg (S.basis.repr (g : S.H) k)]
  have hD_sq : (1 / 4) * normSqH2 S.eigenval S.basis (g : S.H) + c_tilde ^ 2 * ‖(g : S.H)‖ ^ 2 ≤
      ((1 / 2) * ‖S.D g‖ + (c_tilde + 1) * ‖(g : S.H)‖) ^ 2 := by
    rw [S.normSqH2_eq_norm_D_sq g]
    have hcross : 0 ≤ (c_tilde + 1) * ‖S.D g‖ * ‖(g : S.H)‖ := by positivity
    have hquad_c : 0 ≤ (2 * c_tilde + 1) * ‖(g : S.H)‖ ^ 2 := by positivity
    have hexp : ((1 / 2) * ‖S.D g‖ + (c_tilde + 1) * ‖(g : S.H)‖) ^ 2 =
        (1 / 4) * ‖S.D g‖ ^ 2 + c_tilde ^ 2 * ‖(g : S.H)‖ ^ 2 +
          (c_tilde + 1) * ‖S.D g‖ * ‖(g : S.H)‖ + (2 * c_tilde + 1) * ‖(g : S.H)‖ ^ 2 := by ring
    linarith
  have hsq_tot : (|a| * ‖S.B (S.toH1 g)‖) ^ 2 ≤
      ((1 / 2) * ‖S.D g‖ + (c_tilde + 1) * ‖(g : S.H)‖) ^ 2 :=
    hB_sq.trans (hseries.trans hD_sq)
  have hnonneg_lhs : 0 ≤ |a| * ‖S.B (S.toH1 g)‖ := by positivity
  have hnonneg_rhs : 0 ≤ (1 / 2) * ‖S.D g‖ + (c_tilde + 1) * ‖(g : S.H)‖ := by positivity
  nlinarith

private theorem half_norm_D_sub_le_norm_L (a : ℝ) :
    ∃ c_a : ℝ, 0 < c_a ∧
      ∀ g : S.H2, ‖(g : S.H)‖ = 1 → (1 / 2) * ‖S.D g‖ - c_a ≤ ‖S.L a g‖ := by
  obtain ⟨c_a, hc_pos, hc⟩ := S.abs_mul_norm_B_le a
  refine ⟨c_a, hc_pos, fun g hg ↦ ?_⟩
  have htri : ‖S.D g‖ - |a| * ‖S.B (S.toH1 g)‖ ≤ ‖S.L a g‖ := by
    have h1 : ‖S.D g‖ = ‖S.L a g - a • S.B (S.toH1 g)‖ := by
      simp [S.L_apply]
    have h2 : ‖S.L a g - a • S.B (S.toH1 g)‖ ≤ ‖S.L a g‖ + ‖a • S.B (S.toH1 g)‖ :=
      norm_sub_le _ _
    rw [← h1, norm_smul, Real.norm_eq_abs] at h2
    linarith
  have hB := hc g
  rw [hg, mul_one] at hB
  linarith

/-- **Lemma 1.1 (`(1.6)`)**: For every `a : ℝ`, the infimum defining `γ_a` is attained at some
unit vector `f_a ∈ H²`. -/
theorem exists_minimizer_singularValueGapSq (a : ℝ) :
    ∃ f_a : S.H2, ‖(f_a : S.H)‖ = 1 ∧ ‖S.L a f_a‖ ^ 2 = S.singularValueGapSq a := by
  obtain ⟨u, _hu_anti, hu_tendsto, hu_mem⟩ :=
    exists_seq_tendsto_sInf (S.singularValueSet_nonempty a) (S.singularValueSet_bddBelow a)
  have hu_ex : ∀ n, ∃ f : S.H2, ‖(f : S.H)‖ = 1 ∧ u n = ‖S.L a f‖ ^ 2 := fun n ↦ hu_mem n
  choose g hg_norm hg_eq using hu_ex
  have hlim_L : Tendsto (fun n ↦ ‖S.L a (g n)‖ ^ 2) atTop (𝓝 (S.singularValueGapSq a)) :=
    (hu_tendsto : Tendsto u atTop (𝓝 (S.singularValueGapSq a))).congr (fun n ↦ hg_eq n)
  obtain ⟨B_ub, hB_ev⟩ := hlim_L.isBoundedUnder_le
  obtain ⟨N_ub, hN_ub⟩ := Filter.eventually_atTop.mp hB_ev
  let B_L : ℝ := max B_ub 0 + ∑ i ∈ Finset.range N_ub, ‖S.L a (g i)‖ ^ 2
  have hB_L : ∀ n, ‖S.L a (g n)‖ ^ 2 ≤ B_L := by
    intro n
    by_cases hn : N_ub ≤ n
    · exact (hN_ub n hn).trans (le_add_of_le_of_nonneg (le_max_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    · have hmem : n ∈ Finset.range N_ub := Finset.mem_range.mpr (not_le.mp hn)
      have hle : ‖S.L a (g n)‖ ^ 2 ≤ ∑ i ∈ Finset.range N_ub, ‖S.L a (g i)‖ ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ ‖S.L a (g i)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
      exact hle.trans (le_add_of_nonneg_of_le (le_max_right _ _) le_rfl)
  obtain ⟨c_a, hc_pos, hD_coerc⟩ := S.half_norm_D_sub_le_norm_L a
  let M : ℝ := 2 * (|B_L| + 1 + c_a)
  have hM_nonneg : 0 ≤ M := by positivity
  have hD_bound : ∀ n, normH2 S.eigenval S.basis (g n : S.H) ≤ M := by
    intro n
    have h1 : ‖S.L a (g n)‖ ^ 2 ≤ B_L := hB_L n
    have h2 : ‖S.L a (g n)‖ ≤ |B_L| + 1 := by
      nlinarith [norm_nonneg (S.L a (g n)), le_abs_self B_L]
    have h3 : (1 / 2) * ‖S.D (g n)‖ - c_a ≤ ‖S.L a (g n)‖ := hD_coerc (g n) (hg_norm n)
    have h4 : ‖S.D (g n)‖ ≤ M := by dsimp [M]; linarith
    have hsq : (normH2 S.eigenval S.basis (g n : S.H)) ^ 2 ≤ M ^ 2 := by
      rw [normH2_sq S.eigenval S.basis, S.normSqH2_eq_norm_D_sq (g n)]
      exact pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [normH2_nonneg S.eigenval S.basis (g n : S.H)]
  have hD_sq_bound : ∀ n, normSqH2 S.eigenval S.basis (g n : S.H) ≤ M ^ 2 := by
    intro n
    rw [← normH2_sq S.eigenval S.basis]
    exact pow_le_pow_left₀ (normH2_nonneg S.eigenval S.basis _) (hD_bound n) 2
  obtain ⟨φ, g_star, hφ_mono, _hg_star_H2, hlim_repr, _hH1_tendsto, hH_tendsto,
    hB_tendsto, hD_weak⟩ := S.exists_subseq_weakH2_strongH1 hM_nonneg hD_bound
  have hg_star_norm : ‖(g_star : S.H)‖ = 1 := by
    have hlim_norm : Tendsto (fun n ↦ ‖(g (φ n) : S.H)‖) atTop (𝓝 ‖(g_star : S.H)‖) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hH_tendsto
      simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (g (φ n) : S.H) (g_star : S.H)
    have hconst : Tendsto (fun n ↦ ‖(g (φ n) : S.H)‖) atTop (𝓝 1) := by
      simp [hg_norm]
    exact tendsto_nhds_unique hlim_norm hconst
  have hmem_Icc : ∀ n, normSqH2 S.eigenval S.basis (g (φ n) : S.H) ∈ Set.Icc 0 (M ^ 2) :=
    fun n ↦ ⟨normSqH2_nonneg S.eigenval S.basis _, hD_sq_bound (φ n)⟩
  obtain ⟨L2, _hL2_mem, ψ, hψ_mono, hL2_tendsto⟩ := isCompact_Icc.tendsto_subseq hmem_Icc
  have hg_star_le_L2 : normSqH2 S.eigenval S.basis (g_star : S.H) ≤ L2 := by
    have hfin : ∀ K : ℕ,
        ∑ k ∈ Finset.range K,
          (S.eigenval k) ^ 2 * (S.basis.repr (g_star : S.H) k) ^ 2 ≤ L2 := by
      intro K
      have hlim_K : Tendsto
          (fun n ↦ ∑ k ∈ Finset.range K,
            (S.eigenval k) ^ 2 * (S.basis.repr (g (φ (ψ n)) : S.H) k) ^ 2)
          atTop
          (𝓝 (∑ k ∈ Finset.range K,
            (S.eigenval k) ^ 2 * (S.basis.repr (g_star : S.H) k) ^ 2)) := by
        refine tendsto_sum_range (fun k ↦ Tendsto.const_mul _ ?_) K
        exact ((hlim_repr k).comp hψ_mono.tendsto_atTop).pow 2
      refine le_of_tendsto_of_tendsto hlim_K hL2_tendsto (Eventually.of_forall fun n ↦ ?_)
      exact Summable.sum_le_tsum (Finset.range K)
        (fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (g (φ (ψ n))).2
    exact le_of_tendsto' g_star.2.hasSum.tendsto_sum_nat hfin
  have hDB_tendsto :
      Tendsto (fun n ↦ ⟪S.D (g (φ (ψ n))), S.B (S.toH1 (g (φ (ψ n))))⟫_ℝ) atTop
        (𝓝 ⟪S.D g_star, S.B (S.toH1 g_star)⟫_ℝ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hB_sub := Metric.tendsto_atTop.mp (hB_tendsto.comp hψ_mono.tendsto_atTop)
      (ε / (2 * (M + 1))) (div_pos hε (by positivity))
    have hD_sub := Metric.tendsto_atTop.mp
      ((hD_weak (S.B (S.toH1 g_star))).comp hψ_mono.tendsto_atTop) (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := hB_sub
    obtain ⟨N₂, hN₂⟩ := hD_sub
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 := hN₁ n (le_of_max_le_left hn)
    have hn2 := hN₂ n (le_of_max_le_right hn)
    rw [dist_eq_norm] at hn1
    rw [Real.dist_eq] at hn2
    have hD_norm : ‖S.D (g (φ (ψ n)))‖ ≤ M := by
      have hsq : ‖S.D (g (φ (ψ n)))‖ ^ 2 ≤ M ^ 2 := by
        rw [← S.normSqH2_eq_norm_D_sq]
        exact hD_sq_bound (φ (ψ n))
      nlinarith [norm_nonneg (S.D (g (φ (ψ n))))]
    have hsplit : ⟪S.D (g (φ (ψ n))), S.B (S.toH1 (g (φ (ψ n))))⟫_ℝ -
        ⟪S.D g_star, S.B (S.toH1 g_star)⟫_ℝ =
        ⟪S.D (g (φ (ψ n))), S.B (S.toH1 (g (φ (ψ n)))) - S.B (S.toH1 g_star)⟫_ℝ +
          (⟪S.D (g (φ (ψ n))), S.B (S.toH1 g_star)⟫_ℝ -
            ⟪S.D g_star, S.B (S.toH1 g_star)⟫_ℝ) := by
      rw [inner_sub_right]
      ring
    rw [Real.dist_eq, hsplit]
    have hterm1 :
        |⟪S.D (g (φ (ψ n))), S.B (S.toH1 (g (φ (ψ n)))) - S.B (S.toH1 g_star)⟫_ℝ| ≤ ε / 2 := by
      dsimp only [Function.comp_apply] at hn1
      calc |⟪S.D (g (φ (ψ n))), S.B (S.toH1 (g (φ (ψ n)))) - S.B (S.toH1 g_star)⟫_ℝ|
          ≤ ‖S.D (g (φ (ψ n)))‖ * ‖S.B (S.toH1 (g (φ (ψ n)))) - S.B (S.toH1 g_star)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (M + 1) * (ε / (2 * (M + 1))) :=
            mul_le_mul (by linarith) hn1.le (norm_nonneg _) (by linarith)
        _ = ε / 2 := by
            have hM1 : (M + 1 : ℝ) ≠ 0 := by linarith
            field_simp
    dsimp only [Function.comp_apply] at hn2
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hB_norm_tendsto :
      Tendsto (fun n ↦ ‖S.B (S.toH1 (g (φ (ψ n))))‖ ^ 2) atTop
        (𝓝 (‖S.B (S.toH1 g_star)‖ ^ 2)) :=
    ((hB_tendsto.comp hψ_mono.tendsto_atTop).norm).pow 2
  have hexpand : ∀ u : S.H2,
      ‖S.L a u‖ ^ 2 = normSqH2 S.eigenval S.basis (u : S.H) +
        2 * a * ⟪S.D u, S.B (S.toH1 u)⟫_ℝ + a ^ 2 * ‖S.B (S.toH1 u)‖ ^ 2 := by
    intro u
    have hL_eq : S.L a u = S.D u + a • S.B (S.toH1 u) := rfl
    rw [hL_eq, norm_add_sq_real, S.normSqH2_eq_norm_D_sq, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hlim_rhs : Tendsto (fun n ↦ ‖S.L a (g (φ (ψ n)))‖ ^ 2) atTop
      (𝓝 (L2 + 2 * a * ⟪S.D g_star, S.B (S.toH1 g_star)⟫_ℝ +
        a ^ 2 * ‖S.B (S.toH1 g_star)‖ ^ 2)) := by
    simp_rw [hexpand]
    exact (hL2_tendsto.add (hDB_tendsto.const_mul (2 * a))).add (hB_norm_tendsto.const_mul (a ^ 2))
  have hlim_lhs : Tendsto (fun n ↦ ‖S.L a (g (φ (ψ n)))‖ ^ 2) atTop
      (𝓝 (S.singularValueGapSq a)) :=
    hlim_L.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hgamma_eq : S.singularValueGapSq a =
      L2 + 2 * a * ⟪S.D g_star, S.B (S.toH1 g_star)⟫_ℝ + a ^ 2 * ‖S.B (S.toH1 g_star)‖ ^ 2 :=
    tendsto_nhds_unique hlim_lhs hlim_rhs
  have hle_gamma : ‖S.L a g_star‖ ^ 2 ≤ S.singularValueGapSq a := by
    rw [hexpand, hgamma_eq]
    linarith
  have hge_gamma : S.singularValueGapSq a ≤ ‖S.L a g_star‖ ^ 2 :=
    csInf_le (S.singularValueSet_bddBelow a) ⟨g_star, hg_star_norm, rfl⟩
  exact ⟨g_star, hg_star_norm, le_antisymm hle_gamma hge_gamma⟩

/-- Positivity of `γ_a` for every `a : ℝ`, following immediately from Lemma 1.1. -/
theorem singularValueGapSq_pos (a : ℝ) : 0 < S.singularValueGapSq a := by
  obtain ⟨f_a, hfnorm, hfeq⟩ := S.exists_minimizer_singularValueGapSq a
  have hinner : normSqH1 S.eigenval S.basis (f_a : S.H) ≤ ‖S.L a f_a‖ := by
    have h1 : |⟪S.L a f_a, (f_a : S.H)⟫_ℝ| ≤ ‖S.L a f_a‖ * ‖(f_a : S.H)‖ :=
      abs_real_inner_le_norm _ _
    rw [S.inner_L_self a f_a, abs_neg,
      abs_of_nonneg (normSqH1_nonneg S.eigenval_zero_pos S.eigenval_monotone S.basis _),
      hfnorm, mul_one] at h1
    exact h1
  have hpoinc : S.eigenval 0 ≤ normSqH1 S.eigenval S.basis (f_a : S.H) := by
    have h0 := eigenval_zero_mul_norm_sq_le_normSqH1 S.eigenval_monotone (S.memH1_of_H2 f_a)
    rwa [hfnorm, one_pow, mul_one] at h0
  have hpos : 0 < ‖S.L a f_a‖ ^ 2 := by
    have : 0 < ‖S.L a f_a‖ := lt_of_lt_of_le S.eigenval_zero_pos (hpoinc.trans hinner)
    exact sq_pos_of_pos this
  rwa [hfeq] at hpos

/-- Positivity of the lowest singular value `s(L_a) = √γ_a` for every `a : ℝ`. -/
theorem lowestSingularValue_pos (a : ℝ) : 0 < S.lowestSingularValue a :=
  Real.sqrt_pos.mpr (S.singularValueGapSq_pos a)

/-! ### Proposition 1.2: Coercivity Bounds at a Minimizer `(1.11)`–`(1.12)` -/

/-- **Proposition 1.2 (`(1.11)`)**: For `a ≥ 0` and a unit minimizer `f_a ∈ H²`,
`γ_a ≥ (‖f_a‖₂ - a ‖B f_a‖)² + a (‖B f_a‖ / ‖f_a‖₂) ‖f_a‖₁⁴`. -/
theorem singularValueGapSq_ge_sub_sq_add {a : ℝ} (ha : 0 ≤ a) {f_a : S.H2}
    (hfnorm : ‖(f_a : S.H)‖ = 1) (hmin : ‖S.L a f_a‖ ^ 2 = S.singularValueGapSq a) :
    (normH2 S.eigenval S.basis (f_a : S.H) - a * ‖S.B (S.toH1 f_a)‖) ^ 2 +
      a * (‖S.B (S.toH1 f_a)‖ / normH2 S.eigenval S.basis (f_a : S.H)) *
        (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 ≤ S.singularValueGapSq a := by
  let lam : ℝ := normSqH1 S.eigenval S.basis (f_a : S.H)
  have hH2_eq_D : normH2 S.eigenval S.basis (f_a : S.H) = ‖S.D f_a‖ := by
    have hsq : (normH2 S.eigenval S.basis (f_a : S.H)) ^ 2 = ‖S.D f_a‖ ^ 2 := by
      rw [normH2_sq S.eigenval S.basis, S.normSqH2_eq_norm_D_sq]
    nlinarith [normH2_nonneg S.eigenval S.basis (f_a : S.H), norm_nonneg (S.D f_a)]
  have hH2_pos : 0 < normH2 S.eigenval S.basis (f_a : S.H) := by
    have h0 := eigenval_zero_mul_norm_sq_le_normSqH1 S.eigenval_monotone (S.memH1_of_H2 f_a)
    rw [hfnorm, one_pow, mul_one] at h0
    have h1 := eigenval_zero_mul_normSqH1_le_normSqH2 S.eigenval_zero_pos S.eigenval_monotone f_a.2
    have hsq_pos : 0 < (normH2 S.eigenval S.basis (f_a : S.H)) ^ 2 := by
      rw [normH2_sq S.eigenval S.basis]
      nlinarith [S.eigenval_zero_pos]
    nlinarith [normH2_nonneg S.eigenval S.basis (f_a : S.H)]
  have horth_f : ⟪(f_a : S.H), S.B (S.toH1 f_a)⟫_ℝ = 0 :=
    S.inner_B_self (S.toH1 f_a)
  have hinner_shift : ⟪S.D f_a + lam • (f_a : S.H), S.B (S.toH1 f_a)⟫_ℝ =
      ⟪S.D f_a, S.B (S.toH1 f_a)⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, horth_f, mul_zero, add_zero]
  have hshift_sq : ‖S.D f_a + lam • (f_a : S.H)‖ ^ 2 =
      (normH2 S.eigenval S.basis (f_a : S.H)) ^ 2 -
        (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 := by
    rw [norm_add_sq_real, ← S.normSqH2_eq_norm_D_sq,
      ← normH2_sq S.eigenval S.basis,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, hfnorm, mul_one, sq_abs]
    have hlam_eq : lam = -⟪S.D f_a, (f_a : S.H)⟫_ℝ := S.normSqH1_eq_neg_inner_D f_a
    have h1_4 : (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 = lam ^ 2 := by
      have : (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 =
          ((normH1 S.eigenval S.basis (f_a : S.H)) ^ 2) ^ 2 := by ring
      rw [this, normH1_sq S.eigenval_zero_pos S.eigenval_monotone]
    rw [h1_4, show ⟪S.D f_a, (f_a : S.H)⟫_ℝ = -lam by linarith]
    ring
  have hshift_le : ‖S.D f_a + lam • (f_a : S.H)‖ ≤ normH2 S.eigenval S.basis (f_a : S.H) := by
    have hsq : ‖S.D f_a + lam • (f_a : S.H)‖ ^ 2 ≤
        (normH2 S.eigenval S.basis (f_a : S.H)) ^ 2 := by
      rw [hshift_sq]
      nlinarith [sq_nonneg ((normH1 S.eigenval S.basis (f_a : S.H)) ^ 2)]
    nlinarith [norm_nonneg (S.D f_a + lam • (f_a : S.H)), hH2_pos]
  have hdiff_ge : (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 /
      (2 * normH2 S.eigenval S.basis (f_a : S.H)) ≤
      ‖S.D f_a‖ - ‖S.D f_a + lam • (f_a : S.H)‖ := by
    have hden_pos : 0 < normH2 S.eigenval S.basis (f_a : S.H) +
        ‖S.D f_a + lam • (f_a : S.H)‖ := by
      linarith [norm_nonneg (S.D f_a + lam • (f_a : S.H))]
    have hden_le : normH2 S.eigenval S.basis (f_a : S.H) +
        ‖S.D f_a + lam • (f_a : S.H)‖ ≤ 2 * normH2 S.eigenval S.basis (f_a : S.H) := by
      linarith
    have hid : (normH2 S.eigenval S.basis (f_a : S.H) - ‖S.D f_a + lam • (f_a : S.H)‖) *
        (normH2 S.eigenval S.basis (f_a : S.H) + ‖S.D f_a + lam • (f_a : S.H)‖) =
        (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 := by
      linarith [hshift_sq]
    rw [← hH2_eq_D, div_le_iff₀ (by positivity)]
    calc (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4
        = (normH2 S.eigenval S.basis (f_a : S.H) - ‖S.D f_a + lam • (f_a : S.H)‖) *
            (normH2 S.eigenval S.basis (f_a : S.H) + ‖S.D f_a + lam • (f_a : S.H)‖) := hid.symm
      _ ≤ (normH2 S.eigenval S.basis (f_a : S.H) - ‖S.D f_a + lam • (f_a : S.H)‖) *
            (2 * normH2 S.eigenval S.basis (f_a : S.H)) := by
          refine mul_le_mul_of_nonneg_left hden_le ?_
          linarith
  have hcs : -‖S.D f_a + lam • (f_a : S.H)‖ * ‖S.B (S.toH1 f_a)‖ ≤
      ⟪S.D f_a + lam • (f_a : S.H), S.B (S.toH1 f_a)⟫_ℝ := by
    have h1 := abs_real_inner_le_norm (S.D f_a + lam • (f_a : S.H)) (S.B (S.toH1 f_a))
    linarith [neg_abs_le ⟪S.D f_a + lam • (f_a : S.H), S.B (S.toH1 f_a)⟫_ℝ]
  have h113 : (‖S.D f_a‖ - a * ‖S.B (S.toH1 f_a)‖) ^ 2 +
      2 * a * ‖S.B (S.toH1 f_a)‖ * (‖S.D f_a‖ - ‖S.D f_a + lam • (f_a : S.H)‖) ≤
      S.singularValueGapSq a := by
    rw [← hmin]
    have hL_eq : S.L a f_a = S.D f_a + a • S.B (S.toH1 f_a) := rfl
    rw [hL_eq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha, mul_pow, ← hinner_shift]
    nlinarith [mul_nonneg ha (norm_nonneg (S.B (S.toH1 f_a)))]
  have h115 : a * (‖S.B (S.toH1 f_a)‖ / normH2 S.eigenval S.basis (f_a : S.H)) *
      (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 ≤
      2 * a * ‖S.B (S.toH1 f_a)‖ * (‖S.D f_a‖ - ‖S.D f_a + lam • (f_a : S.H)‖) := by
    calc a * (‖S.B (S.toH1 f_a)‖ / normH2 S.eigenval S.basis (f_a : S.H)) *
          (normH1 S.eigenval S.basis (f_a : S.H)) ^ 4
        = 2 * a * ‖S.B (S.toH1 f_a)‖ *
            ((normH1 S.eigenval S.basis (f_a : S.H)) ^ 4 /
              (2 * normH2 S.eigenval S.basis (f_a : S.H))) := by
          field_simp [hH2_pos.ne']
      _ ≤ 2 * a * ‖S.B (S.toH1 f_a)‖ * (‖S.D f_a‖ - ‖S.D f_a + lam • (f_a : S.H)‖) :=
          mul_le_mul_of_nonneg_left hdiff_ge
            (mul_nonneg (mul_nonneg two_pos.le ha) (norm_nonneg _))
  rw [hH2_eq_D] at h115 ⊢
  linarith

/-- **Proposition 1.2 (`(1.12)`)**: For `a ≥ 0` and a unit minimizer `f_a ∈ H²`,
`a² ‖B f_a‖² + ‖f_a‖₂² ≤ γ_a + 2 a c_{**} ‖f_a‖₁²`. -/
theorem singularValueGapSq_add_ge {a : ℝ} (ha : 0 ≤ a) {f_a : S.H2}
    (hmin : ‖S.L a f_a‖ ^ 2 = S.singularValueGapSq a) :
    a ^ 2 * ‖S.B (S.toH1 f_a)‖ ^ 2 + normSqH2 S.eigenval S.basis (f_a : S.H) ≤
      S.singularValueGapSq a + 2 * a * S.c₂ * normSqH1 S.eigenval S.basis (f_a : S.H) := by
  have hL_eq : S.L a f_a = S.D f_a + a • S.B (S.toH1 f_a) := rfl
  have hexp : S.singularValueGapSq a =
      normSqH2 S.eigenval S.basis (f_a : S.H) + a ^ 2 * ‖S.B (S.toH1 f_a)‖ ^ 2 +
        2 * a * ⟪S.D f_a, S.B (S.toH1 f_a)⟫_ℝ := by
    rw [← hmin, hL_eq, norm_add_sq_real, S.normSqH2_eq_norm_D_sq, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, mul_pow]
    ring
  have hDB : -S.c₂ * normSqH1 S.eigenval S.basis (f_a : S.H) ≤
      ⟪S.D f_a, S.B (S.toH1 f_a)⟫_ℝ := by
    have h1 := S.DB_bound f_a
    change |⟪S.D f_a, S.B (S.toH1 f_a)⟫_ℝ| ≤ S.c₂ * normSqH1 S.eigenval S.basis (f_a : S.H) at h1
    linarith [neg_abs_le ⟪S.D f_a, S.B (S.toH1 f_a)⟫_ℝ]
  nlinarith [ha]

/-! ### Theorem 1.3: Asymptotic Behavior of `γ_a` as `a → ∞` `(1.17)`–`(1.19)` -/

private theorem memH1_of_memH1_sub {u v : S.H} (hu : memH1 S.eigenval S.basis u)
    (hv : memH1 S.eigenval S.basis v) : memH1 S.eigenval S.basis (u - v) :=
  (h1Submodule S.eigenval_zero_pos S.eigenval_monotone S.basis).sub_mem hu hv

/-- Compactness of `H¹`-bounded balls in `H` (weak `H¹`, strong `H`). -/
theorem exists_subseq_weakH1_strongH (u : ℕ → S.H1) {M : ℝ} (hM : 0 ≤ M)
    (h1_sq : ∀ n, normSqH1 S.eigenval S.basis (u n : S.H) ≤ M ^ 2) :
    ∃ (φ : ℕ → ℕ) (u_star : S.H1),
      StrictMono φ ∧
      normSqH1 S.eigenval S.basis (u_star : S.H) ≤ M ^ 2 ∧
      (∀ k : ℕ, Tendsto (fun n ↦ S.basis.repr (u (φ n) : S.H) k) atTop
        (𝓝 (S.basis.repr (u_star : S.H) k))) ∧
      Tendsto (fun n ↦ ‖(u (φ n) : S.H) - (u_star : S.H)‖) atTop (𝓝 0) ∧
      ∀ w : S.H, Tendsto (fun n ↦ ⟪(u (φ n) : S.H), w⟫_ℝ) atTop
        (𝓝 ⟪(u_star : S.H), w⟫_ℝ) := by
  have hH_bound : ∀ n, ‖(u n : S.H)‖ ≤ M / Real.sqrt (S.eigenval 0) := by
    intro n
    have hpos := S.eigenval_zero_pos
    have h1 := (eigenval_zero_mul_norm_sq_le_normSqH1 S.eigenval_monotone (u n).2).trans (h1_sq n)
    have hsq : ‖(u n : S.H)‖ ^ 2 ≤ (M / Real.sqrt (S.eigenval 0)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hpos.le, le_div_iff₀ hpos]
      linarith [mul_comm (S.eigenval 0) (‖(u n : S.H)‖ ^ 2)]
    nlinarith [norm_nonneg (u n : S.H), div_nonneg hM (Real.sqrt_nonneg (S.eigenval 0))]
  obtain ⟨φ, c, hφ_mono, hlim_c⟩ :=
    S.exists_subseq_tendsto_repr (u := fun n ↦ (u n : S.H)) hH_bound
  have hc_mem1 : Summable (fun k ↦ S.eigenval k * (c k) ^ 2) ∧
      ∑' k, S.eigenval k * (c k) ^ 2 ≤ M ^ 2 :=
    S.summable_weighted_sq_of_tendsto
      (fun k ↦ (eigenval_pos S.eigenval_zero_pos S.eigenval_monotone k).le)
      (fun n ↦ (u (φ n)).2)
      (fun n ↦ h1_sq (φ n))
      hlim_c
  have hc_mem0 : Summable (fun k ↦ (c k) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hc_mem1.1.mul_left ((S.eigenval 0)⁻¹))
    have h0 := S.eigenval_monotone (Nat.zero_le k)
    have hpos0 := S.eigenval_zero_pos
    calc (c k) ^ 2 = (S.eigenval 0)⁻¹ * (S.eigenval 0 * (c k) ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos0.ne', one_mul]
      _ ≤ (S.eigenval 0)⁻¹ * (S.eigenval k * (c k) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0 (sq_nonneg _))
            (inv_nonneg.mpr hpos0.le)
  have hc_lp : Memℓp c 2 := by
    rw [memℓp_gen_iff (ENNReal.toReal_pos (by norm_num) (by norm_num))]
    simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] using hc_mem0
  let v_star : S.H := S.basis.repr.symm ⟨c, hc_lp⟩
  have hv_repr : ∀ k, S.basis.repr v_star k = c k := fun k ↦ by
    simp [v_star]
  have hv_H1 : memH1 S.eigenval S.basis v_star := by
    simpa [memH1_iff, hv_repr] using hc_mem1.1
  let u_star : S.H1 := ⟨v_star, hv_H1⟩
  have hu_star_bound : normSqH1 S.eigenval S.basis (u_star : S.H) ≤ M ^ 2 := by
    simpa [u_star, normSqH1_def, hv_repr] using hc_mem1.2
  have hlim_repr : ∀ k, Tendsto (fun n ↦ S.basis.repr (u (φ n) : S.H) k) atTop
      (𝓝 (S.basis.repr (u_star : S.H) k)) := fun k ↦ by
    simpa [u_star, hv_repr] using hlim_c k
  have hH_tendsto : Tendsto (fun n ↦ ‖(u (φ n) : S.H) - (u_star : S.H)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp S.eigenval_tendsto (8 * (M ^ 2 + 1) / ε ^ 2))
    have hK_pos : 0 < S.eigenval K := eigenval_pos S.eigenval_zero_pos S.eigenval_monotone K
    have h0_sum : (∑ _k ∈ Finset.range K, (0 : ℝ)) = 0 := Finset.sum_const_zero
    have hfin_tendsto : Tendsto
        (fun n ↦ ∑ k ∈ Finset.range K,
          (S.basis.repr (u (φ n) : S.H) k - S.basis.repr (u_star : S.H) k) ^ 2)
        atTop (𝓝 0) := by
      rw [← h0_sum]
      refine tendsto_sum_range (fun k ↦ ?_) K
      have hd := (hlim_repr k).sub (tendsto_const_nhds (x := S.basis.repr (u_star : S.H) k))
      rw [sub_self] at hd
      simpa using hd.pow 2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_tendsto (ε ^ 2 / 2)
      (half_pos (sq_pos_of_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm]
    have hsq : ‖(u (φ n) : S.H) - (u_star : S.H)‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_eq_tsum_repr S.basis]
      have hsum_diff : Summable fun k ↦
          (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) k) ^ 2 :=
        summable_repr_sq S.basis _
      rw [← hsum_diff.sum_add_tsum_nat_add K]
      have hhead : ∑ k ∈ Finset.range K,
          (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) k) ^ 2 < ε ^ 2 / 2 := by
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
        simpa [map_sub, lp.coeFn_sub, Pi.sub_apply] using h1
      have htail : ∑' m,
          (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2 ≤ ε ^ 2 / 2 := by
        calc ∑' m, (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2
            ≤ ∑' m, S.eigenval (m + K) *
                (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2 / S.eigenval K := by
              refine Summable.tsum_le_tsum (fun m ↦ ?_)
                ((summable_nat_add_iff K).mpr hsum_diff)
                (((summable_nat_add_iff K).mpr
                  (S.memH1_of_memH1_sub (u (φ n)).2 u_star.2)).div_const (S.eigenval K))
              have hmono := S.eigenval_monotone (Nat.le_add_left K m)
              have hge1 : 1 ≤ S.eigenval (m + K) / S.eigenval K :=
                (one_le_div hK_pos).mpr hmono
              rw [mul_div_right_comm]
              exact le_mul_of_one_le_left (sq_nonneg _) hge1
          _ = (∑' m, S.eigenval (m + K) *
                (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2) /
                S.eigenval K := tsum_div_const
          _ ≤ (2 * (M ^ 2 + M ^ 2)) / S.eigenval K := by
              gcongr
              have hpt : ∀ m, S.eigenval (m + K) *
                  (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2 ≤
                  2 * (S.eigenval (m + K) * (S.basis.repr (u (φ n) : S.H) (m + K)) ^ 2 +
                    S.eigenval (m + K) * (S.basis.repr (u_star : S.H) (m + K)) ^ 2) := by
                intro m
                simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
                have hev := (eigenval_pos S.eigenval_zero_pos S.eigenval_monotone (m + K)).le
                nlinarith [sq_nonneg
                  (S.basis.repr (u (φ n) : S.H) (m + K) + S.basis.repr (u_star : S.H) (m + K))]
              calc ∑' m, S.eigenval (m + K) *
                    (S.basis.repr ((u (φ n) : S.H) - (u_star : S.H)) (m + K)) ^ 2
                  ≤ ∑' m, 2 * (S.eigenval (m + K) * (S.basis.repr (u (φ n) : S.H) (m + K)) ^ 2 +
                      S.eigenval (m + K) * (S.basis.repr (u_star : S.H) (m + K)) ^ 2) :=
                    Summable.tsum_le_tsum hpt
                      ((summable_nat_add_iff K).mpr (S.memH1_of_memH1_sub (u (φ n)).2 u_star.2))
                      ((((summable_nat_add_iff K).mpr (u (φ n)).2).add
                        ((summable_nat_add_iff K).mpr u_star.2)).mul_left 2)
                _ = 2 * ((∑' m, S.eigenval (m + K) * (S.basis.repr (u (φ n) : S.H) (m + K)) ^ 2) +
                      (∑' m, S.eigenval (m + K) * (S.basis.repr (u_star : S.H) (m + K)) ^ 2)) := by
                    rw [tsum_mul_left,
                      (((summable_nat_add_iff K).mpr (u (φ n)).2).tsum_add
                        ((summable_nat_add_iff K).mpr u_star.2))]
                _ ≤ 2 * (M ^ 2 + M ^ 2) := by
                    have hnonneg : ∀ j, 0 ≤ S.eigenval j := fun j ↦
                      (eigenval_pos S.eigenval_zero_pos S.eigenval_monotone j).le
                    have ht1 : (∑' m, S.eigenval (m + K) *
                        (S.basis.repr (u (φ n) : S.H) (m + K)) ^ 2) ≤ M ^ 2 :=
                      (((summable_nat_add_iff K).mpr (u (φ n)).2).tsum_le_tsum_of_inj
                        (fun m ↦ m + K) (add_left_injective K)
                        (fun j _ ↦ mul_nonneg (hnonneg j) (sq_nonneg _))
                        (fun _ ↦ le_rfl) (u (φ n)).2).trans (h1_sq (φ n))
                    have ht2 : (∑' m, S.eigenval (m + K) *
                        (S.basis.repr (u_star : S.H) (m + K)) ^ 2) ≤ M ^ 2 :=
                      (((summable_nat_add_iff K).mpr u_star.2).tsum_le_tsum_of_inj
                        (fun m ↦ m + K) (add_left_injective K)
                        (fun j _ ↦ mul_nonneg (hnonneg j) (sq_nonneg _))
                        (fun _ ↦ le_rfl) u_star.2).trans hu_star_bound
                    linarith
          _ ≤ ε ^ 2 / 2 := by
              have hK_ge := hK K le_rfl
              rw [div_le_div_iff₀ hK_pos two_pos]
              have h1 : 8 * (M ^ 2 + 1) ≤ S.eigenval K * ε ^ 2 := by
                have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hK_ge
                linarith [mul_comm (S.eigenval K) (ε ^ 2)]
              nlinarith
      linarith
    nlinarith [norm_nonneg ((u (φ n) : S.H) - (u_star : S.H))]
  have hH_weak :
      ∀ w : S.H, Tendsto (fun n ↦ ⟪(u (φ n) : S.H), w⟫_ℝ) atTop
        (𝓝 ⟪(u_star : S.H), w⟫_ℝ) := by
    intro w
    exact (tendsto_iff_norm_sub_tendsto_zero.mpr hH_tendsto).inner tendsto_const_nhds
  exact ⟨φ, u_star, hφ_mono, hu_star_bound, hlim_repr, hH_tendsto, hH_weak⟩

/-- **Theorem 1.3 (`(1.23)`)**: If there exists `f_* ∈ H¹ \ {0}` with `B f_* = 0`, then `γ_a` is
uniformly bounded above for all `a : ℝ` (`sup_{a ≥ 0} γ_a < ∞`). -/
theorem bddAbove_singularValueGapSq_of_exists_ker
    (hker : ∃ f_star : S.H1, f_star ≠ 0 ∧ S.B f_star = 0) :
    BddAbove (Set.range S.singularValueGapSq) := by
  obtain ⟨f_star, hf_ne, hB⟩ := hker
  have hfnorm_pos : 0 < ‖(f_star : S.H)‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hf_ne (Subtype.ext h0)
  let e_star : S.H1 := (‖(f_star : S.H)‖⁻¹) • f_star
  have he_norm : ‖(e_star : S.H)‖ = 1 := by
    change ‖‖(f_star : S.H)‖⁻¹ • (f_star : S.H)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfnorm_pos),
      inv_mul_cancel₀ hfnorm_pos.ne']
  have he_B : S.B e_star = 0 := by
    dsimp [e_star]
    rw [map_smul, hB, smul_zero]
  have he_H1_pos : 0 < normSqH1 S.eigenval S.basis (e_star : S.H) := by
    have h0 := eigenval_zero_mul_norm_sq_le_normSqH1 S.eigenval_monotone e_star.2
    rw [he_norm, one_pow, mul_one] at h0
    exact lt_of_lt_of_le S.eigenval_zero_pos h0
  let τ_star : ℝ := (2 * normSqH1 S.eigenval S.basis (e_star : S.H))⁻¹
  have hτ_pos : 0 < τ_star := inv_pos.mpr (mul_pos two_pos he_H1_pos)
  refine ⟨(4 / τ_star) ^ 2, ?_⟩
  rintro _ ⟨a, rfl⟩
  have hcorr_ge : ∀ s ∈ Set.Icc (0 : ℝ) τ_star,
      (1 / 2 : ℝ) ≤ ⟪S.orbit a (e_star : S.H) s, (e_star : S.H)⟫_ℝ := by
    intro s hs
    have hs_cc := Set.mem_Icc.mp hs
    have h1 := S.inner_orbit_ge_of_B_eq_zero a he_norm he_B hs_cc.1
    have h2 : s * normSqH1 S.eigenval S.basis (e_star : S.H) ≤ 1 / 2 := by
      have hmul : s * (2 * normSqH1 S.eigenval S.basis (e_star : S.H)) ≤ 1 := by
        calc s * (2 * normSqH1 S.eigenval S.basis (e_star : S.H))
            ≤ τ_star * (2 * normSqH1 S.eigenval S.basis (e_star : S.H)) :=
              mul_le_mul_of_nonneg_right hs_cc.2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      linarith
    linarith
  have hint_inner : (∫ s in (0 : ℝ)..τ_star,
      ⟪S.orbit a (e_star : S.H) s, (e_star : S.H)⟫_ℝ) =
      ⟪∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s, (e_star : S.H)⟫_ℝ := by
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      (L := innerSL ℝ (e_star : S.H))
      ((S.continuous_orbit a (e_star : S.H)).intervalIntegrable
        (μ := MeasureTheory.volume) 0 τ_star)
    simpa [innerSL_apply_apply, real_inner_comm] using hcomm
  have hint_ge : τ_star / 2 ≤
      ‖∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s‖ := by
    have hmono := intervalIntegral.integral_mono_on hτ_pos.le
      intervalIntegrable_const
      (((S.continuous_orbit a (e_star : S.H)).inner continuous_const).intervalIntegrable
        (μ := MeasureTheory.volume) 0 τ_star)
      hcorr_ge
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hint_inner] at hmono
    have hcs : ⟪∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s, (e_star : S.H)⟫_ℝ ≤
        ‖∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s‖ := by
      calc ⟪∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s, (e_star : S.H)⟫_ℝ
          ≤ |⟪∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s, (e_star : S.H)⟫_ℝ| :=
            le_abs_self _
        _ ≤ ‖∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s‖ * ‖(e_star : S.H)‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s‖ := by rw [he_norm, mul_one]
    linarith
  let I : S.H2 := ⟨∫ s in (0 : ℝ)..τ_star, S.orbit a (e_star : S.H) s,
    S.integral_orbit_memH2 a (e_star : S.H) hτ_pos.le⟩
  have hL : S.L a I = S.orbit a (e_star : S.H) τ_star - (e_star : S.H) :=
    S.L_integral_orbit_eq_sub a (e_star : S.H) hτ_pos.le
  have hL_norm : ‖S.L a I‖ ≤ 2 := by
    rw [hL]
    calc ‖S.orbit a (e_star : S.H) τ_star - (e_star : S.H)‖
        ≤ ‖S.orbit a (e_star : S.H) τ_star‖ + ‖(e_star : S.H)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add
          ((S.norm_orbit_le a (e_star : S.H) τ_star).trans he_norm.le) he_norm.le
      _ = 2 := by norm_num
  have hsing := S.singularValueGapSq_mul_norm_sq_le a I
  have hsq_ge : (τ_star / 2) ^ 2 ≤ ‖(I : S.H)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hint_ge 2
  have hprod : S.singularValueGapSq a * (τ_star / 2) ^ 2 ≤ 4 := by
    calc S.singularValueGapSq a * (τ_star / 2) ^ 2
        ≤ S.singularValueGapSq a * ‖(I : S.H)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (S.singularValueGapSq_nonneg a)
      _ ≤ ‖S.L a I‖ ^ 2 := hsing
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL_norm 2
      _ = 4 := by norm_num
  have hgoal : S.singularValueGapSq a * (τ_star / 2) ^ 2 ≤ (4 / τ_star) ^ 2 * (τ_star / 2) ^ 2 := by
    have : (4 / τ_star) ^ 2 * (τ_star / 2) ^ 2 = 4 := by
      field_simp [hτ_pos.ne']
      norm_num
    linarith
  exact le_of_mul_le_mul_right hgoal (by positivity)

/-- **Theorem 1.3 (`(1.20)`)**: If `γ_a` does not tend to `∞` as `a → ∞`, then there exists
`f_* ∈ H¹ \ {0}` with `B f_* = 0`. -/
theorem exists_ker_of_not_tendsto_singularValueGapSq
    (hnot : ¬ Tendsto S.singularValueGapSq atTop atTop) :
    ∃ f_star : S.H1, f_star ≠ 0 ∧ S.B f_star = 0 := by
  rw [tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨B₀, hB₀⟩ := hnot
  have hex_seq : ∀ n : ℕ, ∃ a : ℝ, max (n : ℝ) 1 ≤ a ∧ S.singularValueGapSq a ≤ B₀ := by
    intro n
    obtain ⟨a, ha_ge, ha_le⟩ := Filter.frequently_atTop.mp hB₀ (max (n : ℝ) 1)
    exact ⟨a, ha_ge, ha_le.le⟩
  choose a ha_ge ha_le using hex_seq
  have ha_pos : ∀ n, 1 ≤ a n := fun n ↦ (le_max_right _ _).trans (ha_ge n)
  have ha_tendsto : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_left (n : ℝ) 1).trans (ha_ge n)) tendsto_natCast_atTop_atTop
  have hB₀_nonneg : 0 ≤ B₀ := (S.singularValueGapSq_nonneg (a 0)).trans (ha_le 0)
  choose f hf_norm hf_min using fun n ↦ S.exists_minimizer_singularValueGapSq (a n)
  have h121 : Tendsto (fun n ↦ normH2 S.eigenval S.basis (f n : S.H) / a n) atTop (𝓝 0) := by
    by_contra hnot_o
    rw [Metric.tendsto_atTop] at hnot_o
    push Not at hnot_o
    obtain ⟨δ, hδ_pos, hδ_freq⟩ := hnot_o
    have hex_sub : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
        δ * a n ≤ normH2 S.eigenval S.basis (f n : S.H) := by
      intro k
      obtain ⟨n, hn_ge, hn_dist⟩ := hδ_freq k
      refine ⟨n, hn_ge, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (normH2_nonneg S.eigenval S.basis _) (by linarith [ha_pos n]))] at hn_dist
      exact (le_div_iff₀ (by linarith [ha_pos n])).mp hn_dist
    choose φ hφ_ge hφ_lb using hex_sub
    have haφ_tendsto : Tendsto (fun k ↦ a (φ k)) atTop atTop :=
      ha_tendsto.comp (tendsto_atTop_mono hφ_ge tendsto_id)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp haφ_tendsto ((2 * (Real.sqrt B₀ + 1)) / δ + 1))
    have hH1_ub : ∀ k ≥ K₀,
        (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 ≤ 2 * B₀ := by
      intro k hk
      have ha_big : (2 * (Real.sqrt B₀ + 1)) / δ + 1 ≤ a (φ k) := hK₀ k hk
      have ha_k_pos : 0 < a (φ k) := by linarith [ha_pos (φ k)]
      have h11 := S.singularValueGapSq_ge_sub_sq_add ha_k_pos.le (hf_norm (φ k)) (hf_min (φ k))
      have hsq_le : (normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖) ^ 2 ≤ B₀ := by
        have hnonneg : 0 ≤ a (φ k) *
            (‖S.B (S.toH1 (f (φ k)))‖ / normH2 S.eigenval S.basis (f (φ k) : S.H)) *
              (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 :=
          mul_nonneg (mul_nonneg ha_k_pos.le
            (div_nonneg (norm_nonneg _) (normH2_nonneg _ _ _)))
            (pow_nonneg (normH1_nonneg _ _ _) 4)
        linarith [ha_le (φ k)]
      have habs : |normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖| ≤ Real.sqrt B₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le
      have hH2_lb := hφ_lb k
      have hH2_pos : 0 < normH2 S.eigenval S.basis (f (φ k) : S.H) :=
        lt_of_lt_of_le (mul_pos hδ_pos ha_k_pos) hH2_lb
      have hratio : 1 / 2 ≤
          a (φ k) * (‖S.B (S.toH1 (f (φ k)))‖ / normH2 S.eigenval S.basis (f (φ k) : S.H)) := by
        have hsub_le : normH2 S.eigenval S.basis (f (φ k) : S.H) -
            a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖ ≤ Real.sqrt B₀ :=
          (le_abs_self _).trans habs
        have hnum : (1 / 2) * normH2 S.eigenval S.basis (f (φ k) : S.H) ≤
            a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖ := by
          have hδ_a : 2 * Real.sqrt B₀ ≤ δ * a (φ k) := by
            have := (div_le_iff₀ hδ_pos).mp (by linarith : (2 * (Real.sqrt B₀ + 1)) / δ ≤ a (φ k))
            linarith [mul_comm (a (φ k)) δ]
          linarith
        rw [mul_div_assoc', le_div_iff₀ hH2_pos]
        linarith
      have hterm_le : a (φ k) *
          (‖S.B (S.toH1 (f (φ k)))‖ / normH2 S.eigenval S.basis (f (φ k) : S.H)) *
            (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 ≤ B₀ := by
        nlinarith [sq_nonneg (normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖), ha_le (φ k)]
      nlinarith [pow_nonneg (normH1_nonneg S.eigenval S.basis (f (φ k) : S.H)) 4]
    let C₁ : ℝ := Real.sqrt (2 * B₀)
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp haφ_tendsto
        (max (2 * (B₀ + 1) / δ ^ 2) (4 * S.c₂ * C₁ / δ ^ 2) + 1))
    let k := max K₀ K₁
    have hk0 : K₀ ≤ k := le_max_left _ _
    have hk1 : K₁ ≤ k := le_max_right _ _
    have ha_k_pos : 0 < a (φ k) := by linarith [ha_pos (φ k)]
    have h12 := S.singularValueGapSq_add_ge ha_k_pos.le (hf_min (φ k))
    have h1_sq_le : normSqH1 S.eigenval S.basis (f (φ k) : S.H) ≤ C₁ := by
      have h4 : (normSqH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 2 ≤ 2 * B₀ := by
        rw [← normH1_sq S.eigenval_zero_pos S.eigenval_monotone]
        have : ((normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 2) ^ 2 =
            (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 := by ring
        rw [this]
        exact hH1_ub k hk0
      rw [← Real.sqrt_sq (normSqH1_nonneg S.eigenval_zero_pos S.eigenval_monotone S.basis _)]
      exact Real.sqrt_le_sqrt h4
    have hH2_sq_ge : (δ * a (φ k)) ^ 2 ≤ normSqH2 S.eigenval S.basis (f (φ k) : S.H) := by
      rw [← normH2_sq S.eigenval S.basis]
      exact pow_le_pow_left₀ (mul_nonneg hδ_pos.le ha_k_pos.le) (hφ_lb k) 2
    have hquad : (δ * a (φ k)) ^ 2 ≤ B₀ + 2 * a (φ k) * S.c₂ * C₁ := by
      have hB_sq_nonneg : 0 ≤ a (φ k) ^ 2 * ‖S.B (S.toH1 (f (φ k)))‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hmul : 2 * a (φ k) * S.c₂ * normSqH1 S.eigenval S.basis (f (φ k) : S.H) ≤
          2 * a (φ k) * S.c₂ * C₁ :=
        mul_le_mul_of_nonneg_left h1_sq_le
          (mul_nonneg (mul_nonneg two_pos.le ha_k_pos.le) S.c₂_pos.le)
      have h12' : normSqH2 S.eigenval S.basis (f (φ k) : S.H) ≤
          B₀ + 2 * a (φ k) * S.c₂ * C₁ := by
        linarith [ha_le (φ k)]
      linarith
    have ha_big1 : max (2 * (B₀ + 1) / δ ^ 2) (4 * S.c₂ * C₁ / δ ^ 2) + 1 ≤ a (φ k) :=
      hK₁ k hk1
    have ha1 : 1 ≤ a (φ k) := ha_pos (φ k)
    have hhalf1 : 2 * (B₀ + 1) ≤ (δ * a (φ k)) ^ 2 := by
      have h1 : 2 * (B₀ + 1) ≤ a (φ k) * δ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp ((le_max_left _ _).trans (by linarith))
      calc 2 * (B₀ + 1) ≤ a (φ k) * δ ^ 2 := h1
        _ ≤ a (φ k) ^ 2 * δ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)
        _ = (δ * a (φ k)) ^ 2 := by ring
    have hhalf2 : 2 * (2 * a (φ k) * S.c₂ * C₁) ≤ (δ * a (φ k)) ^ 2 := by
      have h1 : 4 * S.c₂ * C₁ ≤ a (φ k) * δ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp ((le_max_right _ _).trans (by linarith))
      calc 2 * (2 * a (φ k) * S.c₂ * C₁) = a (φ k) * (4 * S.c₂ * C₁) := by ring
        _ ≤ a (φ k) * (a (φ k) * δ ^ 2) := mul_le_mul_of_nonneg_left h1 ha_k_pos.le
        _ = (δ * a (φ k)) ^ 2 := by ring
    linarith
  by_cases hH2_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, normH2 S.eigenval S.basis (f n : S.H) ≤ M
  · obtain ⟨M, hM, h2_norm⟩ := hH2_bdd
    obtain ⟨φ, f_star, hφ_mono, _hf_star_H2, _hlim_repr, _hH1_tendsto, hH_tendsto,
      hB_tendsto, _hD_weak⟩ := S.exists_subseq_weakH2_strongH1 hM h2_norm
    have hf_star_norm : ‖(f_star : S.H)‖ = 1 := by
      have hlim_norm : Tendsto (fun n ↦ ‖(f (φ n) : S.H)‖) atTop (𝓝 ‖(f_star : S.H)‖) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hH_tendsto
        simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (f (φ n) : S.H) (f_star : S.H)
      have hconst : Tendsto (fun n ↦ ‖(f (φ n) : S.H)‖) atTop (𝓝 1) := by simp [hf_norm]
      exact tendsto_nhds_unique hlim_norm hconst
    have hBf_tendsto : Tendsto (fun n ↦ ‖S.B (S.toH1 (f n))‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_const_nhds (x := M + Real.sqrt B₀).div_atTop ha_tendsto)
      have ha_n_pos : 0 < a n := by linarith [ha_pos n]
      have h11 := S.singularValueGapSq_ge_sub_sq_add ha_n_pos.le (hf_norm n) (hf_min n)
      have hsq_le : (normH2 S.eigenval S.basis (f n : S.H) -
          a n * ‖S.B (S.toH1 (f n))‖) ^ 2 ≤ B₀ := by
        have hnonneg : 0 ≤ a n *
            (‖S.B (S.toH1 (f n))‖ / normH2 S.eigenval S.basis (f n : S.H)) *
              (normH1 S.eigenval S.basis (f n : S.H)) ^ 4 :=
          mul_nonneg (mul_nonneg ha_n_pos.le
            (div_nonneg (norm_nonneg _) (normH2_nonneg _ _ _)))
            (pow_nonneg (normH1_nonneg _ _ _) 4)
        linarith [ha_le n]
      have habs : |normH2 S.eigenval S.basis (f n : S.H) -
          a n * ‖S.B (S.toH1 (f n))‖| ≤ Real.sqrt B₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le
      have hH2_le := h2_norm n
      rw [le_div_iff₀ ha_n_pos, mul_comm]
      linarith [neg_abs_le (normH2 S.eigenval S.basis (f n : S.H) - a n * ‖S.B (S.toH1 (f n))‖)]
    have hBf_star_norm : ‖S.B (S.toH1 f_star)‖ = 0 :=
      tendsto_nhds_unique hB_tendsto.norm (hBf_tendsto.comp hφ_mono.tendsto_atTop)
    refine ⟨S.toH1 f_star, ?_, norm_eq_zero.mp hBf_star_norm⟩
    intro h0
    have hval0 : (f_star : S.H) = 0 := congrArg Subtype.val h0
    rw [hval0, norm_zero] at hf_star_norm
    norm_num at hf_star_norm
  · push Not at hH2_bdd
    have hex_unbdd : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
        max (k : ℝ) (2 * Real.sqrt B₀ + 2) < normH2 S.eigenval S.basis (f n : S.H) := by
      intro k
      let M : ℝ := max (k : ℝ) (2 * Real.sqrt B₀ + 2)
      have hM_nonneg : 0 ≤ M := by positivity
      by_contra hno
      push Not at hno
      have hall : ∀ n, normH2 S.eigenval S.basis (f n : S.H) ≤ M := by
        intro n
        by_cases hn : k ≤ n
        · exact hno n hn
        · push Not at hn
          let M' : ℝ := M + ∑ j ∈ Finset.range k, normH2 S.eigenval S.basis (f j : S.H)
          have hM' : 0 ≤ M' := by
            have : 0 ≤ ∑ j ∈ Finset.range k, normH2 S.eigenval S.basis (f j : S.H) :=
              Finset.sum_nonneg fun j _ ↦ normH2_nonneg S.eigenval S.basis _
            linarith
          exfalso
          obtain ⟨m, hm⟩ := hH2_bdd M' hM'
          by_cases hmk : k ≤ m
          · have h1 := hno m hmk
            have h2 : M ≤ M' := by
              have : 0 ≤ ∑ j ∈ Finset.range k, normH2 S.eigenval S.basis (f j : S.H) :=
                Finset.sum_nonneg fun j _ ↦ normH2_nonneg S.eigenval S.basis _
              linarith
            linarith
          · push Not at hmk
            have hle_sum : normH2 S.eigenval S.basis (f m : S.H) ≤ M' := by
              have hmem : normH2 S.eigenval S.basis (f m : S.H) ≤
                  ∑ j ∈ Finset.range k, normH2 S.eigenval S.basis (f j : S.H) :=
                Finset.single_le_sum (f := fun j ↦ normH2 S.eigenval S.basis (f j : S.H))
                  (fun j _ ↦ normH2_nonneg S.eigenval S.basis _)
                  (Finset.mem_range.mpr hmk)
              linarith
            linarith
      exact absurd (hH2_bdd M hM_nonneg) (by push Not; exact hall)
    choose φ hφ_ge hH2φ_gt using hex_unbdd
    have h2B_nonneg : 0 ≤ 2 * B₀ := mul_nonneg two_pos.le hB₀_nonneg
    have hH1_bdd : ∀ k : ℕ,
        normSqH1 S.eigenval S.basis (f (φ k) : S.H) ≤ Real.sqrt (2 * B₀) := by
      intro k
      have ha_k_pos : 0 < a (φ k) := by linarith [ha_pos (φ k)]
      have h11 := S.singularValueGapSq_ge_sub_sq_add ha_k_pos.le (hf_norm (φ k)) (hf_min (φ k))
      have hsq_le : (normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖) ^ 2 ≤ B₀ := by
        have hnonneg : 0 ≤ a (φ k) *
            (‖S.B (S.toH1 (f (φ k)))‖ / normH2 S.eigenval S.basis (f (φ k) : S.H)) *
              (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 :=
          mul_nonneg (mul_nonneg ha_k_pos.le
            (div_nonneg (norm_nonneg _) (normH2_nonneg _ _ _)))
            (pow_nonneg (normH1_nonneg _ _ _) 4)
        linarith [ha_le (φ k)]
      have habs : |normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖| ≤ Real.sqrt B₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le
      have hH2_big : 2 * Real.sqrt B₀ + 2 ≤ normH2 S.eigenval S.basis (f (φ k) : S.H) :=
        (le_max_right _ _).trans (hH2φ_gt k).le
      have hH2_pos : 0 < normH2 S.eigenval S.basis (f (φ k) : S.H) := by
        linarith [Real.sqrt_nonneg B₀]
      have hnum : (1 / 2) * normH2 S.eigenval S.basis (f (φ k) : S.H) ≤
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖ := by
        have hsub_le := (le_abs_self _).trans habs
        linarith [Real.sqrt_nonneg B₀]
      have hratio : 1 / 2 ≤
          a (φ k) * (‖S.B (S.toH1 (f (φ k)))‖ / normH2 S.eigenval S.basis (f (φ k) : S.H)) := by
        rw [mul_div_assoc', le_div_iff₀ hH2_pos]
        linarith
      have hterm_le : a (φ k) *
          (‖S.B (S.toH1 (f (φ k)))‖ / normH2 S.eigenval S.basis (f (φ k) : S.H)) *
            (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 ≤ B₀ := by
        nlinarith [sq_nonneg (normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖), ha_le (φ k)]
      have h4 : (normSqH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 2 ≤ 2 * B₀ := by
        rw [← normH1_sq S.eigenval_zero_pos S.eigenval_monotone]
        have : ((normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 2) ^ 2 =
            (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 := by ring
        rw [this]
        nlinarith [pow_nonneg (normH1_nonneg S.eigenval S.basis (f (φ k) : S.H)) 4]
      rw [← Real.sqrt_sq (normSqH1_nonneg S.eigenval_zero_pos S.eigenval_monotone S.basis _)]
      exact Real.sqrt_le_sqrt h4
    have hBfφ_tendsto : Tendsto (fun k ↦ ‖S.B (S.toH1 (f (φ k)))‖) atTop (𝓝 0) := by
      have hφ_top : Tendsto φ atTop atTop := tendsto_atTop_mono hφ_ge tendsto_id
      have h121_sub := h121.comp hφ_top
      have hrem_sub := (tendsto_const_nhds (x := Real.sqrt B₀).div_atTop
        (ha_tendsto.comp hφ_top))
      have hsum_lim : Tendsto (fun k ↦
          normH2 S.eigenval S.basis (f (φ k) : S.H) / a (φ k) + Real.sqrt B₀ / a (φ k))
          atTop (𝓝 0) := by
        simpa using h121_sub.add hrem_sub
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lim
      have ha_k_pos : 0 < a (φ k) := by linarith [ha_pos (φ k)]
      have h11 := S.singularValueGapSq_ge_sub_sq_add ha_k_pos.le (hf_norm (φ k)) (hf_min (φ k))
      have hsq_le : (normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖) ^ 2 ≤ B₀ := by
        have hnonneg : 0 ≤ a (φ k) *
            (‖S.B (S.toH1 (f (φ k)))‖ / normH2 S.eigenval S.basis (f (φ k) : S.H)) *
              (normH1 S.eigenval S.basis (f (φ k) : S.H)) ^ 4 :=
          mul_nonneg (mul_nonneg ha_k_pos.le
            (div_nonneg (norm_nonneg _) (normH2_nonneg _ _ _)))
            (pow_nonneg (normH1_nonneg _ _ _) 4)
        linarith [ha_le (φ k)]
      have habs : |normH2 S.eigenval S.basis (f (φ k) : S.H) -
          a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖| ≤ Real.sqrt B₀ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le
      rw [← add_div, le_div_iff₀ ha_k_pos, mul_comm]
      linarith [neg_abs_le (normH2 S.eigenval S.basis (f (φ k) : S.H) -
        a (φ k) * ‖S.B (S.toH1 (f (φ k)))‖)]
    let M₁ : ℝ := Real.sqrt (Real.sqrt (2 * B₀))
    have hM₁_nonneg : 0 ≤ M₁ := Real.sqrt_nonneg _
    have h1_sq_M₁ : ∀ k, normSqH1 S.eigenval S.basis (f (φ k) : S.H) ≤ M₁ ^ 2 := by
      intro k
      have hsq : M₁ ^ 2 = Real.sqrt (2 * B₀) := Real.sq_sqrt (Real.sqrt_nonneg (2 * B₀))
      rw [hsq]
      exact hH1_bdd k
    obtain ⟨ψ, f_star, hψ_mono, _hf_star_H1, _hlim_repr, hH_tendsto, hH_weak⟩ :=
      S.exists_subseq_weakH1_strongH (fun k ↦ S.toH1 (f (φ k))) hM₁_nonneg h1_sq_M₁
    have hf_star_norm : ‖(f_star : S.H)‖ = 1 := by
      have hlim_norm : Tendsto (fun n ↦ ‖(S.toH1 (f (φ (ψ n))) : S.H)‖) atTop
          (𝓝 ‖(f_star : S.H)‖) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hH_tendsto
        simpa [Real.norm_eq_abs] using
          abs_norm_sub_norm_le (S.toH1 (f (φ (ψ n))) : S.H) (f_star : S.H)
      have hconst : Tendsto (fun n ↦ ‖(S.toH1 (f (φ (ψ n))) : S.H)‖) atTop (𝓝 1) := by
        change Tendsto (fun n ↦ ‖(f (φ (ψ n)) : S.H)‖) atTop (𝓝 1)
        simp [hf_norm]
      exact tendsto_nhds_unique hlim_norm hconst
    refine ⟨f_star, ?_, ?_⟩
    · intro h0
      rw [h0, ZeroMemClass.coe_zero, norm_zero] at hf_star_norm
      norm_num at hf_star_norm
    · apply S.basis.repr.injective
      ext k
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
      rw [S.basis.repr_apply_apply, real_inner_comm]
      have hbasis_H1 : memH1 S.eigenval S.basis (S.basis k) := by
        refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
        have hjk : j ≠ k := Finset.notMem_singleton.mp hj
        simp [S.basis.repr_self, hjk]
      let ek : S.H1 := ⟨S.basis k, hbasis_H1⟩
      have hlim1 : Tendsto (fun n ↦ ⟪S.B (S.toH1 (f (φ (ψ n)))), S.basis k⟫_ℝ) atTop
          (𝓝 ⟪S.B f_star, S.basis k⟫_ℝ) := by
        have hrew : ∀ n, ⟪S.B (S.toH1 (f (φ (ψ n)))), S.basis k⟫_ℝ =
            -⟪(f (φ (ψ n)) : S.H), S.B ek⟫_ℝ := fun n ↦
          S.B_antisymm (S.toH1 (f (φ (ψ n)))) ek
        simp_rw [hrew]
        rw [S.B_antisymm f_star ek]
        exact (hH_weak (S.B ek)).neg
      have hlim2 : Tendsto (fun n ↦ ⟪S.B (S.toH1 (f (φ (ψ n)))), S.basis k⟫_ℝ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n ↦ ?_)
          (hBfφ_tendsto.comp hψ_mono.tendsto_atTop)
        calc ‖⟪S.B (S.toH1 (f (φ (ψ n)))), S.basis k⟫_ℝ‖
            ≤ ‖S.B (S.toH1 (f (φ (ψ n))))‖ * ‖S.basis k‖ :=
              abs_real_inner_le_norm (S.B (S.toH1 (f (φ (ψ n))))) (S.basis k)
          _ = ‖S.B (S.toH1 (f (φ (ψ n))))‖ := by
              rw [S.basis.orthonormal.1 k, mul_one]
      exact tendsto_nhds_unique hlim1 hlim2

/-- **Theorem 1.3 (`(1.17)` ↔ `(1.18)`)**: `lim_{a → ∞} γ_a = ∞` if and only if the only
`f ∈ H¹` solving `B f = 0` is `f = 0`. -/
theorem tendsto_singularValueGapSq_atTop_iff :
    Tendsto S.singularValueGapSq atTop atTop ↔ ∀ f : S.H1, S.B f = 0 → f = 0 := by
  constructor
  · intro htendsto f hB
    by_contra hf_ne
    obtain ⟨M, hM⟩ := S.bddAbove_singularValueGapSq_of_exists_ker ⟨f, hf_ne, hB⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htendsto (M + 1))
    have hle : S.singularValueGapSq N ≤ M := hM ⟨N, rfl⟩
    linarith [hN N le_rfl]
  · intro htriv
    by_contra hnot
    obtain ⟨f_star, hf_ne, hB⟩ := S.exists_ker_of_not_tendsto_singularValueGapSq hnot
    exact hf_ne (htriv f_star hB)

/-- **Theorem 1.3 (`(1.19)`)**: If `lim_{a → ∞} γ_a = ∞` does not hold, then `γ_a` is uniformly
bounded above (`sup_{a ≥ 0} γ_a < ∞`). -/
theorem bddAbove_singularValueGapSq_of_not_tendsto
    (hnot : ¬ Tendsto S.singularValueGapSq atTop atTop) :
    BddAbove (Set.range S.singularValueGapSq) :=
  S.bddAbove_singularValueGapSq_of_exists_ker
    (S.exists_ker_of_not_tendsto_singularValueGapSq hnot)

/-! ### Theorem 1.4: Asymptotic Vanishing of the Relaxation Time of Averages `(1.35)`–`(1.37)` -/

/-- **Theorem 1.4 (`(1.35)` ↔ `(1.36)`)**: `lim_{a → ∞} \overline{τ}_{rel}((Q^a_t)_{t ≥ 0}) = 0`
if and only if the only `f ∈ H¹` solving `B f = 0` is `f = 0`. -/
theorem tendsto_relaxationTimeAvg_atTop_iff :
    Tendsto S.relaxationTimeAvg atTop (𝓝 0) ↔ ∀ f : S.H1, S.B f = 0 → f = 0 := by
  rw [← S.tendsto_singularValueGapSq_atTop_iff]
  constructor
  · intro hτ_lim
    rw [tendsto_atTop]
    intro B
    let B' : ℝ := max B 1
    have hB'_pos : 0 < B' := by positivity
    let ε : ℝ := 2 * (1 - Real.exp (-1)) / Real.sqrt B'
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hε_pos : 0 < ε :=
      div_pos (mul_pos two_pos (sub_pos.mpr hexp_lt)) (Real.sqrt_pos.mpr hB'_pos)
    obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp hτ_lim ε hε_pos
    refine Filter.eventually_atTop.mpr ⟨A, fun a ha ↦ ?_⟩
    have hdist := hA a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (S.relaxationTimeAvg_nonneg a)] at hdist
    have hlb := S.two_mul_sub_exp_div_le_relaxationTimeAvg a (S.lowestSingularValue_pos a)
    have hsing_gt : Real.sqrt B' < S.lowestSingularValue a := by
      have h1 : 2 * (1 - Real.exp (-1)) / S.lowestSingularValue a <
          2 * (1 - Real.exp (-1)) / Real.sqrt B' := lt_of_le_of_lt hlb hdist
      rw [div_lt_div_iff₀ (S.lowestSingularValue_pos a) (Real.sqrt_pos.mpr hB'_pos)] at h1
      nlinarith [mul_pos two_pos (sub_pos.mpr hexp_lt)]
    have hgamma_gt : B' < S.singularValueGapSq a := by
      have hsq : (Real.sqrt B') ^ 2 < (S.lowestSingularValue a) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_pos (Real.sqrt_pos.mpr hB'_pos), abs_of_pos (S.lowestSingularValue_pos a)]
          exact hsing_gt)
      rwa [Real.sq_sqrt hB'_pos.le, S.lowestSingularValue_def,
        Real.sq_sqrt (S.singularValueGapSq_nonneg a)] at hsq
    exact (le_max_left B 1).trans hgamma_gt.le
  · intro hgamma_lim
    have hsing_lim : Tendsto S.lowestSingularValue atTop atTop := by
      rw [tendsto_atTop] at hgamma_lim ⊢
      intro C
      obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (hgamma_lim (max C 0 ^ 2))
      refine Filter.eventually_atTop.mpr ⟨A, fun a ha ↦ ?_⟩
      have h1 := Real.sqrt_le_sqrt (hA a ha)
      rw [Real.sqrt_sq (le_max_right C 0)] at h1
      exact (le_max_left C 0).trans h1
    refine squeeze_zero (fun a ↦ S.relaxationTimeAvg_nonneg a)
      (fun a ↦ S.relaxationTimeAvg_le_two_mul_exp_div a (S.lowestSingularValue_pos a))
      (tendsto_const_nhds.div_atTop hsing_lim)

/-- **Theorem 1.4 (`(1.37)`)**: If `lim_{a → ∞} \overline{τ}_{rel}((Q^a_t)_{t ≥ 0}) = 0` does not
hold, then `\overline{τ}_{rel}((Q^a_t)_{t ≥ 0})` is uniformly bounded away from `0`
(`inf_{a ≥ 0} \overline{τ}_{rel}((Q^a_t)_{t ≥ 0}) > 0`). -/
theorem exists_pos_lower_bound_relaxationTimeAvg
    (hnot : ¬ Tendsto S.relaxationTimeAvg atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, c ≤ S.relaxationTimeAvg a := by
  have hnot_gamma : ¬ Tendsto S.singularValueGapSq atTop atTop := by
    intro hgamma
    exact hnot (S.tendsto_relaxationTimeAvg_atTop_iff.mpr
      (S.tendsto_singularValueGapSq_atTop_iff.mp hgamma))
  obtain ⟨M, hM⟩ := S.bddAbove_singularValueGapSq_of_not_tendsto hnot_gamma
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := by positivity
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨2 * (1 - Real.exp (-1)) / Real.sqrt M',
    div_pos (mul_pos two_pos (sub_pos.mpr hexp_lt)) (Real.sqrt_pos.mpr hM'_pos), fun a ↦ ?_⟩
  have hgamma_le : S.singularValueGapSq a ≤ M' := (hM ⟨a, rfl⟩).trans (le_max_left M 1)
  have hsing_le : S.lowestSingularValue a ≤ Real.sqrt M' := Real.sqrt_le_sqrt hgamma_le
  have hlb := S.two_mul_sub_exp_div_le_relaxationTimeAvg a (S.lowestSingularValue_pos a)
  refine le_trans ?_ hlb
  exact div_le_div_of_nonneg_left (mul_nonneg two_pos.le (sub_nonneg.mpr hexp_lt.le))
    (S.lowestSingularValue_pos a) hsing_le

end AbstractSetup

end Papers.arxiv_2610_12425

end
