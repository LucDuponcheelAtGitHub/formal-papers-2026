module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.Basic
public import Papers.arxiv_2610_03568.NymanBeurlingKernels
public import Papers.arxiv_2610_03568.ZetaShiftOperator
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Analytic.InghamZeroDensity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Papers.arxiv_2610_03568.NymanBeurlingDensity

/-!
# Invariant Subspace Criterion for the Riemann Hypothesis and Dilation Intertwining

This module formalizes Sections 5 and 6 of Juan Manzur and Waleed Noor,
*"A Hardy-space operator acting on $\zeta$-zeros"* (`arXiv:2610.03568v1`):

1. **Section 5 (Theorem 5.1)**:
   `riemannHypothesis_iff_invariant_noorSpan_closure`,
   `riemannHypothesis_iff_exists_zetaShiftOp_mem`, and
   `infDist_zetaShiftOp_noorLog_ge`: for every $\tau \in \mathbb{R} \setminus \{0\}$, the
   Riemann Hypothesis is equivalent to the $T_\tau$-invariance of $\overline{\mathcal{N}}$,
   and also to $T_\tau h_k \in \overline{\mathcal{N}}$ for a single integer $k \ge 2$; moreover,
   any zero $\rho$ with $\mathrm{Re}\,\rho > 1/2$ and $\zeta(\rho - i\tau) \ne 0$ yields an
   explicit positive distance lower bound (Equation 21 via Equation 22).
2. **Section 6 (`\section{On AI assistance}`)**: `diskFunction_noorOp_geomSum`,
   `adjoint_noorOp_zetaKernel` ($W_n^* k_s = n^{1 - \bar{s}} k_s$ for
   `PaperLib.HardySpace.noorOp`), the corrected intertwining relations
   `adjoint_noorOp_comp_adjoint_zetaShiftOp` ($W_n^* T_\tau^* = n^{-i\tau} T_\tau^* W_n^*$),
   `noorOp_comp_zetaShiftOp` ($W_n T_\tau = n^{-i\tau} T_\tau W_n$), and
   `zetaShiftOp_comp_noorOp` ($T_\tau W_n = n^{i\tau} W_n T_\tau$), their general versions for any
   operator mapping $k_s$ to a multiple of $k_{s - i\tau}$
   (`adjoint_noorOp_comp_adjoint_of_maps_zetaKernel`, `noorOp_comp_of_maps_zetaKernel`,
   `adjoint_noorOp_intertwine_iff`), the non-vacuity witness `nonempty_zetaKernel_shift_pair`,
   counterexamples `not_intertwine_pos_sign_of_maps_zetaKernel`,
   `not_intertwine_pos_sign_zetaShiftOp`, and `not_forall_intertwine_pos_sign` refuting the
   $+i\tau$ sign in `main.tex:315-318`, and the explicit upper-triangular matrix representation
   `hardyBasis_matrix_zetaShiftOp`.

## Formalization Notes

* Section 6 (`main.tex:315-318`) states that any operator $T$ with $T^* k_s = c(s) k_{s - i\tau}$
  ($\mathrm{Re}\,s > 1/2$) satisfies
  $W_n^* T^* = n^{i\tau} T^* W_n^* \implies W_n T = n^{i\tau} T W_n$.
  Because $\overline{s - i\tau} = \bar{s} + i\tau$,
  $W_n^* k_{s - i\tau} = n^{1 - \bar{s} - i\tau} k_{s - i\tau}$, giving the opposite sign
  $n^{-i\tau}$ (`W_n^* T^* = n^{-i\tau} T^* W_n^*` and `W_n T = n^{-i\tau} T W_n`, equivalently
  `T W_n = n^{i\tau} W_n T`).
-/

public section

namespace Papers.arxiv_2610_03568

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Section 5 (Theorem 5.1): Invariant Subspace Criterion and Quantitative Distance Bound -/

/-- For $\mathrm{Re}\,\rho > 1/2$ ($\rho - i\tau \ne 1$), $\tau \in \mathbb{R}$, and $k \ge 2$,
$$\langle k_\rho, T_\tau h_k \rangle =
-\frac{\zeta(\rho - i\tau)}{\rho}(k^{1 - \rho + i\tau} - 1).$$
-/
theorem inner_zetaKernel_zetaShiftOp_noorLog
    (τ : ℝ) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hρτ1 : ρ - (τ : ℂ) * Complex.I ≠ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    ⟪zetaKernel ρ, zetaShiftOp τ (PaperLib.HardySpace.noorLog k)⟫_ℂ =
      -(riemannZeta (ρ - (τ : ℂ) * Complex.I) / ρ) *
        ((k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) - 1) := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_zetaShiftOp_zetaKernel τ hρ,
    inner_smul_left, map_div₀, map_add, starRingEnd_self_apply, map_mul,
    Complex.conj_ofReal, Complex.conj_I,
    inner_zetaKernel_noorLog (by simpa using hρ) hρτ1 hk]
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hρ; linarith
  have hρτ0 : ρ - (τ : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hexp : 1 - (ρ - (τ : ℂ) * Complex.I) = 1 - ρ + (τ : ℂ) * Complex.I := by ring
  rw [hexp]
  field_simp [hρ0, hρτ0]
  ring

private lemma riemannHypothesis_eq :
    RiemannHypothesis =
      ∀ s : ℂ, riemannZeta s = 0 →
        ¬(∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2 := rfl

private lemma orthogonal_topologicalClosure_eq
    (K : Submodule ℂ TauCeti.HardySpace) :
    K.topologicalClosureᗮ = Kᗮ := by
  ext g
  constructor
  · intro hg
    rw [Submodule.mem_orthogonal'] at hg ⊢
    exact fun x hx ↦ hg x (Submodule.le_topologicalClosure K hx)
  · intro hg
    rw [Submodule.mem_orthogonal'] at hg ⊢
    intro x hx
    have hclosed : IsClosed {y : TauCeti.HardySpace | ⟪g, y⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : (K : Set TauCeti.HardySpace) ⊆ {y : TauCeti.HardySpace | ⟪g, y⟫_ℂ = 0} :=
      fun y hy ↦ hg y hy
    exact (closure_minimal hsub hclosed) hx

private lemma norm_inner_le_norm_mul_infDist
    {K : Submodule ℂ TauCeti.HardySpace} {g : TauCeti.HardySpace} (hg : g ∈ Kᗮ)
    (x : TauCeti.HardySpace) :
    ‖⟪g, x⟫_ℂ‖ ≤ ‖g‖ * Metric.infDist x (K : Set TauCeti.HardySpace) := by
  have hne : (K : Set TauCeti.HardySpace).Nonempty := ⟨0, K.zero_mem⟩
  rcases eq_or_lt_of_le (norm_nonneg g) with hg0 | hg_pos
  · have hg_eq : g = 0 := norm_eq_zero.mp hg0.symm
    simp [hg_eq]
  · rw [mul_comm, ← div_le_iff₀ hg_pos, Metric.le_infDist hne]
    intro y hy
    have hy0 : ⟪g, y⟫_ℂ = 0 := (Submodule.mem_orthogonal' K g).mp hg y hy
    have hsub : ⟪g, x⟫_ℂ = ⟪g, x - y⟫_ℂ := by rw [inner_sub_right, hy0, sub_zero]
    rw [div_le_iff₀ hg_pos, mul_comm, hsub, dist_eq_norm]
    exact norm_inner_le_norm g (x - y)

/-- Quantitative distance lower bound: if $\rho$ is a zero of $\zeta$ with $\mathrm{Re}\,\rho > 1/2$
and $\zeta(\rho - i\tau) \ne 0$, then for every integer $k \ge 2$,
$$\mathrm{dist}(T_\tau h_k, \overline{\mathcal{N}}) \ge
\frac{|\zeta(\rho - i\tau)|\,|k^{1 - \rho + i\tau} - 1|}{|\rho|\,\|k_\rho\|} > 0.$$ -/
theorem infDist_zetaShiftOp_noorLog_ge
    (τ : ℝ) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hζρ : riemannZeta ρ = 0)
    (hζρτ : riemannZeta (ρ - (τ : ℂ) * Complex.I) ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) :
    0 < ‖riemannZeta (ρ - (τ : ℂ) * Complex.I)‖ *
        ‖(k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) - 1‖ / (‖ρ‖ * ‖zetaKernel ρ‖) ∧
      ‖riemannZeta (ρ - (τ : ℂ) * Complex.I)‖ *
        ‖(k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) - 1‖ / (‖ρ‖ * ‖zetaKernel ρ‖) ≤
        Metric.infDist (zetaShiftOp τ (PaperLib.HardySpace.noorLog k))
          (PaperLib.HardySpace.noorSpan.topologicalClosure : Set TauCeti.HardySpace) := by
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hρ; linarith
  have hρτ1 : ρ - (τ : ℂ) * Complex.I ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hcpow_gt1 : 1 < ‖(k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I)‖ := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
    have hre : (1 - ρ + (τ : ℂ) * Complex.I).re = 1 - ρ.re := by simp
    rw [hre]
    exact Real.one_lt_rpow hk_gt1 (by linarith)
  have hfac_ne : (k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) - 1 ≠ 0 := fun h ↦ by
    have : (k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) = 1 := sub_eq_zero.mp h
    rw [this, norm_one] at hcpow_gt1
    exact lt_irrefl _ hcpow_gt1
  have hkρ_ne : zetaKernel ρ ≠ 0 := zetaKernel_ne_zero hρ
  have hpos : 0 < ‖riemannZeta (ρ - (τ : ℂ) * Complex.I)‖ *
      ‖(k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) - 1‖ / (‖ρ‖ * ‖zetaKernel ρ‖) :=
    div_pos (mul_pos (norm_pos_iff.mpr hζρτ) (norm_pos_iff.mpr hfac_ne))
      (mul_pos (norm_pos_iff.mpr hρ0) (norm_pos_iff.mpr hkρ_ne))
  refine ⟨hpos, ?_⟩
  have horth : zetaKernel ρ ∈ PaperLib.HardySpace.noorSpan.topologicalClosureᗮ := by
    rw [orthogonal_topologicalClosure_eq]
    exact (zetaKernel_mem_orthogonal_iff hρ).mpr hζρ
  have hinner := norm_inner_le_norm_mul_infDist horth
    (zetaShiftOp τ (PaperLib.HardySpace.noorLog k))
  rw [inner_zetaKernel_zetaShiftOp_noorLog τ hρ hρτ1 hk,
    norm_mul, norm_neg, norm_div] at hinner
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr hρ0) (norm_pos_iff.mpr hkρ_ne))]
  calc ‖riemannZeta (ρ - (τ : ℂ) * Complex.I)‖ *
        ‖(k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) - 1‖
      = (‖riemannZeta (ρ - (τ : ℂ) * Complex.I)‖ / ‖ρ‖ *
          ‖(k : ℂ) ^ (1 - ρ + (τ : ℂ) * Complex.I) - 1‖) * ‖ρ‖ := by
        field_simp [norm_ne_zero_iff.mpr hρ0]
    _ ≤ (‖zetaKernel ρ‖ *
          Metric.infDist (zetaShiftOp τ (PaperLib.HardySpace.noorLog k))
            (PaperLib.HardySpace.noorSpan.topologicalClosure : Set TauCeti.HardySpace)) * ‖ρ‖ := by
        gcongr
    _ = Metric.infDist (zetaShiftOp τ (PaperLib.HardySpace.noorLog k))
          (PaperLib.HardySpace.noorSpan.topologicalClosure : Set TauCeti.HardySpace) *
          (‖ρ‖ * ‖zetaKernel ρ‖) := by ring

private lemma exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis
    (hnot : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, 1 / 2 < ρ.re ∧ riemannZeta ρ = 0 := by
  rw [riemannHypothesis_eq] at hnot
  push Not at hnot
  obtain ⟨s, hζs, htriv, hs1, hre_ne⟩ := hnot
  rcases lt_or_gt_of_ne hre_ne with hlt | hgt
  · have hs0 : s ≠ 0 := fun h ↦ by
      rw [h, riemannZeta_zero] at hζs; norm_num at hζs
    have hΓ : Complex.Gammaℝ s ≠ 0 := by
      rw [Ne, Complex.Gammaℝ_eq_zero_iff]
      rintro ⟨n, hn⟩
      rcases n with _ | n
      · simp only [Nat.cast_zero, mul_zero, neg_zero] at hn; exact hs0 hn
      · exact htriv n (by rw [hn]; push_cast; ring)
    have hΛ : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hζs
      exact hζs.resolve_right hΓ
    have h1s0 : 1 - s ≠ 0 := fun h ↦ hs1 (sub_eq_zero.mp h).symm
    have hζ_one_sub : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s0, completedRiemannZeta_one_sub, hΛ, zero_div]
    exact ⟨1 - s, by simp; linarith, hζ_one_sub⟩
  · exact ⟨s, hgt, hζs⟩

/-- For every $\tau \in \mathbb{R} \setminus \{0\}$, the Riemann Hypothesis holds if and only if
$T_\tau h_k \in \overline{\mathcal{N}}$ for some integer $k \ge 2$. -/
theorem riemannHypothesis_iff_exists_zetaShiftOp_mem {τ : ℝ} (hτ : τ ≠ 0) :
    RiemannHypothesis ↔
      ∃ k : ℕ, 2 ≤ k ∧
        zetaShiftOp τ (PaperLib.HardySpace.noorLog k) ∈
          PaperLib.HardySpace.noorSpan.topologicalClosure := by
  constructor
  · intro hRH
    refine ⟨2, by norm_num, ?_⟩
    rw [noorSpan_closure_eq_top_of_riemannHypothesis hRH]
    trivial
  · rintro ⟨k, hk, hmem⟩
    by_contra hnot
    obtain ⟨ρ, hρ, hζρ⟩ := exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis hnot
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hap : ∀ n : ℕ, riemannZeta (ρ - (n : ℂ) * (τ : ℂ) * Complex.I) = 0 := by
      intro n
      induction n with
      | zero => simpa using hζρ
      | succ n ih =>
        set ρn : ℂ := ρ - (n : ℂ) * (τ : ℂ) * Complex.I
        have hρn_re : ρn.re = ρ.re := by simp [ρn]
        have hρn_gt : 1 / 2 < ρn.re := hρn_re.symm ▸ hρ
        have hρn_lt1 : ρn.re < 1 := by
          by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h ih
        have hnext_eq : ρ - ((n + 1 : ℕ) : ℂ) * (τ : ℂ) * Complex.I =
            ρn - (τ : ℂ) * Complex.I := by
          dsimp only [ρn]; push_cast; ring
        rw [hnext_eq]
        by_cases h1 : ρn - (τ : ℂ) * Complex.I = 1
        · exfalso
          have hre := congrArg Complex.re h1
          simp at hre; linarith
        · have horth : zetaKernel ρn ∈ PaperLib.HardySpace.noorSpan.topologicalClosureᗮ := by
            rw [orthogonal_topologicalClosure_eq]
            exact (zetaKernel_mem_orthogonal_iff hρn_gt).mpr ih
          have hinner0 :
              ⟪zetaKernel ρn, zetaShiftOp τ (PaperLib.HardySpace.noorLog k)⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal' PaperLib.HardySpace.noorSpan.topologicalClosure
              (zetaKernel ρn)).mp horth _ hmem
          rw [inner_zetaKernel_zetaShiftOp_noorLog τ hρn_gt h1 hk] at hinner0
          have hcpow_gt1 : 1 < ‖(k : ℂ) ^ (1 - ρn + (τ : ℂ) * Complex.I)‖ := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
            have hre : (1 - ρn + (τ : ℂ) * Complex.I).re = 1 - ρn.re := by simp
            rw [hre]
            exact Real.one_lt_rpow hk_gt1 (by linarith)
          have hfac_ne : (k : ℂ) ^ (1 - ρn + (τ : ℂ) * Complex.I) - 1 ≠ 0 := fun h ↦ by
            have : (k : ℂ) ^ (1 - ρn + (τ : ℂ) * Complex.I) = 1 := sub_eq_zero.mp h
            rw [this, norm_one] at hcpow_gt1
            exact lt_irrefl _ hcpow_gt1
          have hdiv0 : -(riemannZeta (ρn - (τ : ℂ) * Complex.I) / ρn) = 0 :=
            (mul_eq_zero.mp hinner0).resolve_right hfac_ne
          have hρn0 : ρn ≠ 0 := fun h ↦ by simp [h] at hρn_gt; linarith
          exact (div_eq_zero_iff.mp (neg_eq_zero.mp hdiv0)).resolve_right hρn0
    exact RiemannZeta.not_forall_riemannZeta_sub_mul_I_eq_zero hρ hτ hap

/-- For every $\tau \in \mathbb{R} \setminus \{0\}$, the Riemann Hypothesis holds if and only if
$\overline{\mathcal{N}}$ is invariant under $T_\tau$. -/
theorem riemannHypothesis_iff_invariant_noorSpan_closure {τ : ℝ} (hτ : τ ≠ 0) :
    RiemannHypothesis ↔
      ∀ x ∈ PaperLib.HardySpace.noorSpan.topologicalClosure,
        zetaShiftOp τ x ∈ PaperLib.HardySpace.noorSpan.topologicalClosure := by
  constructor
  · intro hRH x _
    rw [noorSpan_closure_eq_top_of_riemannHypothesis hRH]
    trivial
  · intro hinv
    refine (riemannHypothesis_iff_exists_zetaShiftOp_mem hτ).mpr ⟨2, by norm_num, hinv _ ?_⟩
    exact Submodule.le_topologicalClosure _
      (PaperLib.HardySpace.noorLog_mem_noorSpan (by norm_num : 1 ≤ 2))

/-! ### Section 6: Dilation-Averaging Operators $W_n$, Intertwining, and Matrix Entries -/

/-- On the open unit disk `‖z‖ < 1`, the disk function of `PaperLib.HardySpace.noorOp n f`
equals `(1 + z + ⋯ + z^{n-1}) f(z^n)`. -/
theorem diskFunction_noorOp_geomSum (n : ℕ+) (f : TauCeti.HardySpace)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (PaperLib.HardySpace.noorOp n f).diskFunction z =
      (∑ r ∈ Finset.range (n : ℕ), z ^ r) * f.diskFunction (z ^ (n : ℕ)) := by
  rw [PaperLib.HardySpace.diskFunction_noorOp n f hz]
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  have hgeom : (∑ r ∈ Finset.range (n : ℕ), z ^ r) = (1 - z ^ (n : ℕ)) / (1 - z) := by
    rw [geom_sum_eq hz1, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hgeom]

/-- Eigenvector relation for $W_n^*$: for every $n \in \mathbb{N}_+$ and $\mathrm{Re}\,s > 1/2$,
$W_n^* k_s = n^{1 - \bar{s}} k_s$. -/
theorem adjoint_noorOp_zetaKernel (n : ℕ+) {s : ℂ} (hs : 1 / 2 < s.re) :
    (PaperLib.HardySpace.noorOp n).adjoint (zetaKernel s) =
      ((n : ℂ) ^ (1 - starRingEnd ℂ s)) • zetaKernel s := by
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply TauCeti.hardyBasis.repr.injective
  ext m
  rw [PaperLib.HardySpace.hardyBasis_repr_adjoint_noorOp n, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  cases m with
  | zero =>
    have hsum : ∑ r ∈ Finset.range (n : ℕ),
          TauCeti.hardyBasis.repr (zetaKernel s) ((n : ℕ) * 0 + r) =
        ∑ r ∈ Finset.range (n : ℕ), TauCeti.hardyBasis.repr (zetaKernel s) r := by
      refine Finset.sum_congr rfl fun r _ ↦ by simp
    have hsum1 := sum_hardyBasis_repr_zetaKernel hs ((n : ℕ) - 1)
    rw [Nat.sub_add_cancel hn] at hsum1
    have hn1 : (((n : ℕ) - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [hn1] at hsum1
    rw [hsum, hsum1, hardyBasis_repr_zetaKernel_zero hs]
    ring
  | succ m =>
    have hsplit : ∑ r ∈ Finset.range (n : ℕ),
          TauCeti.hardyBasis.repr (zetaKernel s) ((n : ℕ) * (m + 1) + r) =
        (∑ k ∈ Finset.range ((n : ℕ) * (m + 2)), TauCeti.hardyBasis.repr (zetaKernel s) k) -
          ∑ k ∈ Finset.range ((n : ℕ) * (m + 1)), TauCeti.hardyBasis.repr (zetaKernel s) k := by
      have hsub : Finset.range ((n : ℕ) * (m + 1)) ⊆ Finset.range ((n : ℕ) * (m + 2)) :=
        Finset.range_mono (by nlinarith)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      refine Finset.sum_nbij (fun r ↦ (n : ℕ) * (m + 1) + r)
        (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ by dsimp only at h; omega)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hr
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]
        refine ⟨?_, by omega⟩
        calc (n : ℕ) * (m + 1) + r < (n : ℕ) * (m + 1) + (n : ℕ) := Nat.add_lt_add_left hr _
          _ = (n : ℕ) * (m + 2) := by ring
      · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at hk
        have hmul : (n : ℕ) * (m + 2) = (n : ℕ) * (m + 1) + (n : ℕ) := by ring
        refine ⟨k - (n : ℕ) * (m + 1),
          Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), ?_⟩
        · omega
        · dsimp only; omega
    have hm1_pos : 1 ≤ (n : ℕ) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
    have hm2_pos : 1 ≤ (n : ℕ) * (m + 2) := Nat.mul_pos (by omega) (Nat.succ_pos (m + 1))
    rw [hsplit]
    have h1 := sum_hardyBasis_repr_zetaKernel hs ((n : ℕ) * (m + 2) - 1)
    have h2 := sum_hardyBasis_repr_zetaKernel hs ((n : ℕ) * (m + 1) - 1)
    rw [Nat.sub_add_cancel hm2_pos] at h1
    rw [Nat.sub_add_cancel hm1_pos] at h2
    rw [h1, h2, hardyBasis_repr_zetaKernel_succ hs m]
    have hcast2 : ((((n : ℕ) * (m + 2) - 1 : ℕ) : ℂ) + 1) =
        ((n : ℝ) : ℂ) * (((m + 2 : ℕ) : ℝ) : ℂ) := by
      rw [Nat.cast_sub hm2_pos, Nat.cast_one]; push_cast; ring
    have hcast1 : ((((n : ℕ) * (m + 1) - 1 : ℕ) : ℂ) + 1) =
        ((n : ℝ) : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) := by
      rw [Nat.cast_sub hm1_pos, Nat.cast_one]; push_cast; ring
    have hm2_pos' : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hm1_pos' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [hcast2, hcast1,
      Complex.mul_cpow_ofReal_nonneg hn_pos.le hm2_pos'.le,
      Complex.mul_cpow_ofReal_nonneg hn_pos.le hm1_pos'.le]
    push_cast
    ring

/-- Adjoint intertwining relation for $W_n^*$ and $T_\tau^*$: for every $n \in \mathbb{N}_+$ and
$\tau \in \mathbb{R}$, $W_n^* T_\tau^* = n^{-i\tau} T_\tau^* W_n^*$. -/
theorem adjoint_noorOp_comp_adjoint_zetaShiftOp (n : ℕ+) (τ : ℝ) :
    (PaperLib.HardySpace.noorOp n).adjoint.comp (zetaShiftOp τ).adjoint =
      ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) •
        ((zetaShiftOp τ).adjoint.comp (PaperLib.HardySpace.noorOp n).adjoint) := by
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  ext g : 1
  apply TauCeti.hardyBasis.repr.injective
  ext m
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases m with
  | zero =>
    rw [PaperLib.HardySpace.hardyBasis_repr_adjoint_noorOp n,
      hardyBasis_repr_adjoint_zetaShiftOp_zero]
    have hsplit : ∑ r ∈ Finset.range (n : ℕ),
          TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) ((n : ℕ) * 0 + r) =
        TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) 0 +
          ∑ j ∈ Finset.range ((n : ℕ) - 1),
            TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) (j + 1) := by
      have h0 : ∑ r ∈ Finset.range (n : ℕ),
            TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) ((n : ℕ) * 0 + r) =
          ∑ r ∈ Finset.range (n : ℕ),
            TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) r := by
        refine Finset.sum_congr rfl fun r _ ↦ by simp
      rw [h0]
      conv_lhs => rw [← Nat.sub_add_cancel hn, Finset.sum_range_succ']
      ring
    rw [hsplit, hardyBasis_repr_adjoint_zetaShiftOp_zero]
    have htel : ∑ j ∈ Finset.range ((n : ℕ) - 1),
          TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) (j + 1) =
        ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) *
          (∑ k ∈ Finset.range (n : ℕ), TauCeti.hardyBasis.repr g k) -
        TauCeti.hardyBasis.repr g 0 := by
      have hind : ∀ N : ℕ, ∑ j ∈ Finset.range N,
            TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) (j + 1) =
          (((N + 1 : ℕ) : ℂ) ^ ((-τ : ℝ) * Complex.I)) *
            (∑ k ∈ Finset.range (N + 1), TauCeti.hardyBasis.repr g k) -
          TauCeti.hardyBasis.repr g 0 := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, hardyBasis_repr_adjoint_zetaShiftOp_succ]
          have hcast : ((N + 1 + 1 : ℕ) : ℂ) = (N + 2 : ℂ) := by push_cast; ring
          have hcast1 : ((N + 1 : ℕ) : ℂ) = (N + 1 : ℂ) := by push_cast; ring
          rw [hcast, hcast1]
          ring
      rw [hind ((n : ℕ) - 1), Nat.sub_add_cancel hn]
    rw [htel, PaperLib.HardySpace.hardyBasis_repr_adjoint_noorOp n]
    have h0_sum : ∑ r ∈ Finset.range (n : ℕ), TauCeti.hardyBasis.repr g ((n : ℕ) * 0 + r) =
        ∑ r ∈ Finset.range (n : ℕ), TauCeti.hardyBasis.repr g r := by
      refine Finset.sum_congr rfl fun r _ ↦ by simp
    rw [h0_sum]
    ring
  | succ m =>
    rw [PaperLib.HardySpace.hardyBasis_repr_adjoint_noorOp n,
      hardyBasis_repr_adjoint_zetaShiftOp_succ]
    have hsplit : ∑ r ∈ Finset.range (n : ℕ),
          TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) ((n : ℕ) * (m + 1) + r) =
        (∑ j ∈ Finset.range ((n : ℕ) * (m + 2) - 1),
          TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) (j + 1)) -
        ∑ j ∈ Finset.range ((n : ℕ) * (m + 1) - 1),
          TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) (j + 1) := by
      have hm1_pos : 1 ≤ (n : ℕ) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
      have hm2_pos : 1 ≤ (n : ℕ) * (m + 2) := Nat.mul_pos (by omega) (Nat.succ_pos (m + 1))
      have hsub :
          Finset.range ((n : ℕ) * (m + 1) - 1) ⊆ Finset.range ((n : ℕ) * (m + 2) - 1) :=
        Finset.range_mono (Nat.sub_le_sub_right (by nlinarith) 1)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      refine Finset.sum_nbij (fun r ↦ (n : ℕ) * (m + 1) + r - 1)
        (fun r hr ↦ ?_) (fun r₁ _ r₂ _ h ↦ by dsimp only at h; omega)
        (fun j hj ↦ ?_) (fun r hr ↦ ?_)
      · rw [Finset.mem_range] at hr
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]
        refine ⟨?_, by omega⟩
        have : (n : ℕ) * (m + 1) + r < (n : ℕ) * (m + 2) := by
          calc (n : ℕ) * (m + 1) + r < (n : ℕ) * (m + 1) + (n : ℕ) :=
                Nat.add_lt_add_left hr _
            _ = (n : ℕ) * (m + 2) := by ring
        omega
      · simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at hj
        have hmul : (n : ℕ) * (m + 2) = (n : ℕ) * (m + 1) + (n : ℕ) := by ring
        have hm1 : 1 ≤ (n : ℕ) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
        refine ⟨j + 1 - (n : ℕ) * (m + 1),
          Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), ?_⟩
        · omega
        · dsimp only; omega
      · rw [Finset.mem_range] at hr
        dsimp only
        rw [Nat.sub_add_cancel (by linarith : 1 ≤ (n : ℕ) * (m + 1) + r)]
    have htel : ∀ N : ℕ, ∑ j ∈ Finset.range N,
          TauCeti.hardyBasis.repr ((zetaShiftOp τ).adjoint g) (j + 1) =
        (((N + 1 : ℕ) : ℂ) ^ ((-τ : ℝ) * Complex.I)) *
          (∑ k ∈ Finset.range (N + 1), TauCeti.hardyBasis.repr g k) -
        TauCeti.hardyBasis.repr g 0 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, hardyBasis_repr_adjoint_zetaShiftOp_succ]
        have hcast : ((N + 1 + 1 : ℕ) : ℂ) = (N + 2 : ℂ) := by push_cast; ring
        have hcast1 : ((N + 1 : ℕ) : ℂ) = (N + 1 : ℂ) := by push_cast; ring
        rw [hcast, hcast1]; ring
    have hm1_pos : 1 ≤ (n : ℕ) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
    have hm2_pos : 1 ≤ (n : ℕ) * (m + 2) := Nat.mul_pos (by omega) (Nat.succ_pos (m + 1))
    rw [hsplit, htel, htel, Nat.sub_add_cancel hm2_pos, Nat.sub_add_cancel hm1_pos]
    have hsum_blk : ∀ M : ℕ,
        ∑ k ∈ Finset.range ((n : ℕ) * M), TauCeti.hardyBasis.repr g k =
          ∑ p ∈ Finset.range M,
            TauCeti.hardyBasis.repr ((PaperLib.HardySpace.noorOp n).adjoint g) p := by
      intro M
      simp_rw [PaperLib.HardySpace.hardyBasis_repr_adjoint_noorOp n]
      rw [← Finset.sum_product']
      refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ (n : ℕ) * p.1 + p.2)
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        calc (n : ℕ) * p.1 + p.2 < (n : ℕ) * p.1 + (n : ℕ) := Nat.add_lt_add_left hp.2 _
          _ = (n : ℕ) * (p.1 + 1) := by ring
          _ ≤ (n : ℕ) * M := Nat.mul_le_mul_left (n : ℕ) hp.1
      · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have hq : p₁.1 = p₂.1 := by
          have h1' : ((n : ℕ) * p₁.1 + p₁.2) / (n : ℕ) = p₁.1 := by
            rw [add_comm, mul_comm, Nat.add_mul_div_right _ _ hn,
              Nat.div_eq_of_lt hp₁.2, zero_add]
          have h2' : ((n : ℕ) * p₂.1 + p₂.2) / (n : ℕ) = p₂.1 := by
            rw [add_comm, mul_comm, Nat.add_mul_div_right _ _ hn,
              Nat.div_eq_of_lt hp₂.2, zero_add]
          rw [← h1', ← h2', heq]
        have hr : p₁.2 = p₂.2 := by rw [hq] at heq; omega
        exact Prod.ext hq hr
      · simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨(k / (n : ℕ), k % (n : ℕ)), ?_, Nat.div_add_mod k (n : ℕ)⟩
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt k hn⟩
    rw [hsum_blk (m + 2), hsum_blk (m + 1)]
    have hm2_pos' : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hm1_pos' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hcast2 : (((n : ℕ) * (m + 2) : ℕ) : ℂ) = ((n : ℝ) : ℂ) * (((m + 2 : ℕ) : ℝ) : ℂ) := by
      push_cast; ring
    have hcast1 : (((n : ℕ) * (m + 1) : ℕ) : ℂ) = ((n : ℝ) : ℂ) * (((m + 1 : ℕ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast2, hcast1,
      Complex.mul_cpow_ofReal_nonneg hn_pos.le hm2_pos'.le,
      Complex.mul_cpow_ofReal_nonneg hn_pos.le hm1_pos'.le]
    push_cast
    ring

private lemma nat_cpow_mul_I_mul_neg {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) * ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) = 1 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.cpow_add _ _ hn_ne]
  have hexp : (τ : ℂ) * Complex.I + ((-τ : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [hexp, Complex.cpow_zero]

private lemma conj_nat_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    starRingEnd ℂ ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) = (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have harg : (((n : ℕ) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hn_pos.le]; exact Real.pi_ne_zero.symm
  have hc := Complex.conj_cpow (((n : ℕ) : ℝ) : ℂ) ((τ : ℂ) * Complex.I) harg
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at hc
  rw [← Complex.ofReal_natCast,
    show ((-τ : ℝ) : ℂ) * Complex.I = (τ : ℂ) * -Complex.I by push_cast; ring, ← hc]

private lemma conj_nat_cpow_mul_I {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    starRingEnd ℂ ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) = (n : ℂ) ^ ((-τ : ℝ) * Complex.I) := by
  have hc := congrArg (starRingEnd ℂ) (conj_nat_cpow_neg_mul_I hn τ)
  rw [starRingEnd_self_apply] at hc
  exact hc.symm

private lemma adjoint_smul_op (c : ℂ) (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    (c • A).adjoint = (starRingEnd ℂ c) • A.adjoint := by
  simp [← ContinuousLinearMap.star_eq_adjoint, star_smul]

/-- Equivalent form of the dilation-averaging intertwining law: for any bounded operator $T$ on
`TauCeti.HardySpace`, $n \in \mathbb{N}_+$, and $\tau \in \mathbb{R}$,
$W_n T = n^{-i\tau} T W_n \iff T W_n = n^{i\tau} W_n T$. -/
theorem noorOp_comp_iff_comp_noorOp
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (n : ℕ+) (τ : ℝ) :
    (PaperLib.HardySpace.noorOp n).comp T =
      ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) • (T.comp (PaperLib.HardySpace.noorOp n)) ↔
      T.comp (PaperLib.HardySpace.noorOp n) =
        ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) • ((PaperLib.HardySpace.noorOp n).comp T) := by
  have hmul := nat_cpow_mul_I_mul_neg n.pos τ
  have hmul' :
      ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) * ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) = 1 := by
    rw [mul_comm, hmul]
  constructor <;> intro h
  · have h1 := congrArg (((n : ℂ) ^ ((τ : ℂ) * Complex.I)) • ·) h
    rw [smul_smul, hmul, one_smul] at h1
    exact h1.symm
  · have h1 := congrArg (((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) • ·) h
    rw [smul_smul, hmul', one_smul] at h1
    exact h1.symm

/-- Adjoint equivalence for the dilation-averaging intertwining law: for any bounded operator $T$
on `TauCeti.HardySpace`, $n \in \mathbb{N}_+$, and $\tau \in \mathbb{R}$,
$W_n^* T^* = n^{-i\tau} T^* W_n^* \iff W_n T = n^{-i\tau} T W_n$. -/
theorem adjoint_noorOp_intertwine_iff
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (n : ℕ+) (τ : ℝ) :
    (PaperLib.HardySpace.noorOp n).adjoint.comp T.adjoint =
      ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) •
        (T.adjoint.comp (PaperLib.HardySpace.noorOp n).adjoint) ↔
      (PaperLib.HardySpace.noorOp n).comp T =
        ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) • (T.comp (PaperLib.HardySpace.noorOp n)) := by
  have hstar1 := conj_nat_cpow_neg_mul_I n.pos τ
  have hstar2 := conj_nat_cpow_mul_I n.pos τ
  rw [noorOp_comp_iff_comp_noorOp T n τ]
  constructor <;> intro h
  · have hadj := congrArg ContinuousLinearMap.adjoint h
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint, adjoint_smul_op, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint, hstar1] at hadj
    exact hadj
  · have hadj := congrArg ContinuousLinearMap.adjoint h
    rw [ContinuousLinearMap.adjoint_comp, adjoint_smul_op, ContinuousLinearMap.adjoint_comp,
      hstar2] at hadj
    exact hadj

/-- Operator intertwining relation between $W_n$ and $T_\tau$: for every $n \in \mathbb{N}_+$ and
$\tau \in \mathbb{R}$, $W_n T_\tau = n^{-i\tau} T_\tau W_n$. -/
theorem noorOp_comp_zetaShiftOp (n : ℕ+) (τ : ℝ) :
    (PaperLib.HardySpace.noorOp n).comp (zetaShiftOp τ) =
      ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) •
        ((zetaShiftOp τ).comp (PaperLib.HardySpace.noorOp n)) :=
  (adjoint_noorOp_intertwine_iff (zetaShiftOp τ) n τ).mp
    (adjoint_noorOp_comp_adjoint_zetaShiftOp n τ)

/-- Equivalent operator intertwining relation $T_\tau W_n = n^{i\tau} W_n T_\tau$ for every
$n \in \mathbb{N}_+$ and $\tau \in \mathbb{R}$. -/
theorem zetaShiftOp_comp_noorOp (n : ℕ+) (τ : ℝ) :
    (zetaShiftOp τ).comp (PaperLib.HardySpace.noorOp n) =
      ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) •
        ((PaperLib.HardySpace.noorOp n).comp (zetaShiftOp τ)) :=
  (noorOp_comp_iff_comp_noorOp (zetaShiftOp τ) n τ).mp
    (noorOp_comp_zetaShiftOp n τ)

private lemma summable_inv_succ_sq :
    Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
    Nat.succ_injective
  simpa only [Function.comp_def, Nat.succ_eq_add_one, Real.rpow_two] using h

private lemma eq_zero_of_forall_inner_zetaKernel_eq_zero_sum {f : TauCeti.HardySpace}
    (hf : ∀ s : ℂ, 1 / 2 < s.re → ⟪zetaKernel s, f⟫_ℂ = 0)
    (ha_le : ∀ j : ℕ, ‖TauCeti.hardyBasis.repr f j‖ ≤ ‖f‖) {σ : ℝ} (hσ : 2 < σ) :
    let a : ℕ → ℂ := fun j ↦ TauCeti.hardyBasis.repr f j
    let d : ℕ → ℂ := fun j ↦ a j - a (j + 1)
    Summable (fun j : ℕ ↦ ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * d j) ∧
      ∑' j : ℕ, ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * d j = 0 := by
  intro a d
  have hσ_pos : (0 : ℝ) < σ := by linarith
  have hs_re : 1 / 2 < ((σ : ℂ)).re := by simp; linarith
  let g : ℕ → ℂ := fun j ↦ ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * a j
  let h : ℕ → ℂ := fun j ↦ ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * a (j + 1)
  have hnorm_pow : ∀ j : ℕ,
      ‖((j + 1 : ℂ) ^ (1 - (σ : ℂ)))‖ = (((j + 1 : ℕ) : ℝ) ^ (σ - 1))⁻¹ := fun j ↦ by
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((j + 1 : ℂ)) = (((j + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hj_pos]
    have hre : (1 - (σ : ℂ)).re = -(σ - 1) := by simp
    rw [hre, Real.rpow_neg hj_pos.le]
  have hdom : Summable fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ (σ - 1))⁻¹ * ‖f‖ :=
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ - 1)).comp_injective
      Nat.succ_injective).mul_right ‖f‖
  have hg_sum : Summable g := Summable.of_norm_bounded hdom fun j ↦ by
    dsimp only [g]; rw [norm_mul, hnorm_pow]; gcongr; exact ha_le j
  have hh_sum : Summable h := Summable.of_norm_bounded hdom fun j ↦ by
    dsimp only [h]; rw [norm_mul, hnorm_pow]; gcongr; exact ha_le (j + 1)
  have hdiff_sum : Summable fun j : ℕ ↦ ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * d j := by
    have heq : (fun j : ℕ ↦ ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * d j) = fun j ↦ g j - h j := by
      ext j; dsimp only [g, h, d]; ring
    rw [heq]; exact hg_sum.sub hh_sum
  refine ⟨hdiff_sum, ?_⟩
  have hinner := hf (σ : ℂ) hs_re
  rw [← TauCeti.hardyBasis.repr.inner_map_map, lp.inner_eq_tsum] at hinner
  have hsum_in : Summable fun j : ℕ ↦
      ⟪TauCeti.hardyBasis.repr (zetaKernel (σ : ℂ)) j, a j⟫_ℂ := lp.summable_inner _ _
  rw [hsum_in.tsum_eq_zero_add] at hinner
  have hterm0 : ⟪TauCeti.hardyBasis.repr (zetaKernel (σ : ℂ)) 0, a 0⟫_ℂ =
      -(1 / (σ : ℂ)) * g 0 := by
    rw [RCLike.inner_apply, hardyBasis_repr_zetaKernel_zero hs_re]
    simp only [map_neg, map_div₀, map_one, Complex.conj_ofReal, g, Nat.cast_zero, zero_add,
      Complex.one_cpow, one_mul]
    ring
  have hterm_succ : ∀ j : ℕ,
      ⟪TauCeti.hardyBasis.repr (zetaKernel (σ : ℂ)) (j + 1), a (j + 1)⟫_ℂ =
        -(1 / (σ : ℂ)) * (g (j + 1) - h j) := fun j ↦ by
    rw [RCLike.inner_apply, hardyBasis_repr_zetaKernel_succ hs_re j]
    have hconj_cpow : ∀ m : ℕ,
        starRingEnd ℂ (((m + 1 : ℂ)) ^ (1 - (σ : ℂ))) = ((m + 1 : ℂ) ^ (1 - (σ : ℂ))) := by
      intro m
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((m + 1 : ℂ)) = (((m + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      have harg : ((((m + 1 : ℕ) : ℝ) : ℂ)).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hm_pos.le]; exact Real.pi_ne_zero.symm
      have hc := Complex.conj_cpow (((m + 1 : ℕ) : ℝ) : ℂ) (1 - (σ : ℂ)) harg
      simp only [Complex.conj_ofReal, map_sub, map_one] at hc
      rw [hcast, ← hc]
    have hcast2 : ((j + 2 : ℂ)) = (((j + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
    simp only [map_neg, map_div₀, map_one, map_mul, map_sub, Complex.conj_ofReal, hcast2,
      hconj_cpow]
    dsimp only [g, h]; push_cast; ring
  rw [hterm0] at hinner
  simp_rw [hterm_succ, tsum_mul_left] at hinner
  have hmul_zero : -(1 / (σ : ℂ)) * (g 0 + ∑' j : ℕ, (g (j + 1) - h j)) = 0 := by
    simpa only [mul_add] using hinner
  have hσ_ne : -(1 / (σ : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hσ_pos.ne'))
  have hgh : g 0 + ∑' j : ℕ, (g (j + 1) - h j) = 0 :=
    (mul_eq_zero.mp hmul_zero).resolve_left hσ_ne
  have hg_shift : Summable fun j : ℕ ↦ g (j + 1) := (summable_nat_add_iff 1).mpr hg_sum
  have hsplit_sub : g 0 + ∑' j : ℕ, (g (j + 1) - h j) = ∑' j : ℕ, (g j - h j) := by
    rw [hg_shift.tsum_sub hh_sum, ← add_sub_assoc, ← hg_sum.tsum_eq_zero_add,
      hg_sum.tsum_sub hh_sum]
  rw [hsplit_sub] at hgh
  have heq : (fun j : ℕ ↦ ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * d j) = fun j ↦ g j - h j := by
    ext j; dsimp only [g, h, d]; ring
  rwa [heq]

private lemma eq_zero_of_forall_inner_zetaKernel_eq_zero {f : TauCeti.HardySpace}
    (hf : ∀ s : ℂ, 1 / 2 < s.re → ⟪zetaKernel s, f⟫_ℂ = 0) : f = 0 := by
  let a : ℕ → ℂ := fun j ↦ TauCeti.hardyBasis.repr f j
  have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by simp
  have ha_sum : Summable fun j : ℕ ↦ ‖a j‖ ^ (2 : ℝ) := by
    simpa only [hp2] using (lp.memℓp (TauCeti.hardyBasis.repr f)).summable (by simp)
  have ha_le : ∀ j : ℕ, ‖a j‖ ≤ ‖f‖ := fun j ↦ by
    have htsum : ∑' k : ℕ, ‖a k‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := by
      rw [← TauCeti.hardyBasis.repr.norm_map f, ← hp2, lp.norm_rpow_eq_tsum (by simp)]
    have hj_le : ‖a j‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) := by
      rw [← htsum]; exact ha_sum.le_tsum j (fun _ _ ↦ by positivity)
    rw [Real.rpow_two, Real.rpow_two] at hj_le
    nlinarith [norm_nonneg (a j), norm_nonneg f]
  let d : ℕ → ℂ := fun j ↦ a j - a (j + 1)
  have hd_le : ∀ j : ℕ, ‖d j‖ ≤ 2 * ‖f‖ := fun j ↦
    (norm_sub_le (a j) (a (j + 1))).trans (by linarith [ha_le j, ha_le (j + 1)])
  have hd_zero : ∀ N : ℕ, d N = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      let cN : ℝ := 2 * ‖f‖ * ((N + 1 : ℝ) ^ 2) * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹
      let qN : ℝ := (N + 1 : ℝ) / (N + 2 : ℝ)
      have htail_bound : ∀ m : ℕ, ‖d N‖ ≤ cN * qN ^ m := by
        intro m
        let σ : ℝ := (m : ℝ) + 3
        have hσ2 : 2 < σ := by dsimp [σ]; linarith [Nat.cast_nonneg (α := ℝ) m]
        obtain ⟨hsum, hzero⟩ := eq_zero_of_forall_inner_zetaKernel_eq_zero_sum hf ha_le hσ2
        change Summable (fun j : ℕ ↦ ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * d j) at hsum
        change (∑' j : ℕ, ((j + 1 : ℂ) ^ (1 - (σ : ℂ))) * d j) = 0 at hzero
        rw [← hsum.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ,
          Finset.sum_eq_zero fun j hj ↦ by
            rw [Finset.mem_range] at hj
            rw [ih j hj, mul_zero],
          zero_add] at hzero
        have heq_neg : ((N + 1 : ℂ) ^ (1 - (σ : ℂ))) * d N =
            -(∑' k : ℕ, (((k + (N + 1) : ℕ) + 1 : ℂ) ^ (1 - (σ : ℂ))) * d (k + (N + 1))) := by
          refine eq_neg_of_add_eq_zero_left ?_
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hzero
        have hnorm_eq : ((N + 1 : ℝ) ^ (1 - σ)) * ‖d N‖ =
            ‖∑' k : ℕ, (((k + (N + 1) : ℕ) + 1 : ℂ) ^ (1 - (σ : ℂ))) * d (k + (N + 1))‖ := by
          have h1 := congrArg norm heq_neg
          have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
          have hcastN : ((N + 1 : ℂ)) = (((N + 1 : ℝ) : ℂ)) := by push_cast; rfl
          rw [norm_neg, norm_mul, hcastN, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos] at h1
          simpa only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] using h1
        have htail_sum : Summable fun k : ℕ ↦
            ‖(((k + (N + 1) : ℕ) + 1 : ℂ) ^ (1 - (σ : ℂ))) * d (k + (N + 1))‖ :=
          (hsum.comp_injective (add_left_injective (N + 1))).norm
        have hmaj_sum : Summable fun k : ℕ ↦
            ((N + 1 : ℝ) ^ (1 - σ)) * (2 * ‖f‖ * ((N + 1 : ℝ) ^ 2) *
              (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * qN ^ m :=
          ((summable_inv_succ_sq.mul_left (2 * ‖f‖ * ((N + 1 : ℝ) ^ 2))).mul_left
            ((N + 1 : ℝ) ^ (1 - σ))).mul_right (qN ^ m)
        have hpt : ∀ k : ℕ,
            ‖(((k + (N + 1) : ℕ) + 1 : ℂ) ^ (1 - (σ : ℂ))) * d (k + (N + 1))‖ ≤
              ((N + 1 : ℝ) ^ (1 - σ)) * (2 * ‖f‖ * ((N + 1 : ℝ) ^ 2) *
                (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * qN ^ m := by
          intro k
          have hkN_pos : (0 : ℝ) < ((k + (N + 1) + 1 : ℕ) : ℝ) := by positivity
          have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hcastK : (((k + (N + 1) : ℕ) + 1 : ℂ)) =
              ((((k + (N + 1) + 1 : ℕ) : ℝ) : ℂ)) := by push_cast; rfl
          rw [norm_mul, hcastK, Complex.norm_cpow_eq_rpow_re_of_pos hkN_pos]
          simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
          have hratio_le : (N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ) ≤ qN := by
            dsimp only [qN]; gcongr
            exact_mod_cast (by omega : N + 2 ≤ k + (N + 1) + 1)
          have hratio_sq : ((N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ)) ^ 2 ≤
              ((N + 1 : ℝ) ^ 2) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [div_pow, div_eq_mul_inv]
            gcongr
            exact_mod_cast (by omega : k ≤ k + (N + 1))
          have hpow_split : ((k + (N + 1) + 1 : ℕ) : ℝ) ^ (1 - σ) =
              ((N + 1 : ℝ) ^ (1 - σ)) *
                ((N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ)) ^ (σ - 1) := by
            rw [Real.div_rpow hN1_pos.le hkN_pos.le,
              show 1 - σ = -(σ - 1) by ring, Real.rpow_neg hkN_pos.le,
              Real.rpow_neg hN1_pos.le, div_eq_mul_inv,
              ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hN1_pos _).ne', one_mul]
          have hσ_split : ((N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ)) ^ (σ - 1) =
              ((N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ)) ^ (m : ℝ) *
                ((N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ)) ^ 2 := by
            have h2m : σ - 1 = (m : ℝ) + (2 : ℝ) := by dsimp [σ]; ring
            rw [h2m, Real.rpow_add (div_pos hN1_pos hkN_pos), Real.rpow_two]
          calc ((k + (N + 1) + 1 : ℕ) : ℝ) ^ (1 - σ) * ‖d (k + (N + 1))‖
              ≤ ((k + (N + 1) + 1 : ℕ) : ℝ) ^ (1 - σ) * (2 * ‖f‖) := by
                gcongr; exact hd_le _
            _ = ((N + 1 : ℝ) ^ (1 - σ)) *
                  (((N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ)) ^ (m : ℝ) *
                    ((N + 1 : ℝ) / ((k + (N + 1) + 1 : ℕ) : ℝ)) ^ 2) * (2 * ‖f‖) := by
                rw [hpow_split, hσ_split]
            _ ≤ ((N + 1 : ℝ) ^ (1 - σ)) *
                  (qN ^ m * (((N + 1 : ℝ) ^ 2) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) * (2 * ‖f‖) := by
                gcongr
                rw [← Real.rpow_natCast qN m]
                exact Real.rpow_le_rpow (by positivity) hratio_le (Nat.cast_nonneg m)
            _ = ((N + 1 : ℝ) ^ (1 - σ)) * (2 * ‖f‖ * ((N + 1 : ℝ) ^ 2) *
                  (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * qN ^ m := by ring
        have hle : ((N + 1 : ℝ) ^ (1 - σ)) * ‖d N‖ ≤
            ∑' k : ℕ, ((N + 1 : ℝ) ^ (1 - σ)) * (2 * ‖f‖ * ((N + 1 : ℝ) ^ 2) *
              (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * qN ^ m :=
          calc ((N + 1 : ℝ) ^ (1 - σ)) * ‖d N‖
              = ‖∑' k : ℕ, (((k + (N + 1) : ℕ) + 1 : ℂ) ^ (1 - (σ : ℂ))) * d (k + (N + 1))‖ :=
                hnorm_eq
            _ ≤ ∑' k : ℕ, ‖(((k + (N + 1) : ℕ) + 1 : ℂ) ^ (1 - (σ : ℂ))) * d (k + (N + 1))‖ :=
                norm_tsum_le_tsum_norm htail_sum
            _ ≤ ∑' k : ℕ, ((N + 1 : ℝ) ^ (1 - σ)) * (2 * ‖f‖ * ((N + 1 : ℝ) ^ 2) *
                  (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * qN ^ m :=
                htail_sum.tsum_le_tsum hpt hmaj_sum
        have hfactor : ∑' k : ℕ, ((N + 1 : ℝ) ^ (1 - σ)) * (2 * ‖f‖ * ((N + 1 : ℝ) ^ 2) *
              (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * qN ^ m =
            ((N + 1 : ℝ) ^ (1 - σ)) * (cN * qN ^ m) := by
          simp_rw [tsum_mul_right, tsum_mul_left]; dsimp only [cN]; ring
        rw [hfactor] at hle
        exact le_of_mul_le_mul_left hle (Real.rpow_pos_of_pos (by positivity) _)
      have htend : Tendsto (fun m : ℕ ↦ cN * qN ^ m) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := qN) (by dsimp [qN]; positivity)
            (by dsimp [qN]; rw [div_lt_one (by positivity)]; linarith)).const_mul cN
      have hnorm0 : ‖d N‖ = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend
          (Eventually.of_forall htail_bound)) (norm_nonneg _)
      exact norm_eq_zero.mp hnorm0
  refine injective_diffShiftOp ?_
  rw [map_zero]
  apply TauCeti.hardyBasis.repr.injective
  ext k
  rw [hardyBasis_repr_diffShiftOp, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact hd_zero k

private lemma eq_of_eqOn_zetaKernel
    {A B : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    (hAB : ∀ s : ℂ, 1 / 2 < s.re → A (zetaKernel s) = B (zetaKernel s)) : A = B := by
  suffices h : A.adjoint = B.adjoint by
    simpa [ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint h
  ext g : 1
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_inner_zetaKernel_eq_zero fun s hs ↦ ?_
  rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_adjoint, hAB s hs, sub_self]

/-- General adjoint intertwining theorem: if a bounded operator $T$ on `TauCeti.HardySpace`
maps every reproducing kernel $k_s$ ($\mathrm{Re}\,s > 1/2$) via its adjoint to a scalar
multiple $c(s) k_{s - i\tau}$ ($\tau \in \mathbb{R}$), then
$W_n^* T^* = n^{-i\tau} T^* W_n^*$ for every $n \in \mathbb{N}_+$. -/
theorem adjoint_noorOp_comp_adjoint_of_maps_zetaKernel
    {T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace} {c : ℂ → ℂ} {τ : ℝ}
    (hT : ∀ s : ℂ, 1 / 2 < s.re →
      T.adjoint (zetaKernel s) = c s • zetaKernel (s - (τ : ℂ) * Complex.I))
    (n : ℕ+) :
    (PaperLib.HardySpace.noorOp n).adjoint.comp T.adjoint =
      ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) •
        (T.adjoint.comp (PaperLib.HardySpace.noorOp n).adjoint) := by
  refine eq_of_eqOn_zetaKernel fun s hs ↦ ?_
  have hs' : 1 / 2 < (s - (τ : ℂ) * Complex.I).re := by simpa using hs
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  have hexp : 1 - starRingEnd ℂ (s - (τ : ℂ) * Complex.I) =
      ((-τ : ℝ) * Complex.I) + (1 - starRingEnd ℂ s) := by
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp only [ContinuousLinearMap.comp_apply, smul_apply, hT s hs,
    map_smul, adjoint_noorOp_zetaKernel n hs, adjoint_noorOp_zetaKernel n hs']
  rw [hexp, Complex.cpow_add _ _ hn_ne, smul_smul, smul_smul, smul_smul]
  congr 1; ring

/-- General operator intertwining theorem: if $T^* k_s = c(s) k_{s - i\tau}$ for all
$\mathrm{Re}\,s > 1/2$ ($\tau \in \mathbb{R}$), then $W_n T = n^{-i\tau} T W_n$ for every
$n \in \mathbb{N}_+$. -/
theorem noorOp_comp_of_maps_zetaKernel
    {T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace} {c : ℂ → ℂ} {τ : ℝ}
    (hT : ∀ s : ℂ, 1 / 2 < s.re →
      T.adjoint (zetaKernel s) = c s • zetaKernel (s - (τ : ℂ) * Complex.I))
    (n : ℕ+) :
    (PaperLib.HardySpace.noorOp n).comp T =
      ((n : ℂ) ^ ((-τ : ℝ) * Complex.I)) • (T.comp (PaperLib.HardySpace.noorOp n)) :=
  (adjoint_noorOp_intertwine_iff T n τ).mp
    (adjoint_noorOp_comp_adjoint_of_maps_zetaKernel hT n)

/-- Equivalent general operator intertwining relation: if $T^* k_s = c(s) k_{s - i\tau}$ for
all $\mathrm{Re}\,s > 1/2$ ($\tau \in \mathbb{R}$), then $T W_n = n^{i\tau} W_n T$ for every
$n \in \mathbb{N}_+$. -/
theorem comp_noorOp_of_maps_zetaKernel
    {T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace} {c : ℂ → ℂ} {τ : ℝ}
    (hT : ∀ s : ℂ, 1 / 2 < s.re →
      T.adjoint (zetaKernel s) = c s • zetaKernel (s - (τ : ℂ) * Complex.I))
    (n : ℕ+) :
    T.comp (PaperLib.HardySpace.noorOp n) =
      ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) • ((PaperLib.HardySpace.noorOp n).comp T) :=
  (noorOp_comp_iff_comp_noorOp T n τ).mp
    (noorOp_comp_of_maps_zetaKernel hT n)

/-- Non-vacuity witness for the kernel-translation hypothesis: `zetaShiftOp τ` maps every
reproducing kernel $k_s$ ($\mathrm{Re}\,s > 1/2$) via its adjoint to a nonzero scalar multiple
of $k_{s - i\tau}$. -/
theorem nonempty_zetaKernel_shift_pair (τ : ℝ) :
    ∃ (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (c : ℂ → ℂ),
      (∀ s : ℂ, 1 / 2 < s.re →
        T.adjoint (zetaKernel s) = c s • zetaKernel (s - (τ : ℂ) * Complex.I)) ∧
      ∀ s : ℂ, 1 / 2 < s.re → c s ≠ 0 := by
  refine ⟨zetaShiftOp τ, fun s ↦ (starRingEnd ℂ s + (τ : ℂ) * Complex.I) / starRingEnd ℂ s,
    fun s hs ↦ adjoint_zetaShiftOp_zetaKernel τ hs, fun s hs ↦ ?_⟩
  have hs_ne : starRingEnd ℂ s ≠ 0 := fun h ↦ by
    have : s.re = 0 := by simpa using congrArg Complex.re h
    linarith
  have hnum_ne : starRingEnd ℂ s + (τ : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have : s.re = 0 := by simpa using congrArg Complex.re h
    linarith
  exact div_ne_zero hnum_ne hs_ne

private lemma two_cpow_pi_div_two_log_two :
    (2 : ℂ) ^ (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  have hexp : (Real.log 2 : ℂ) * (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hreal : Real.log 2 * (Real.pi / (2 * Real.log 2)) = Real.pi / 2 := by
      field_simp [hlog2]
    rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma two_cpow_neg_pi_div_two_log_two :
    (2 : ℂ) ^ ((-(Real.pi / (2 * Real.log 2)) : ℝ) * Complex.I) = -Complex.I := by
  have hc := congrArg (starRingEnd ℂ) two_cpow_pi_div_two_log_two
  have hconj := conj_nat_cpow_mul_I (by norm_num : 1 ≤ 2) (Real.pi / (2 * Real.log 2))
  rw [Nat.cast_ofNat] at hconj
  rw [hconj, Complex.conj_I] at hc
  exact hc

/-- Counterexample refuting the $+i\tau$ sign in the intertwining claim: at $n = 2$ and
$\tau = \pi / (2 \log 2)$, any operator $T$ with $T^* k_s = c(s) k_{s - i\tau}$
($\mathrm{Re}\,s > 1/2$) and some $s$ ($\mathrm{Re}\,s > 1/2$) satisfying $c(s) \ne 0$ violates
both $W_2^* T^* = 2^{i\tau} T^* W_2^*$ and $W_2 T = 2^{i\tau} T W_2$. -/
theorem not_intertwine_pos_sign_of_maps_zetaKernel
    {T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace} {c : ℂ → ℂ}
    (hT : ∀ s : ℂ, 1 / 2 < s.re →
      T.adjoint (zetaKernel s) =
        c s • zetaKernel (s - ((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I))
    (hs : ∃ s : ℂ, 1 / 2 < s.re ∧ c s ≠ 0) :
    let τ : ℝ := Real.pi / (2 * Real.log 2)
    (PaperLib.HardySpace.noorOp 2).adjoint.comp T.adjoint ≠
        ((2 : ℂ) ^ ((τ : ℂ) * Complex.I)) •
          (T.adjoint.comp (PaperLib.HardySpace.noorOp 2).adjoint) ∧
      (PaperLib.HardySpace.noorOp 2).comp T ≠
        ((2 : ℂ) ^ ((τ : ℂ) * Complex.I)) •
          (T.comp (PaperLib.HardySpace.noorOp 2)) := by
  intro τ
  have hadj_ne : (PaperLib.HardySpace.noorOp 2).adjoint.comp T.adjoint ≠
      ((2 : ℂ) ^ ((τ : ℂ) * Complex.I)) •
        (T.adjoint.comp (PaperLib.HardySpace.noorOp 2).adjoint) := by
    intro hpos
    obtain ⟨s₀, hs₀, hc₀⟩ := hs
    have hneg := adjoint_noorOp_comp_adjoint_of_maps_zetaKernel hT (2 : ℕ+)
    have hpt := DFunLike.congr_fun (hneg.symm.trans hpos) (zetaKernel s₀)
    have hs₀' : 1 / 2 < (s₀ - (τ : ℂ) * Complex.I).re := by simpa using hs₀
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      adjoint_noorOp_zetaKernel (2 : ℕ+) hs₀, map_smul, hT s₀ hs₀, smul_smul] at hpt
    have hpow_ne : (2 : ℂ) ^ (1 - starRingEnd ℂ s₀) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]; exact Or.inl (by norm_num)
    have hne0 : (2 : ℂ) ^ (1 - starRingEnd ℂ s₀) * c s₀ ≠ 0 := mul_ne_zero hpow_ne hc₀
    have hk_ne : zetaKernel (s₀ - (τ : ℂ) * Complex.I) ≠ 0 := zetaKernel_ne_zero hs₀'
    simp only [PNat.val_ofNat, Nat.cast_ofNat] at hpt
    have hsub0 : (((2 : ℂ) ^ ((-τ : ℝ) * Complex.I) - (2 : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        ((2 : ℂ) ^ (1 - starRingEnd ℂ s₀) * c s₀)) • zetaKernel (s₀ - (τ : ℂ) * Complex.I) = 0 := by
      rw [sub_mul, sub_smul, sub_eq_zero]
      exact hpt
    rcases smul_eq_zero.mp hsub0 with hscal | hk0
    · have hpow_eq : (2 : ℂ) ^ ((-τ : ℝ) * Complex.I) = (2 : ℂ) ^ ((τ : ℂ) * Complex.I) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hscal).resolve_right hne0)
      dsimp only [τ] at hpow_eq
      rw [two_cpow_neg_pi_div_two_log_two, two_cpow_pi_div_two_log_two] at hpow_eq
      have him := congrArg Complex.im hpow_eq
      simp at him
      linarith
    · exact hk_ne hk0
  refine ⟨hadj_ne, fun hop ↦ hadj_ne ?_⟩
  have h1 := congrArg ContinuousLinearMap.adjoint hop
  have hconj := conj_nat_cpow_mul_I (by norm_num : 1 ≤ 2) τ
  have hmul := nat_cpow_mul_I_mul_neg (by norm_num : 1 ≤ 2) τ
  simp only [Nat.cast_ofNat] at hconj hmul
  rw [ContinuousLinearMap.adjoint_comp, adjoint_smul_op, ContinuousLinearMap.adjoint_comp,
    hconj] at h1
  have h2 := congrArg (((2 : ℂ) ^ ((τ : ℂ) * Complex.I)) • ·) h1
  rw [smul_smul, hmul, one_smul] at h2
  exact h2.symm

/-- Concrete counterexample for `zetaShiftOp` refuting the $+i\tau$ sign in the intertwining
identities at $n = 2$ and $\tau = \pi / (2 \log 2)$. -/
theorem not_intertwine_pos_sign_zetaShiftOp :
    let τ : ℝ := Real.pi / (2 * Real.log 2)
    (PaperLib.HardySpace.noorOp 2).adjoint.comp (zetaShiftOp τ).adjoint ≠
        ((2 : ℂ) ^ ((τ : ℂ) * Complex.I)) •
          ((zetaShiftOp τ).adjoint.comp (PaperLib.HardySpace.noorOp 2).adjoint) ∧
      (PaperLib.HardySpace.noorOp 2).comp (zetaShiftOp τ) ≠
        ((2 : ℂ) ^ ((τ : ℂ) * Complex.I)) •
          ((zetaShiftOp τ).comp (PaperLib.HardySpace.noorOp 2)) := by
  let τ : ℝ := Real.pi / (2 * Real.log 2)
  have h1_ne : ((starRingEnd ℂ (1 : ℂ) + (τ : ℂ) * Complex.I) / starRingEnd ℂ (1 : ℂ)) ≠ 0 := by
    simp only [map_one, div_one]
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  exact not_intertwine_pos_sign_of_maps_zetaKernel (fun s hs ↦ adjoint_zetaShiftOp_zetaKernel τ hs)
    ⟨1, by norm_num, h1_ne⟩

/-- Universal refutation of the $+i\tau$ sign in the intertwining implication: it is false that
every bounded operator $T$ mapping $k_s \mapsto c(s) k_{s - i\tau}$ ($\mathrm{Re}\,s > 1/2$)
under $T^*$ satisfies $W_n^* T^* = n^{i\tau} T^* W_n^*$ and $W_n T = n^{i\tau} T W_n$. -/
theorem not_forall_intertwine_pos_sign :
    ¬ ∀ (n : ℕ+) (τ : ℝ)
      (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (c : ℂ → ℂ),
      (∀ s : ℂ, 1 / 2 < s.re →
        T.adjoint (zetaKernel s) = c s • zetaKernel (s - (τ : ℂ) * Complex.I)) →
      (PaperLib.HardySpace.noorOp n).adjoint.comp T.adjoint =
          ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) •
            (T.adjoint.comp (PaperLib.HardySpace.noorOp n).adjoint) ∧
        (PaperLib.HardySpace.noorOp n).comp T =
          ((n : ℂ) ^ ((τ : ℂ) * Complex.I)) •
            (T.comp (PaperLib.HardySpace.noorOp n)) := by
  intro hall
  let τ : ℝ := Real.pi / (2 * Real.log 2)
  have h := hall (2 : ℕ+) τ (zetaShiftOp τ)
    (fun s ↦ (starRingEnd ℂ s + (τ : ℂ) * Complex.I) / starRingEnd ℂ s)
    (fun s hs ↦ adjoint_zetaShiftOp_zetaKernel τ hs)
  exact not_intertwine_pos_sign_zetaShiftOp.1 h.1

/-- Explicit upper-triangular matrix entries of $T_\tau$ in the monomial basis $(z^k)_{k \ge 0}$:
- $\langle z^j, T_\tau z^k \rangle = 0$ for $j > k$;
- $\langle z^k, T_\tau z^k \rangle = (k + 1)^{i\tau}$ on the diagonal;
- $\langle z^j, T_\tau z^k \rangle = (k + 1)^{i\tau} - k^{i\tau}$ for $j < k$. -/
theorem hardyBasis_matrix_zetaShiftOp (τ : ℝ) (j k : ℕ) :
    ⟪TauCeti.hardyBasis j, zetaShiftOp τ (TauCeti.hardyBasis k)⟫_ℂ =
      if k < j then 0
      else if j = k then ((k + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))
      else ((k + 1 : ℂ) ^ ((τ : ℂ) * Complex.I)) - ((k : ℂ) ^ ((τ : ℂ) * Complex.I)) := by
  have hinner : ∀ x : TauCeti.HardySpace,
      ⟪TauCeti.hardyBasis j, x⟫_ℂ = TauCeti.hardyBasis.repr x j := fun x ↦ by
    rw [← TauCeti.hardyBasis.repr.inner_map_map, HilbertBasis.repr_self, lp.inner_single_left]
    simp
  rw [hinner, hardyBasis_repr_zetaShiftOp]
  split_ifs with hlt heq
  · have hsum0 :
        (∑' m : ℕ,
          (((j + m + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) -
            ((j + m + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
            TauCeti.hardyBasis.repr (TauCeti.hardyBasis k) (j + m + 1)) = 0 := by
      have hz : (fun m : ℕ ↦
          (((j + m + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) -
            ((j + m + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
            TauCeti.hardyBasis.repr (TauCeti.hardyBasis k) (j + m + 1)) = fun _ ↦ 0 := by
        ext m; rw [HilbertBasis.repr_self, lp.single_apply]; simp [show k ≠ j + m + 1 by omega]
      rw [hz, tsum_zero]
    rw [hsum0, HilbertBasis.repr_self, lp.single_apply]
    simp [show k ≠ j by omega]
  · subst heq
    have hsum0 :
        (∑' m : ℕ,
          (((j + m + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) -
            ((j + m + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
            TauCeti.hardyBasis.repr (TauCeti.hardyBasis j) (j + m + 1)) = 0 := by
      have hz : (fun m : ℕ ↦
          (((j + m + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) -
            ((j + m + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
            TauCeti.hardyBasis.repr (TauCeti.hardyBasis j) (j + m + 1)) = fun _ ↦ 0 := by
        ext m; rw [HilbertBasis.repr_self, lp.single_apply]; simp [show j ≠ j + m + 1 by omega]
      rw [hz, tsum_zero]
    rw [hsum0, HilbertBasis.repr_self, lp.single_apply]
    simp
  · have hlt_jk : j < k := by omega
    let m₀ : ℕ := k - j - 1
    have hm₀_add1 : j + m₀ + 1 = k := by dsimp [m₀]; omega
    have hm₀_add2 : (j : ℂ) + (m₀ : ℂ) + 2 = (k + 1 : ℂ) := by
      have : j + m₀ + 2 = k + 1 := by omega
      exact_mod_cast this
    have hm₀_add1_c : (j : ℂ) + (m₀ : ℂ) + 1 = (k : ℂ) := by exact_mod_cast hm₀_add1
    have hsum_eq :
        (∑' m : ℕ,
          (((j + m + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) -
            ((j + m + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
            TauCeti.hardyBasis.repr (TauCeti.hardyBasis k) (j + m + 1)) =
          ((k + 1 : ℂ) ^ ((τ : ℂ) * Complex.I)) - ((k : ℂ) ^ ((τ : ℂ) * Complex.I)) := by
      rw [tsum_eq_single m₀ fun m hm ↦ ?_]
      · rw [hm₀_add1, hm₀_add2, hm₀_add1_c, HilbertBasis.repr_self, lp.single_apply]
        simp
      · rw [HilbertBasis.repr_self, lp.single_apply]
        have hne : k ≠ j + m + 1 := by dsimp [m₀] at hm; omega
        simp [hne]
    rw [hsum_eq, HilbertBasis.repr_self, lp.single_apply]
    simp [show k ≠ j by omega]

end

end Papers.arxiv_2610_03568
