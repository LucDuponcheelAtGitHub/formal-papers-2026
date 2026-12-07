module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_10483.OvalsLtNegOne
public import Papers.arxiv_2603_10483.OvalsGtNegOne

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Continuity of Refracting Ovals and Supporting-Oval Compactness Bounds

This module formalizes the first part of Section 3.3 (*Properties of the refractor*) of Feida Jiang
and Haokun Sui, *Near Field Refraction Problem With Loss of Energy in Negative Refractive Index
Material*, `arXiv:2603.10483v1`, establishing filter continuity of the oval profiles, convergence
of refracting ovals and their normals (`Lemma 3.7`, `Remark 3.3`), sharp parameter bounds
and compact subsequence extraction for supporting ovals (`Lemma 3.8`, `(3.6)`,
`(3.7)`), a two-dimensional counterexample to the stated lower bound in `(3.6)`, and
limit stability of supporting ovals across both regimes $\kappa < -1$ and $-1 < \kappa < 0$, under
standard Lean axioms. Closedness, $\sigma$-algebra measurability, and trace upper/lower limit
inclusions (`Lemma 3.5`, `Lemma 3.6`, `Lemma 3.9`) are proved in
`Papers.«arxiv-2603.10483».TraceProps`.

## Main declarations

* `Papers.«arxiv-2603.10483».tendsto_ovalCapThreshold`,
  `Papers.«arxiv-2603.10483».tendsto_ovalProfileLtNegOne`,
  `Papers.«arxiv-2603.10483».tendsto_ovalProfileGtNegOne`: filter continuity of the angular cap
  threshold $I_\kappa(P, b)$ and radial oval profiles $h_\kappa(x, P, b)$.
* `Papers.«arxiv-2603.10483».tendsto_refractingOvalLtNegOne_and_normal`,
  `Papers.«arxiv-2603.10483».tendsto_refractingOvalGtNegOne_and_normal`: filter limit membership
  $z_0 \in \Gamma(P_0, b_0)$ (resp. $\mathcal{O}(P_0, b_0)$) and convergence of unnormalized and
  unit normals along converging refracting ovals.
* `Papers.«arxiv-2603.10483».supportingOvalLtNegOne_bounds`,
  `Papers.«arxiv-2603.10483».supporting_oval_bounds_lt_neg_one`,
  `Papers.«arxiv-2603.10483».counterexample_lem3_8_lt_neg_one`,
  `Papers.«arxiv-2603.10483».supportingOvalGtNegOne_bounds`,
  `Papers.«arxiv-2603.10483».supporting_oval_bounds_gt_neg_one`,
  `Papers.«arxiv-2603.10483».exists_subseq_supporting_oval_lt_neg_one`,
  `Papers.«arxiv-2603.10483».exists_subseq_supporting_oval_gt_neg_one`,
  `Papers.«arxiv-2603.10483».isSupportingOvalLtNegOne_of_tendsto`,
  `Papers.«arxiv-2603.10483».isSupportingOvalGtNegOne_of_tendsto`: uniform parameter bounds on
  supporting ovals, compact subsequence extraction, supporting-oval limit stability, and a
  two-dimensional counterexample to the stated lower bound in `(3.6)`.

## Source correspondence

* `Lemma 3.7`, `Remark 3.3`: `tendsto_ovalCapThreshold`,
  `tendsto_ovalProfileLtNegOne`, `tendsto_ovalProfileGtNegOne`,
  `tendsto_refractingOvalLtNegOne_and_normal`, `tendsto_refractingOvalGtNegOne_and_normal`.
* `Lemma 3.8`, `(3.6)`, `(3.7)`: `supportingOvalLtNegOne_bounds`,
  `supporting_oval_bounds_lt_neg_one`, `counterexample_lem3_8_lt_neg_one`,
  `supportingOvalGtNegOne_bounds`, `supporting_oval_bounds_gt_neg_one`,
  `exists_subseq_supporting_oval_lt_neg_one`, `exists_subseq_supporting_oval_gt_neg_one`,
  `isSupportingOvalLtNegOne_of_tendsto`, `isSupportingOvalGtNegOne_of_tendsto`.

## Formalization notes

* In `arXiv:2603.10483v1`, `Lemma 3.8` (`(3.6)` / `(3.8)`), multiplying
  $|P_k - h(x_0, P_k, b_k) x_0| \ge (b_k - |P_k|) / (\kappa - 1)$ by $\kappa < -1 < 0$ reverses
  the inequality; `counterexample_lem3_8_lt_neg_one` exhibits an admissible two-dimensional
  single-oval refractor refuting $C_1 (1 - \kappa) + \kappa |P_k| \le b_k$. The quadratic upper
  bound $b_k^2 \le \kappa^2 (|P_k|^2 - C_1^2) + C_1^2$ together with $b_k \le \kappa |P_k| +
  (1 - \kappa) r_0 < 0$ yields $|b_k| \le \sqrt{\kappa^2 (|P_k|^2 - C_1^2) + C_1^2} <
  -\kappa |P_k|$ (`supporting_oval_bounds_lt_neg_one`), preserving boundedness and strict compact
  subsequence limits $\kappa |P_0| < b_0 < |P_0|$.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Section 1: Continuity of oval profiles and convergence of ovals and normals -/

/-- Filter continuity of `ovalCapThreshold κ P b` whenever $\kappa \ne 0$ and $P_0 \ne 0$. -/
theorem tendsto_ovalCapThreshold {α : Type*} {l : Filter α} {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {P : α → EuclideanSpace ℝ (Fin n)} {P₀ : EuclideanSpace ℝ (Fin n)} (hP₀ : P₀ ≠ 0)
    {b : α → ℝ} {b₀ : ℝ}
    (hP : Tendsto P l (𝓝 P₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun k ↦ ovalCapThreshold κ (P k) (b k)) l (𝓝 (ovalCapThreshold κ P₀ b₀)) := by
  simp_rw [ovalCapThreshold_def]
  have hPn : Tendsto (fun k ↦ ‖P k‖) l (𝓝 ‖P₀‖) := hP.norm
  have hrad : Tendsto
      (fun k ↦ Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P k‖ ^ 2 - b k ^ 2))) l
      (𝓝 (Real.sqrt ((κ ^ 2 - 1) * (κ ^ 2 * ‖P₀‖ ^ 2 - b₀ ^ 2)))) :=
    (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hPn.pow 2)).sub (hb.pow 2))).sqrt
  exact (hb.add hrad).div (tendsto_const_nhds.mul hPn)
    (mul_ne_zero (pow_ne_zero 2 hκ) (norm_ne_zero_iff.mpr hP₀))

/-- Filter continuity of `ovalProfileLtNegOne κ x P b` in $(x, P, b)$. -/
theorem tendsto_ovalProfileLtNegOne {α : Type*} {l : Filter α} {n : ℕ} (κ : ℝ)
    {x P : α → EuclideanSpace ℝ (Fin n)} {x₀ P₀ : EuclideanSpace ℝ (Fin n)}
    {b : α → ℝ} {b₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hP : Tendsto P l (𝓝 P₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun k ↦ ovalProfileLtNegOne κ (x k) (P k) (b k)) l
      (𝓝 (ovalProfileLtNegOne κ x₀ P₀ b₀)) := by
  simp_rw [ovalProfileLtNegOne_def]
  have hA : Tendsto (fun k ↦ κ ^ 2 * ⟪x k, P k⟫_ℝ - b k) l (𝓝 (κ ^ 2 * ⟪x₀, P₀⟫_ℝ - b₀)) :=
    (tendsto_const_nhds.mul (hx.inner hP)).sub hb
  have hC : Tendsto (fun k ↦ (κ ^ 2 - 1) * (κ ^ 2 * ‖P k‖ ^ 2 - b k ^ 2)) l
      (𝓝 ((κ ^ 2 - 1) * (κ ^ 2 * ‖P₀‖ ^ 2 - b₀ ^ 2))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.mul (hP.norm.pow 2)).sub (hb.pow 2))
  exact (hA.sub ((hA.pow 2).sub hC).sqrt).div_const (κ ^ 2 - 1)

/-- Filter continuity of `ovalProfileGtNegOne κ x P b` in $(x, P, b)$. -/
theorem tendsto_ovalProfileGtNegOne {α : Type*} {l : Filter α} {n : ℕ} (κ : ℝ)
    {x P : α → EuclideanSpace ℝ (Fin n)} {x₀ P₀ : EuclideanSpace ℝ (Fin n)}
    {b : α → ℝ} {b₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hP : Tendsto P l (𝓝 P₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun k ↦ ovalProfileGtNegOne κ (x k) (P k) (b k)) l
      (𝓝 (ovalProfileGtNegOne κ x₀ P₀ b₀)) := by
  simp_rw [ovalProfileGtNegOne_def]
  have hA : Tendsto (fun k ↦ b k - κ ^ 2 * ⟪x k, P k⟫_ℝ) l (𝓝 (b₀ - κ ^ 2 * ⟪x₀, P₀⟫_ℝ)) :=
    hb.sub (tendsto_const_nhds.mul (hx.inner hP))
  have hC : Tendsto (fun k ↦ (1 - κ ^ 2) * (b k ^ 2 - κ ^ 2 * ‖P k‖ ^ 2)) l
      (𝓝 ((1 - κ ^ 2) * (b₀ ^ 2 - κ ^ 2 * ‖P₀‖ ^ 2))) :=
    tendsto_const_nhds.mul ((hb.pow 2).sub (tendsto_const_nhds.mul (hP.norm.pow 2)))
  exact (hA.add ((hA.pow 2).sub hC).sqrt).div_const (1 - κ ^ 2)

private lemma tendsto_inv_norm_smul {α : Type*} {l : Filter α} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : α → E} {u₀ : E} (hu₀ : u₀ ≠ 0) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun k ↦ ‖u k‖⁻¹ • u k) l (𝓝 (‖u₀‖⁻¹ • u₀)) :=
  (hu.norm.inv₀ (norm_ne_zero_iff.mpr hu₀)).smul hu

private lemma unnormalized_normal_ne_zero {n : ℕ} {κ : ℝ} (hκ : |κ| ≠ 1)
    {z P : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) (hPz : P - z ≠ 0) :
    ‖z‖⁻¹ • z - κ • (‖P - z‖⁻¹ • (P - z)) ≠ 0 := by
  intro h0
  have heq : ‖z‖⁻¹ • z = κ • (‖P - z‖⁻¹ • (P - z)) := sub_eq_zero.mp h0
  have hnorm := congrArg norm heq
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_inv, abs_of_pos (norm_pos_iff.mpr hz), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),
    abs_inv, abs_of_pos (norm_pos_iff.mpr hPz), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hPz),
    mul_one] at hnorm
  exact hκ hnorm.symm

/-- Convergence of refracting ovals $\Gamma(P_k, b_k)$ and their normals for $\kappa < -1$: if
$P_k \to P_0$, $b_k \to b_0$ with $\kappa \|P_0\| < b_0 < \|P_0\|$, and $z_k \in \Gamma(P_k, b_k)$
converges to $z_0$, then $z_0 \in \Gamma(P_0, b_0)$, $z_0 \ne 0$, $P_0 - z_0 \ne 0$, and both the
unnormalized normal $\|z_k\|^{-1} z_k - \kappa \|P_k - z_k\|^{-1} (P_k - z_k)$ and its unit
normalization converge to those at $(P_0, z_0)$. -/
theorem tendsto_refractingOvalLtNegOne_and_normal {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {P z : α → EuclideanSpace ℝ (Fin n)} {P₀ z₀ : EuclideanSpace ℝ (Fin n)}
    {b : α → ℝ} {b₀ : ℝ}
    (hb₁ : κ * ‖P₀‖ < b₀) (hb₂ : b₀ < ‖P₀‖)
    (hP : Tendsto P l (𝓝 P₀)) (hb : Tendsto b l (𝓝 b₀))
    (hz_mem : ∀ k, z k ∈ refractingOvalLtNegOne κ (P k) (b k))
    (hz : Tendsto z l (𝓝 z₀)) :
    let ν := fun k ↦ ‖z k‖⁻¹ • z k - κ • (‖P k - z k‖⁻¹ • (P k - z k))
    let ν₀ := ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀))
    z₀ ∈ refractingOvalLtNegOne κ P₀ b₀ ∧
      z₀ ≠ 0 ∧ P₀ - z₀ ≠ 0 ∧ ν₀ ≠ 0 ∧
      Tendsto ν l (𝓝 ν₀) ∧
      Tendsto (fun k ↦ ‖ν k‖⁻¹ • ν k) l (𝓝 (‖ν₀‖⁻¹ • ν₀)) := by
  dsimp only
  have hP₀_pos : 0 < ‖P₀‖ := by nlinarith
  have hP₀ : P₀ ≠ 0 := norm_pos_iff.mp hP₀_pos
  have hev_P : ∀ᶠ k in l, P k ≠ 0 :=
    hP.eventually (isOpen_compl_singleton.mem_nhds hP₀)
  have hev_b₁ : ∀ᶠ k in l, κ * ‖P k‖ < b k :=
    (tendsto_const_nhds.mul hP.norm).eventually_lt hb hb₁
  have hev_b₂ : ∀ᶠ k in l, b k < ‖P k‖ :=
    hb.eventually_lt hP.norm hb₂
  have hev_all := hev_P.and (hev_b₁.and hev_b₂)
  have hev_min : ∀ᶠ k in l, (κ * ‖P k‖ - b k) / (κ - 1) ≤ ‖z k‖ := by
    refine hev_all.mono fun k ⟨hPk, hb₁k, hb₂k⟩ ↦ ?_
    rcases mem_refractingOvalLtNegOne_iff.mp (hz_mem k) with ⟨xk, hcapk, hzk⟩
    have hpos := ovalProfileLtNegOne_pos hκ hPk hb₁k hb₂k hcapk
    have hmin := ovalProfileLtNegOne_ge_min hκ xk.2 hPk hb₁k hb₂k hcapk
    have hnorm : ‖z k‖ = ovalProfileLtNegOne κ (xk : EuclideanSpace ℝ (Fin n)) (P k) (b k) := by
      rw [hzk, norm_smul, norm_eq_of_mem_sphere xk, mul_one, Real.norm_of_nonneg hpos.le]
    exact hnorm ▸ hmin
  have hmin_lim : Tendsto (fun k ↦ (κ * ‖P k‖ - b k) / (κ - 1)) l
      (𝓝 ((κ * ‖P₀‖ - b₀) / (κ - 1))) :=
    ((tendsto_const_nhds.mul hP.norm).sub hb).div_const (κ - 1)
  have hz₀_ge : (κ * ‖P₀‖ - b₀) / (κ - 1) ≤ ‖z₀‖ :=
    le_of_tendsto_of_tendsto hmin_lim hz.norm hev_min
  have hz₀_pos : 0 < ‖z₀‖ :=
    (div_pos_of_neg_of_neg (by linarith) (by linarith)).trans_le hz₀_ge
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖z₀‖⁻¹ • z₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_pos.le),
        inv_mul_cancel₀ hz₀_pos.ne']⟩
  let u : α → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖z k‖⁻¹ • z k
  have hu_lim : Tendsto u l (𝓝 (x₀ : EuclideanSpace ℝ (Fin n))) :=
    tendsto_inv_norm_smul hz₀_ne hz
  have hev_u : ∀ᶠ k in l,
      ovalCapThreshold κ (P k) (b k) * ‖P k‖ ≤ ⟪u k, P k⟫_ℝ ∧
        ‖z k‖ = ovalProfileLtNegOne κ (u k) (P k) (b k) := by
    refine hev_all.mono fun k ⟨hPk, hb₁k, hb₂k⟩ ↦ ?_
    rcases mem_refractingOvalLtNegOne_iff.mp (hz_mem k) with ⟨xk, hcapk, hzk⟩
    have hpos := ovalProfileLtNegOne_pos hκ hPk hb₁k hb₂k hcapk
    have hnorm : ‖z k‖ = ovalProfileLtNegOne κ (xk : EuclideanSpace ℝ (Fin n)) (P k) (b k) := by
      rw [hzk, norm_smul, norm_eq_of_mem_sphere xk, mul_one, Real.norm_of_nonneg hpos.le]
    have huk : u k = (xk : EuclideanSpace ℝ (Fin n)) := by
      dsimp [u]
      rw [hnorm, hzk, inv_smul_smul₀ hpos.ne']
    exact ⟨huk ▸ hcapk, huk ▸ hnorm⟩
  have hcap₀ : ovalCapThreshold κ P₀ b₀ * ‖P₀‖ ≤
      ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P₀⟫_ℝ :=
    le_of_tendsto_of_tendsto
      ((tendsto_ovalCapThreshold (by linarith) hP₀ hP hb).mul hP.norm)
      (hu_lim.inner hP) (hev_u.mono fun _ h ↦ h.1)
  have hprof_lim := tendsto_ovalProfileLtNegOne κ hu_lim hP hb
  have hz₀_norm_eq : ‖z₀‖ = ovalProfileLtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P₀ b₀ :=
    tendsto_nhds_unique hz.norm (hprof_lim.congr' (hev_u.mono fun _ h ↦ h.2.symm))
  have hz₀_eq : z₀ = ovalProfileLtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P₀ b₀ •
      (x₀ : EuclideanSpace ℝ (Fin n)) := by
    change z₀ = ovalProfileLtNegOne κ _ P₀ b₀ • (‖z₀‖⁻¹ • z₀)
    rw [← hz₀_norm_eq, smul_inv_smul₀ hz₀_pos.ne']
  have hz₀_oval : z₀ ∈ refractingOvalLtNegOne κ P₀ b₀ :=
    mem_refractingOvalLtNegOne_iff.mpr ⟨x₀, hcap₀, hz₀_eq⟩
  have hPz₀_ne : P₀ - z₀ ≠ 0 := by
    rw [hz₀_eq]
    exact (ovalProfileLtNegOne_cartesian hκ x₀.2 hP₀ hb₁ hb₂ hcap₀).2
  have hν₀_ne : ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀)) ≠ 0 :=
    unnormalized_normal_ne_zero (by rw [abs_of_neg (by linarith)]; linarith) hz₀_ne hPz₀_ne
  have hν_lim : Tendsto (fun k ↦ ‖z k‖⁻¹ • z k - κ • (‖P k - z k‖⁻¹ • (P k - z k))) l
      (𝓝 (‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀)))) :=
    hu_lim.sub ((tendsto_inv_norm_smul hPz₀_ne (hP.sub hz)).const_smul κ)
  exact ⟨hz₀_oval, hz₀_ne, hPz₀_ne, hν₀_ne, hν_lim, tendsto_inv_norm_smul hν₀_ne hν_lim⟩

/-- Convergence of refracting ovals $\mathcal{O}(P_k, b_k)$ and their normals for
$-1 < \kappa < 0$: if $P_k \to P_0$, $b_k \to b_0$ with $\kappa \|P_0\| < b_0 < \|P_0\|$, and
$z_k \in \mathcal{O}(P_k, b_k)$ converges to $z_0$, then $z_0 \in \mathcal{O}(P_0, b_0)$,
$z_0 \ne 0$, $P_0 - z_0 \ne 0$, and both the unnormalized normal and unit normal converge to those
at $(P_0, z_0)$. -/
theorem tendsto_refractingOvalGtNegOne_and_normal {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} {κ : ℝ} (hκ₁ : -1 < κ) (hκ₀ : κ < 0)
    {P z : α → EuclideanSpace ℝ (Fin n)} {P₀ z₀ : EuclideanSpace ℝ (Fin n)}
    {b : α → ℝ} {b₀ : ℝ}
    (hb₁ : κ * ‖P₀‖ < b₀) (hb₂ : b₀ < ‖P₀‖)
    (hP : Tendsto P l (𝓝 P₀)) (hb : Tendsto b l (𝓝 b₀))
    (hz_mem : ∀ k, z k ∈ refractingOvalGtNegOne κ (P k) (b k))
    (hz : Tendsto z l (𝓝 z₀)) :
    let ν := fun k ↦ ‖z k‖⁻¹ • z k - κ • (‖P k - z k‖⁻¹ • (P k - z k))
    let ν₀ := ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀))
    z₀ ∈ refractingOvalGtNegOne κ P₀ b₀ ∧
      z₀ ≠ 0 ∧ P₀ - z₀ ≠ 0 ∧ ν₀ ≠ 0 ∧
      Tendsto ν l (𝓝 ν₀) ∧
      Tendsto (fun k ↦ ‖ν k‖⁻¹ • ν k) l (𝓝 (‖ν₀‖⁻¹ • ν₀)) := by
  dsimp only
  have hev_b₁ : ∀ᶠ k in l, κ * ‖P k‖ < b k :=
    (tendsto_const_nhds.mul hP.norm).eventually_lt hb hb₁
  have hev_b₂ : ∀ᶠ k in l, b k < ‖P k‖ :=
    hb.eventually_lt hP.norm hb₂
  have hev_b := hev_b₁.and hev_b₂
  have hev_min : ∀ᶠ k in l, (b k - κ * ‖P k‖) / (1 - κ) ≤ ‖z k‖ := by
    refine hev_b.mono fun k ⟨hb₁k, hb₂k⟩ ↦ ?_
    rcases mem_refractingOvalGtNegOne_iff.mp (hz_mem k) with ⟨xk, -, hzk⟩
    have hpos := ovalProfileGtNegOne_pos hκ₁ hκ₀ hb₁k hb₂k xk.2
    have hmin := ovalProfileGtNegOne_ge_min hκ₁ hκ₀ hb₁k hb₂k xk.2
    have hnorm : ‖z k‖ = ovalProfileGtNegOne κ (xk : EuclideanSpace ℝ (Fin n)) (P k) (b k) := by
      rw [hzk, norm_smul, norm_eq_of_mem_sphere xk, mul_one, Real.norm_of_nonneg hpos.le]
    exact hnorm ▸ hmin
  have hmin_lim : Tendsto (fun k ↦ (b k - κ * ‖P k‖) / (1 - κ)) l
      (𝓝 ((b₀ - κ * ‖P₀‖) / (1 - κ))) :=
    (hb.sub (tendsto_const_nhds.mul hP.norm)).div_const (1 - κ)
  have hz₀_ge : (b₀ - κ * ‖P₀‖) / (1 - κ) ≤ ‖z₀‖ :=
    le_of_tendsto_of_tendsto hmin_lim hz.norm hev_min
  have hz₀_pos : 0 < ‖z₀‖ := (div_pos (by linarith) (by linarith)).trans_le hz₀_ge
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖z₀‖⁻¹ • z₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_pos.le),
        inv_mul_cancel₀ hz₀_pos.ne']⟩
  let u : α → EuclideanSpace ℝ (Fin n) := fun k ↦ ‖z k‖⁻¹ • z k
  have hu_lim : Tendsto u l (𝓝 (x₀ : EuclideanSpace ℝ (Fin n))) :=
    tendsto_inv_norm_smul hz₀_ne hz
  have hev_u : ∀ᶠ k in l,
      b k ≤ ⟪u k, P k⟫_ℝ ∧ ‖z k‖ = ovalProfileGtNegOne κ (u k) (P k) (b k) := by
    refine hev_b.mono fun k ⟨hb₁k, hb₂k⟩ ↦ ?_
    rcases mem_refractingOvalGtNegOne_iff.mp (hz_mem k) with ⟨xk, hcapk, hzk⟩
    have hpos := ovalProfileGtNegOne_pos hκ₁ hκ₀ hb₁k hb₂k xk.2
    have hnorm : ‖z k‖ = ovalProfileGtNegOne κ (xk : EuclideanSpace ℝ (Fin n)) (P k) (b k) := by
      rw [hzk, norm_smul, norm_eq_of_mem_sphere xk, mul_one, Real.norm_of_nonneg hpos.le]
    have huk : u k = (xk : EuclideanSpace ℝ (Fin n)) := by
      dsimp [u]
      rw [hnorm, hzk, inv_smul_smul₀ hpos.ne']
    exact ⟨huk ▸ hcapk, huk ▸ hnorm⟩
  have hcap₀ : b₀ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P₀⟫_ℝ :=
    le_of_tendsto_of_tendsto hb (hu_lim.inner hP) (hev_u.mono fun _ h ↦ h.1)
  have hprof_lim := tendsto_ovalProfileGtNegOne κ hu_lim hP hb
  have hz₀_norm_eq : ‖z₀‖ = ovalProfileGtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P₀ b₀ :=
    tendsto_nhds_unique hz.norm (hprof_lim.congr' (hev_u.mono fun _ h ↦ h.2.symm))
  have hz₀_eq : z₀ = ovalProfileGtNegOne κ (x₀ : EuclideanSpace ℝ (Fin n)) P₀ b₀ •
      (x₀ : EuclideanSpace ℝ (Fin n)) := by
    change z₀ = ovalProfileGtNegOne κ _ P₀ b₀ • (‖z₀‖⁻¹ • z₀)
    rw [← hz₀_norm_eq, smul_inv_smul₀ hz₀_pos.ne']
  have hz₀_oval : z₀ ∈ refractingOvalGtNegOne κ P₀ b₀ :=
    mem_refractingOvalGtNegOne_iff.mpr ⟨x₀, hcap₀, hz₀_eq⟩
  have hPz₀_ne : P₀ - z₀ ≠ 0 := by
    rw [hz₀_eq]
    exact (ovalProfileGtNegOne_snell_and_tangent_orthogonality hκ₁ hκ₀ hb₁ hb₂ x₀.2 hcap₀).1
  have hν₀_ne : ‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀)) ≠ 0 :=
    unnormalized_normal_ne_zero (by rw [abs_of_neg hκ₀]; linarith) hz₀_ne hPz₀_ne
  have hν_lim : Tendsto (fun k ↦ ‖z k‖⁻¹ • z k - κ • (‖P k - z k‖⁻¹ • (P k - z k))) l
      (𝓝 (‖z₀‖⁻¹ • z₀ - κ • (‖P₀ - z₀‖⁻¹ • (P₀ - z₀)))) :=
    hu_lim.sub ((tendsto_inv_norm_smul hPz₀_ne (hP.sub hz)).const_smul κ)
  exact ⟨hz₀_oval, hz₀_ne, hPz₀_ne, hν₀_ne, hν_lim, tendsto_inv_norm_smul hν₀_ne hν_lim⟩

/-! ### Section 2: Supporting-oval parameter bounds, compactness, and counterexample -/

private lemma one_sub_kappa_mul_r0_lt_neg_kappa_norm {n : ℕ} {κ τ r₀ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {P : EuclideanSpace ℝ (Fin n)}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D) (hP : P ∈ closure D) :
    κ * ‖P‖ + (1 - κ) * r₀ < 0 := by
  obtain ⟨hm₀_pos, -, hP_bounds⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  obtain ⟨hm₀_le, -, -, -⟩ := hP_bounds P hP
  rcases (admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ, -, -, -, -, -, -, hτ_pos, hτ_lt, -, -, hr₀_lt, -⟩
  have hκ_neg : κ < 0 := by linarith
  have h1mk : 0 < 1 - κ := by linarith
  have htk : τ * (-κ) < 1 - κ := by
    have h1 : 1 - κ⁻¹ = (1 - κ) / (-κ) := by field_simp [hκ_neg.ne]; ring
    exact (lt_div_iff₀ (by linarith)).mp (h1 ▸ hτ_lt)
  have hτ_lt_two : τ < 2 := by
    nlinarith [mul_inv_cancel₀ hκ_neg.ne, inv_lt_zero.mpr hκ_neg]
  have hfour : 4 < (1 + Real.sqrt 2) ^ 2 := by
    have hsqrt2 : 1 < Real.sqrt 2 := by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
    nlinarith
  have hden : 0 < (1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2 := by positivity
  have hfac_lt : (1 - κ) * (τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2)) < -κ := by
    rw [mul_div_assoc', div_lt_iff₀ hden]
    have h1 : (1 - κ) * (τ ^ 2 * κ ^ 2) = τ * (-κ) * (τ * (-κ) * (1 - κ)) := by ring
    have h2 : (-κ) * ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) =
        (1 + Real.sqrt 2) ^ 2 * (-κ) * ((1 - κ) * (1 - κ)) := by ring
    rw [h1, h2]
    have hlt1 : τ * (-κ) * (1 - κ) < (1 - κ) * (1 - κ) :=
      mul_lt_mul_of_pos_right htk h1mk
    have hlt2 : τ * (-κ) < (1 + Real.sqrt 2) ^ 2 * (-κ) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    exact mul_lt_mul'' hlt2 hlt1 (mul_nonneg hτ_pos.le (by linarith))
      (mul_nonneg (mul_nonneg hτ_pos.le (by linarith)) h1mk.le)
  have hr₀_mul : (1 - κ) * r₀ < (-κ) * sInf (norm '' closure D) := calc
    (1 - κ) * r₀
      < (1 - κ) *
          (τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2) * sInf (norm '' closure D)) :=
        mul_lt_mul_of_pos_left hr₀_lt h1mk
    _ = (1 - κ) * (τ ^ 2 * κ ^ 2 / ((1 + Real.sqrt 2) ^ 2 * (1 - κ) ^ 2)) *
          sInf (norm '' closure D) := by ring
    _ < (-κ) * sInf (norm '' closure D) := mul_lt_mul_of_pos_right hfac_lt hm₀_pos
  have hle_P : (-κ) * sInf (norm '' closure D) ≤ (-κ) * ‖P‖ :=
    mul_le_mul_of_nonneg_left hm₀_le (by linarith)
  linarith

/-- Sharp parameter bounds for an oval $\Gamma(P, b)$ supporting $\rho$ at $x_0 \in
\overline{\Omega}$ when $\kappa < -1$ and $0 < C_1 \le \rho(x_0) \le r_0$: the radicand
$\kappa^2 (\|P\|^2 - C_1^2) + C_1^2$ is strictly positive,
$|b| \le \sqrt{\kappa^2 (\|P\|^2 - C_1^2) + C_1^2} < -\kappa \|P\|$, and
$b \le \kappa \|P\| + (1 - \kappa) r_0 < 0 < \|P\|$. -/
theorem supportingOvalLtNegOne_bounds {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hx₀ : x₀ ∈ closure Ω) (hP : P ∈ closure D)
    (hC₁_pos : 0 < C₁) (hρ_lb : C₁ ≤ ρ x₀) (hρ_ub : ρ x₀ ≤ r₀)
    (hsupp : IsSupportingOvalLtNegOne κ Ω ρ x₀ P b) :
    0 < κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2 ∧
      |b| ≤ Real.sqrt (κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) ∧
      Real.sqrt (κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) < -κ * ‖P‖ ∧
      b ≤ κ * ‖P‖ + (1 - κ) * r₀ ∧
      κ * ‖P‖ + (1 - κ) * r₀ < 0 ∧
      0 < ‖P‖ := by
  obtain ⟨-, -, hP_bounds⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  obtain ⟨-, -, hP_ne, hr₀_lt_P⟩ := hP_bounds P hP
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
  rcases isSupportingOvalLtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, hcap, -, hx₀_eq⟩
  have hC₁_lt_P : C₁ < ‖P‖ := (hρ_lb.trans hρ_ub).trans_lt hr₀_lt_P
  have hrad_pos : 0 < κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2 := by
    have hdiff : 0 < ‖P‖ ^ 2 - C₁ ^ 2 :=
      sub_pos.mpr (pow_lt_pow_left₀ hC₁_lt_P hC₁_pos.le (by decide))
    positivity
  have hmax := (ovalProfileLtNegOne_le_max hκ (x₀ : EuclideanSpace ℝ (Fin n)) hP_ne hb₁ hb₂).1
  have hC₁_le_max : C₁ ≤ Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) / Real.sqrt (κ ^ 2 - 1) :=
    (hx₀_eq ▸ hρ_lb).trans hmax
  have hmul : C₁ * Real.sqrt (κ ^ 2 - 1) ≤ Real.sqrt (κ ^ 2 * ‖P‖ ^ 2 - b ^ 2) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hk2)).mp hC₁_le_max
  have hkb_nn : 0 ≤ κ ^ 2 * ‖P‖ ^ 2 - b ^ 2 := by
    have hlt := sq_lt_sq' (by linarith : -(-κ * ‖P‖) < b) (by nlinarith : b < -κ * ‖P‖)
    linarith [show (-κ * ‖P‖) ^ 2 = κ ^ 2 * ‖P‖ ^ 2 by ring]
  have hsq := pow_le_pow_left₀ (by positivity) hmul 2
  rw [mul_pow, Real.sq_sqrt hk2.le, Real.sq_sqrt hkb_nn] at hsq
  have hb_sq : b ^ 2 ≤ κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2 := by linarith
  have habs_b : |b| ≤ Real.sqrt (κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hb_sq
  have hsqrt_lt : Real.sqrt (κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) < -κ * ‖P‖ := by
    refine (Real.sqrt_lt' (mul_pos (by linarith) hP_pos)).mpr ?_
    have hid : (-κ * ‖P‖) ^ 2 - (κ ^ 2 * (‖P‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) =
        (κ ^ 2 - 1) * C₁ ^ 2 := by ring
    linarith [mul_pos hk2 (sq_pos_of_pos hC₁_pos)]
  have hcap_x₀ : ovalCapThreshold κ P b * ‖P‖ ≤ ⟪(x₀ : EuclideanSpace ℝ (Fin n)), P⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_right (hcap x₀ hx₀) hP_pos.le
    rwa [real_inner_smul_right, inv_mul_eq_div, div_mul_cancel₀ _ hP_pos.ne'] at hm
  have hmin := (ovalProfileLtNegOne_ge_min hκ x₀.2 hP_ne hb₁ hb₂ hcap_x₀).trans (hx₀_eq ▸ hρ_ub)
  have h1mk : 0 < 1 - κ := by linarith
  have hrew : (κ * ‖P‖ - b) / (κ - 1) = (b - κ * ‖P‖) / (1 - κ) := by
    field_simp [show κ - 1 ≠ 0 by linarith, h1mk.ne']; ring
  rw [hrew, div_le_iff₀ h1mk] at hmin
  exact ⟨hrad_pos, habs_b, hsqrt_lt, by linarith,
    one_sub_kappa_mul_r0_lt_neg_kappa_norm hadm hP, hP_pos⟩

/-- Compact subsequence extraction for supporting ovals in the case $\kappa < -1$: along any
sequence $(x_k, P_k, b_k)$ with $x_k \in \overline{\Omega}$, $P_k \in K$ ($K \subseteq
\overline{D}$ compact), $0 < C_1 \le \rho_k(x_k) \le r_0$, and $\Gamma(P_k, b_k)$ supporting
$\rho_k$ at $x_k$, $(b_k)$ is bounded and there is a strictly increasing subsequence $(P_{\varphi
j}, b_{\varphi j}) \to (P_0, b_0)$ with $P_0 \in K$ and $\kappa \|P_0\| < b_0 < \|P_0\|$. -/
theorem exists_subseq_supporting_oval_lt_neg_one {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : ℕ → EuclideanSpace ℝ (Fin n)} {b : ℕ → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hK : IsCompact K) (hK_sub : K ⊆ closure D)
    (hC₁_pos : 0 < C₁)
    (hx : ∀ k, x k ∈ closure Ω) (hP : ∀ k, P k ∈ K)
    (hρ_lb : ∀ k, C₁ ≤ ρ k (x k)) (hρ_ub : ∀ k, ρ k (x k) ≤ r₀)
    (hsupp : ∀ k, IsSupportingOvalLtNegOne κ Ω (ρ k) (x k) (P k) (b k)) :
    Bornology.IsBounded (Set.range b) ∧
      ∃ P₀ ∈ K, ∃ b₀ : ℝ, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
        Tendsto (P ∘ φ) atTop (𝓝 P₀) ∧
        Tendsto (b ∘ φ) atTop (𝓝 b₀) ∧
        κ * ‖P₀‖ < b₀ ∧ b₀ < ‖P₀‖ := by
  have hκ : κ < -1 := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.1
  obtain ⟨-, -, hP_all⟩ := sInf_norm_closure_pos_of_admissibleLtNegOne hadm
  set M := -κ * sSup (norm '' closure D)
  have hbk_abs : ∀ k, |b k| ≤ M := fun k ↦ by
    obtain ⟨-, habs, hlt, -, -, -⟩ := supportingOvalLtNegOne_bounds hadm (hx k) (hK_sub (hP k))
      hC₁_pos (hρ_lb k) (hρ_ub k) (hsupp k)
    have hle_sup := (hP_all (P k) (hK_sub (hP k))).2.1
    have hmul_le : -κ * ‖P k‖ ≤ M := mul_le_mul_of_nonneg_left hle_sup (by linarith)
    exact habs.trans (hlt.le.trans hmul_le)
  have hbdd : Bornology.IsBounded (Set.range b) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨k, rfl⟩; exact hbk_abs k⟩
  have hprod_comp : IsCompact (K ×ˢ Icc (-M) M) := hK.prod isCompact_Icc
  have hmem_prod : ∀ k, (P k, b k) ∈ K ×ˢ Icc (-M) M :=
    fun k ↦ ⟨hP k, abs_le.mp (hbk_abs k)⟩
  obtain ⟨⟨P₀, b₀⟩, ⟨hP₀_K, -⟩, φ, hφ_mono, hφ_lim⟩ :=
    hprod_comp.tendsto_subseq hmem_prod
  rw [nhds_prod_eq, tendsto_prod_iff'] at hφ_lim
  rcases hφ_lim with ⟨hP_lim, hb_lim⟩
  have habs_lim : |b₀| ≤ Real.sqrt (κ ^ 2 * (‖P₀‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) := by
    have hrad_lim : Tendsto
        (fun j ↦ Real.sqrt (κ ^ 2 * (‖P (φ j)‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2)) atTop
        (𝓝 (Real.sqrt (κ ^ 2 * (‖P₀‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2))) :=
      ((tendsto_const_nhds.mul ((hP_lim.norm.pow 2).sub tendsto_const_nhds)).add
        tendsto_const_nhds).sqrt
    refine le_of_tendsto_of_tendsto hb_lim.abs hrad_lim (Eventually.of_forall fun j ↦ ?_)
    exact (supportingOvalLtNegOne_bounds hadm (hx (φ j)) (hK_sub (hP (φ j))) hC₁_pos
      (hρ_lb (φ j)) (hρ_ub (φ j)) (hsupp (φ j))).2.1
  have hb₀_ub : b₀ ≤ κ * ‖P₀‖ + (1 - κ) * r₀ := by
    refine le_of_tendsto_of_tendsto hb_lim
      ((tendsto_const_nhds.mul hP_lim.norm).add tendsto_const_nhds)
      (Eventually.of_forall fun j ↦ ?_)
    exact (supportingOvalLtNegOne_bounds hadm (hx (φ j)) (hK_sub (hP (φ j))) hC₁_pos
      (hρ_lb (φ j)) (hρ_ub (φ j)) (hsupp (φ j))).2.2.2.1
  have hC₁_lt_P₀ : C₁ < ‖P₀‖ := by
    have hle_r₀ : C₁ ≤ r₀ := (hρ_lb 0).trans (hρ_ub 0)
    exact hle_r₀.trans_lt (hP_all P₀ (hK_sub hP₀_K)).2.2.2
  have hsqrt_lt : Real.sqrt (κ ^ 2 * (‖P₀‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) < -κ * ‖P₀‖ := by
    have hP₀_pos : 0 < ‖P₀‖ := hC₁_pos.trans hC₁_lt_P₀
    refine (Real.sqrt_lt' (mul_pos (by linarith) hP₀_pos)).mpr ?_
    have hk2 : 0 < κ ^ 2 - 1 := by nlinarith
    have hid : (-κ * ‖P₀‖) ^ 2 - (κ ^ 2 * (‖P₀‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) =
        (κ ^ 2 - 1) * C₁ ^ 2 := by ring
    linarith [mul_pos hk2 (sq_pos_of_pos hC₁_pos)]
  have hb₀_lt_zero := hb₀_ub.trans_lt (one_sub_kappa_mul_r0_lt_neg_kappa_norm hadm (hK_sub hP₀_K))
  have hP₀_pos : 0 < ‖P₀‖ := (hP_all P₀ (hK_sub hP₀_K)).2.2.2.trans_le'
    ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.2.2.2.2.2.1.le
  exact ⟨hbdd, P₀, hP₀_K, b₀, φ, hφ_mono, hP_lim, hb_lim,
    by linarith [(abs_le.mp habs_lim).1], hb₀_lt_zero.trans hP₀_pos⟩

/-- Supporting-oval parameter bounds and compact subsequence extraction for a sequence of
near-field refractors in the case $\kappa < -1$. -/
theorem supporting_oval_bounds_lt_neg_one {n : ℕ} {κ τ r₀ C₁ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : ℕ → EuclideanSpace ℝ (Fin n)} {b : ℕ → ℝ}
    (hadm : AdmissibleDomainsLtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorLtNegOne κ r₀ Ω D (ρ k))
    (hC₁_pos : 0 < C₁) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₁ ≤ ρ k x)
    (hx₀ : x₀ ∈ closure Ω) (hP : ∀ k, P k ∈ closure D)
    (hsupp : ∀ k, IsSupportingOvalLtNegOne κ Ω (ρ k) x₀ (P k) (b k)) :
    (∀ k, |b k| ≤ Real.sqrt (κ ^ 2 * (‖P k‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) ∧
        Real.sqrt (κ ^ 2 * (‖P k‖ ^ 2 - C₁ ^ 2) + C₁ ^ 2) < -κ * ‖P k‖ ∧
        b k ≤ κ * ‖P k‖ + (1 - κ) * r₀ ∧
        κ * ‖P k‖ + (1 - κ) * r₀ < 0 ∧
        0 < ‖P k‖) ∧
      Bornology.IsBounded (Set.range b) ∧
      ∃ P₀ ∈ closure D, ∃ b₀ : ℝ, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
        Tendsto (P ∘ φ) atTop (𝓝 P₀) ∧
        Tendsto (b ∘ φ) atTop (𝓝 b₀) ∧
        κ * ‖P₀‖ < b₀ ∧ b₀ < ‖P₀‖ := by
  have hpt : ∀ k, _ := fun k ↦
    (supportingOvalLtNegOne_bounds hadm hx₀ (hP k) hC₁_pos (hρ_lb k x₀ hx₀)
      (((isNearFieldRefractorLtNegOne_iff.mp (hρ k)).1 x₀ hx₀).2) (hsupp k)).2
  have hD_comp := ((admissibleDomainsLtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.1
  obtain ⟨hbdd, hex⟩ := exists_subseq_supporting_oval_lt_neg_one hadm hD_comp Subset.rfl hC₁_pos
    (fun _ ↦ hx₀) hP (fun k ↦ hρ_lb k x₀ hx₀)
    (fun k ↦ ((isNearFieldRefractorLtNegOne_iff.mp (hρ k)).1 x₀ hx₀).2) hsupp
  exact ⟨hpt, hbdd, hex⟩

/-- Concrete counterexample in $\mathbb{R}^2$ showing that under `AdmissibleDomainsLtNegOne`,
`IsNearFieldRefractorLtNegOne`, and $0 < C_1 \le \rho \le r_0$ on $\overline{\Omega}$, a
supporting oval $\Gamma(P, b)$ can satisfy $b < C_1 (1 - \kappa) + \kappa \|P\|$. -/
theorem counterexample_lem3_8_lt_neg_one :
    ∃ (τ r₀ C₁ b : ℝ) (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (P : EuclideanSpace ℝ (Fin 2))
      (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ),
      AdmissibleDomainsLtNegOne (-2) τ r₀ Ω {P} ∧
      IsNearFieldRefractorLtNegOne (-2) r₀ Ω {P} ρ ∧
      0 < C₁ ∧
      (∀ x ∈ closure Ω, C₁ ≤ ρ x ∧ ρ x ≤ r₀) ∧
      x₀ ∈ closure Ω ∧
      IsSupportingOvalLtNegOne (-2) Ω ρ x₀ P b ∧
      b < C₁ * (1 - (-2)) + (-2) * ‖P‖ := by
  let P : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hP_norm : ‖P‖ = 1 := by simp [P]
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_norm; norm_num at hP_norm
  let Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {x | (-39 / 100 : ℝ) < ⟪x.1, P⟫_ℝ} ∩ {x | ⟪x.1, P⟫_ℝ < (-38 / 100 : ℝ)}
  let x₀_vec : EuclideanSpace ℝ (Fin 2) :=
    (-5 / 13 : ℝ) • EuclideanSpace.single 0 1 + (12 / 13 : ℝ) • EuclideanSpace.single 1 1
  have hx₀_norm : ‖x₀_vec‖ = 1 := by
    have hsq : ‖x₀_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, x₀_vec]; norm_num
    nlinarith [norm_nonneg x₀_vec]
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨x₀_vec, mem_sphere_zero_iff_norm.mpr hx₀_norm⟩
  have hx₀_in : ⟪x₀.1, P⟫_ℝ = -5 / 13 := by
    change ⟪x₀_vec, P⟫_ℝ = -5 / 13; rw [PiLp.inner_apply]; simp [x₀_vec, P]
  have hx₀_mem : x₀ ∈ Ω := ⟨by simp [hx₀_in]; norm_num, by simp [hx₀_in]; norm_num⟩
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).inter
      (isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const)
  have hcl_sub : closure Ω ⊆
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        (-39 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ} ∩
      {x | ⟪x.1, P⟫_ℝ ≤ (-38 / 100 : ℝ)} :=
    closure_minimal
      (fun x hx ↦ ⟨Set.mem_ofPred.mpr (le_of_lt (show (-39 / 100 : ℝ) < ⟪x.1, P⟫_ℝ from hx.1)),
        Set.mem_ofPred.mpr (le_of_lt (show ⟪x.1, P⟫_ℝ < (-38 / 100 : ℝ) from hx.2))⟩)
      ((isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)).inter
        (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const))
  have hfront_zero :
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere (frontier Ω) = 0 := by
    refine measure_mono_null (fun x ⟨hx_cl, hx_nint⟩ ↦ ?_)
      (toSphere_mem_finite_inner_eq_zero (by decide) hP_ne
        (F := {-39 / 100, -38 / 100}) (by simp))
    rw [hΩ_open.interior_eq] at hx_nint
    obtain ⟨h1, h2⟩ := hcl_sub hx_cl
    rcases eq_or_lt_of_le (show (-39 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ from h1) with heq1 | hlt1
    · exact Or.inl heq1.symm
    · rcases eq_or_lt_of_le (show ⟪x.1, P⟫_ℝ ≤ (-38 / 100 : ℝ) from h2) with heq2 | hlt2
      · exact Or.inr heq2
      · exact False.elim (hx_nint ⟨hlt1, hlt2⟩)
  let b : ℝ := -2 + (10 : ℝ)⁻¹ ^ 7
  let C₁ : ℝ := 3 * (10 : ℝ)⁻¹ ^ 7
  let r₀ : ℝ := 1 / 1400
  let ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun x ↦ ovalProfileLtNegOne (-2) x.1 P b
  have hcl_P : closure ({P} : Set (EuclideanSpace ℝ (Fin 2))) = {P} :=
    isClosed_singleton.closure_eq
  have hb₁ : (-2 : ℝ) * ‖P‖ < b := by rw [hP_norm]; dsimp [b]; norm_num
  have hb₂ : b < ‖P‖ := by rw [hP_norm]; dsimp [b]; norm_num
  have hcap_cl : ∀ x ∈ closure Ω,
      ovalCapThreshold (-2) P b ≤ ⟪x.1, ‖P‖⁻¹ • P⟫_ℝ := fun x hx ↦ by
    have hge : (-39 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ := (hcl_sub hx).1
    rw [hP_norm, inv_one, one_smul, ovalCapThreshold_def, hP_norm]
    have hsqrt_le :
        Real.sqrt (((-2 : ℝ) ^ 2 - 1) * ((-2 : ℝ) ^ 2 * 1 ^ 2 - b ^ 2)) ≤ 4 / 1000 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 / 1000 by norm_num)]
      exact Real.sqrt_le_sqrt (by dsimp [b]; norm_num)
    dsimp [b] at hsqrt_le ⊢
    linarith
  have hρ_bounds : ∀ x ∈ closure Ω, C₁ ≤ ρ x ∧ ρ x ≤ r₀ := fun x hx ↦ by
    have hge : (-39 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ := (hcl_sub hx).1
    have hle : ⟪x.1, P⟫_ℝ ≤ (-38 / 100 : ℝ) := (hcl_sub hx).2
    dsimp [ρ]
    rw [ovalProfileLtNegOne_def, hP_norm]
    set A := (-2 : ℝ) ^ 2 * ⟪x.1, P⟫_ℝ - b
    set C := ((-2 : ℝ) ^ 2 - 1) * ((-2 : ℝ) ^ 2 * 1 ^ 2 - b ^ 2)
    have hA_lo : 44 / 100 - (10 : ℝ)⁻¹ ^ 7 ≤ A := by dsimp [A, b]; linarith
    have hA_hi : A ≤ 48 / 100 - (10 : ℝ)⁻¹ ^ 7 := by dsimp [A, b]; linarith
    have hC_val : C = 3 * (10 : ℝ)⁻¹ ^ 7 * (4 - (10 : ℝ)⁻¹ ^ 7) := by dsimp [C, b]; ring
    have hrad_nn : 0 ≤ A ^ 2 - C := by dsimp [C, b] at hC_val ⊢; nlinarith
    have hden3 : (-2 : ℝ) ^ 2 - 1 = 3 := by norm_num
    rw [hden3]
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      have hle_sqrt : Real.sqrt (A ^ 2 - C) ≤ A - 3 * C₁ := by
        refine (Real.sqrt_le_left (by dsimp [C₁]; linarith)).mpr ?_
        dsimp [C₁]; nlinarith [hC_val, hA_hi]
      linarith
    · rw [div_le_iff₀ (by norm_num)]
      have hge_sqrt : A - 3 * r₀ ≤ Real.sqrt (A ^ 2 - C) := by
        rw [← Real.sqrt_sq (show 0 ≤ A - 3 * r₀ by dsimp [r₀]; linarith)]
        refine Real.sqrt_le_sqrt ?_
        dsimp [r₀]; nlinarith [hC_val, hA_lo]
      linarith
  have hsupp_all : ∀ y ∈ closure Ω, IsSupportingOvalLtNegOne (-2) Ω ρ y P b := fun y _ ↦
    isSupportingOvalLtNegOne_iff.mpr ⟨hb₁, hb₂, hcap_cl, fun _ _ ↦ le_rfl, rfl⟩
  refine ⟨1 / 10, r₀, C₁, b, Ω, P, x₀, ρ, ?_, ?_, by dsimp [C₁]; norm_num, hρ_bounds,
    subset_closure hx₀_mem, hsupp_all x₀ (subset_closure hx₀_mem), ?_⟩
  · rw [admissibleDomainsLtNegOne_def, hcl_P]
    refine ⟨by decide, by norm_num, hΩ_open, ⟨x₀, hx₀_mem⟩, hfront_zero, isCompact_singleton,
      singleton_nonempty P, by simp [hP_ne.symm], by norm_num, by norm_num, ?_,
      by dsimp [r₀]; norm_num, ?_, ?_⟩
    · intro x hx Q hQ
      have hge : (-39 / 100 : ℝ) ≤ ⟪x.1, P⟫_ℝ := (hcl_sub hx).1
      rw [mem_singleton_iff] at hQ; subst hQ
      rw [hP_norm, inv_one, one_smul]
      linarith
    · rw [Set.image_singleton, csInf_singleton, hP_norm, mul_one]
      have hsqrt2_lt : Real.sqrt 2 < 71 / 50 := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 71 / 50 by norm_num)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hden_pos : 0 < (1 + Real.sqrt 2) ^ 2 * (1 - (-2 : ℝ)) ^ 2 := by positivity
      rw [lt_div_iff₀ hden_pos]
      dsimp [r₀]; nlinarith [Real.sqrt_nonneg 2]
    · rw [isRayTargetUnique_def, hcl_P]
      intro _ _ _ _ _ h₁ _ h₂
      exact (mem_singleton_iff.mp h₁.1).trans (mem_singleton_iff.mp h₂.1).symm
  · rw [isNearFieldRefractorLtNegOne_iff, hcl_P]
    exact ⟨fun x hx ↦ ⟨(by dsimp [C₁]; norm_num : (0 : ℝ) < C₁).trans_le (hρ_bounds x hx).1,
      (hρ_bounds x hx).2⟩, fun y hy ↦ ⟨P, mem_singleton P, b, hsupp_all y hy⟩⟩
  · rw [hP_norm]; dsimp [b, C₁]; norm_num

/-- Sharp parameter bounds for an oval $\mathcal{O}(P, b)$ supporting $\rho$ at $x_0 \in
\overline{\Omega}$ when $-1 < \kappa < 0$ and $0 < C_2 \le \rho(x_0) \le r_0$:
$C_2 (1 + \kappa) + \kappa \|P\| \le b \le \kappa \|P\| + (1 - \kappa) r_0 < \|P\|$. -/
theorem supportingOvalGtNegOne_bounds {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hP : P ∈ closure D) (hC₂_pos : 0 < C₂) (hρ_lb : C₂ ≤ ρ x₀) (hρ_ub : ρ x₀ ≤ r₀)
    (hsupp : IsSupportingOvalGtNegOne κ Ω ρ x₀ P b) :
    κ * ‖P‖ < C₂ * (1 + κ) + κ * ‖P‖ ∧
      C₂ * (1 + κ) + κ * ‖P‖ ≤ b ∧
      b ≤ κ * ‖P‖ + (1 - κ) * r₀ ∧
      κ * ‖P‖ + (1 - κ) * r₀ < ‖P‖ := by
  obtain ⟨hdist_pos, -, hP_bounds⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  obtain ⟨hd_le, -, -, -⟩ := hP_bounds P hP
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ₁, hκ₀, -, _, -, _, _, -, hτ₀, hτ₁, -, _, hr₀_lt, -⟩
  rcases isSupportingOvalGtNegOne_iff.mp hsupp with ⟨hb₁, hb₂, -, hx₀_eq⟩
  have h1pk : 0 < 1 + κ := by linarith
  have hmax := (hx₀_eq ▸ hρ_lb).trans (ovalProfileGtNegOne_le_max hκ₁ hκ₀ hb₁ hb₂ x₀.2)
  rw [le_div_iff₀ h1pk] at hmax
  have hb_ub := (lt_inner_of_isSupportingOvalGtNegOne hadm hP hρ_ub hsupp).1
  have hr₀_tau : (1 - κ) * r₀ < τ * ‖P‖ := by
    have h1 : r₀ < τ / (1 - κ) * ‖P‖ :=
      hr₀_lt.trans_le (mul_le_mul_of_nonneg_left hd_le (div_nonneg hτ₀.le (by linarith)))
    have h2 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < 1 - κ)
    rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : 1 - κ ≠ 0)] at h2
  have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hdist_pos hd_le
  exact ⟨by linarith [mul_pos hC₂_pos h1pk], by linarith, hb_ub, by nlinarith⟩

/-- Compact subsequence extraction for supporting ovals in the case $-1 < \kappa < 0$. -/
theorem exists_subseq_supporting_oval_gt_neg_one {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : ℕ → EuclideanSpace ℝ (Fin n)} {b : ℕ → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hK : IsCompact K) (hK_sub : K ⊆ closure D)
    (hC₂_pos : 0 < C₂) (hP : ∀ k, P k ∈ K)
    (hρ_lb : ∀ k, C₂ ≤ ρ k (x k)) (hρ_ub : ∀ k, ρ k (x k) ≤ r₀)
    (hsupp : ∀ k, IsSupportingOvalGtNegOne κ Ω (ρ k) (x k) (P k) (b k)) :
    Bornology.IsBounded (Set.range b) ∧
      ∃ P₀ ∈ K, ∃ b₀ : ℝ, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
        Tendsto (P ∘ φ) atTop (𝓝 P₀) ∧
        Tendsto (b ∘ φ) atTop (𝓝 b₀) ∧
        κ * ‖P₀‖ < b₀ ∧ b₀ < ‖P₀‖ := by
  obtain ⟨hdist_pos, -, hP_all⟩ := infDist_zero_closure_pos_of_admissibleGtNegOne hadm
  rcases (admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm with
    ⟨-, hκ₁, hκ₀, -, _, -, _, _, -, hτ₀, hτ₁, -, _, hr₀_lt, -⟩
  set M := sSup (norm '' closure D)
  have hbk_abs : ∀ k, |b k| ≤ M := fun k ↦ by
    rcases isSupportingOvalGtNegOne_iff.mp (hsupp k) with ⟨hb₁, hb₂, -, -⟩
    have hle_M := (hP_all (P k) (hK_sub (hP k))).2.1
    exact abs_le.mpr ⟨by nlinarith [norm_nonneg (P k)], hb₂.le.trans hle_M⟩
  have hbdd : Bornology.IsBounded (Set.range b) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨k, rfl⟩; exact hbk_abs k⟩
  have hprod_comp : IsCompact (K ×ˢ Icc (-M) M) := hK.prod isCompact_Icc
  have hmem_prod : ∀ k, (P k, b k) ∈ K ×ˢ Icc (-M) M :=
    fun k ↦ ⟨hP k, abs_le.mp (hbk_abs k)⟩
  obtain ⟨⟨P₀, b₀⟩, ⟨hP₀_K, -⟩, φ, hφ_mono, hφ_lim⟩ :=
    hprod_comp.tendsto_subseq hmem_prod
  rw [nhds_prod_eq, tendsto_prod_iff'] at hφ_lim
  rcases hφ_lim with ⟨hP_lim, hb_lim⟩
  have hb₀_lb : C₂ * (1 + κ) + κ * ‖P₀‖ ≤ b₀ := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hP_lim.norm)) hb_lim
      (Eventually.of_forall fun j ↦ ?_)
    exact (supportingOvalGtNegOne_bounds hadm (hK_sub (hP (φ j))) hC₂_pos
      (hρ_lb (φ j)) (hρ_ub (φ j)) (hsupp (φ j))).2.1
  have hb₀_ub : b₀ ≤ κ * ‖P₀‖ + (1 - κ) * r₀ := by
    refine le_of_tendsto_of_tendsto hb_lim
      ((tendsto_const_nhds.mul hP_lim.norm).add tendsto_const_nhds)
      (Eventually.of_forall fun j ↦ ?_)
    exact (supportingOvalGtNegOne_bounds hadm (hK_sub (hP (φ j))) hC₂_pos
      (hρ_lb (φ j)) (hρ_ub (φ j)) (hsupp (φ j))).2.2.1
  obtain ⟨hd_le, -, -, -⟩ := hP_all P₀ (hK_sub hP₀_K)
  have hP₀_pos : 0 < ‖P₀‖ := lt_of_lt_of_le hdist_pos hd_le
  have hr₀_tau : (1 - κ) * r₀ < τ * ‖P₀‖ := by
    have h1 : r₀ < τ / (1 - κ) * ‖P₀‖ :=
      hr₀_lt.trans_le (mul_le_mul_of_nonneg_left hd_le (div_nonneg hτ₀.le (by linarith)))
    have h2 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < 1 - κ)
    rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith : 1 - κ ≠ 0)] at h2
  exact ⟨hbdd, P₀, hP₀_K, b₀, φ, hφ_mono, hP_lim, hb_lim,
    by linarith [mul_pos hC₂_pos (show 0 < 1 + κ by linarith)], by nlinarith⟩

/-- Supporting-oval parameter bounds (`(3.7)`) and compact subsequence extraction for a
sequence of near-field refractors in the case $-1 < \kappa < 0$. -/
theorem supporting_oval_bounds_gt_neg_one {n : ℕ} {κ τ r₀ C₂ : ℝ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : ℕ → EuclideanSpace ℝ (Fin n)} {b : ℕ → ℝ}
    (hadm : AdmissibleDomainsGtNegOne κ τ r₀ Ω D)
    (hρ : ∀ k, IsNearFieldRefractorGtNegOne κ r₀ Ω D (ρ k))
    (hC₂_pos : 0 < C₂) (hρ_lb : ∀ k, ∀ x ∈ closure Ω, C₂ ≤ ρ k x)
    (hx₀ : x₀ ∈ closure Ω) (hP : ∀ k, P k ∈ closure D)
    (hsupp : ∀ k, IsSupportingOvalGtNegOne κ Ω (ρ k) x₀ (P k) (b k)) :
    (∀ k, C₂ * (1 + κ) + κ * ‖P k‖ ≤ b k ∧
        b k ≤ κ * ‖P k‖ + (1 - κ) * r₀ ∧
        κ * ‖P k‖ + (1 - κ) * r₀ < ‖P k‖) ∧
      Bornology.IsBounded (Set.range b) ∧
      ∃ P₀ ∈ closure D, ∃ b₀ : ℝ, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧
        Tendsto (P ∘ φ) atTop (𝓝 P₀) ∧
        Tendsto (b ∘ φ) atTop (𝓝 b₀) ∧
        κ * ‖P₀‖ < b₀ ∧ b₀ < ‖P₀‖ := by
  have hpt : ∀ k, _ := fun k ↦
    (supportingOvalGtNegOne_bounds hadm (hP k) hC₂_pos (hρ_lb k x₀ hx₀)
      (((isNearFieldRefractorGtNegOne_iff.mp (hρ k)).1 x₀ hx₀).2) (hsupp k)).2
  have hD_comp := ((admissibleDomainsGtNegOne_def κ τ r₀ Ω D).mp hadm).2.2.2.2.2.2.1
  obtain ⟨hbdd, hex⟩ := exists_subseq_supporting_oval_gt_neg_one hadm hD_comp Subset.rfl hC₂_pos
    hP (fun k ↦ hρ_lb k x₀ hx₀)
    (fun k ↦ ((isNearFieldRefractorGtNegOne_iff.mp (hρ k)).1 x₀ hx₀).2) hsupp
  exact ⟨hpt, hbdd, hex⟩

/-- Filter limit stability of `IsSupportingOvalLtNegOne` when $(x_k, P_k, b_k) \to (x_0, P_0, b_0)$
with $\kappa \|P_0\| < b_0 < \|P_0\|$, $\rho_k \to \rho_0$ pointwise on $\overline{\Omega}$, and
$\rho_k(x_k) \to \rho_0(x_0)$. -/
theorem isSupportingOvalLtNegOne_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} {κ : ℝ} (hκ : κ < -1)
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : α → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : α → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : α → EuclideanSpace ℝ (Fin n)} {P₀ : EuclideanSpace ℝ (Fin n)}
    {b : α → ℝ} {b₀ : ℝ}
    (hb₁ : κ * ‖P₀‖ < b₀) (hb₂ : b₀ < ‖P₀‖)
    (hx : Tendsto x l (𝓝 x₀)) (hP : Tendsto P l (𝓝 P₀)) (hb : Tendsto b l (𝓝 b₀))
    (hρ_pt : ∀ y ∈ closure Ω, Tendsto (fun k ↦ ρ k y) l (𝓝 (ρ₀ y)))
    (hρ_x : Tendsto (fun k ↦ ρ k (x k)) l (𝓝 (ρ₀ x₀)))
    (hsupp : ∀ k, IsSupportingOvalLtNegOne κ Ω (ρ k) (x k) (P k) (b k)) :
    IsSupportingOvalLtNegOne κ Ω ρ₀ x₀ P₀ b₀ := by
  have hP₀_pos : 0 < ‖P₀‖ := by nlinarith
  have hP₀ : P₀ ≠ 0 := norm_pos_iff.mp hP₀_pos
  rw [isSupportingOvalLtNegOne_iff]
  refine ⟨hb₁, hb₂, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto (tendsto_ovalCapThreshold (by linarith) hP₀ hP hb)
      (tendsto_const_nhds.inner (tendsto_inv_norm_smul hP₀ hP))
      (Eventually.of_forall fun k ↦ (isSupportingOvalLtNegOne_iff.mp (hsupp k)).2.2.1 y hy)
  · refine le_of_tendsto_of_tendsto (tendsto_ovalProfileLtNegOne κ tendsto_const_nhds hP hb)
      (hρ_pt y hy)
      (Eventually.of_forall fun k ↦ (isSupportingOvalLtNegOne_iff.mp (hsupp k)).2.2.2.1 y hy)
  · refine tendsto_nhds_unique hρ_x ?_
    exact (tendsto_ovalProfileLtNegOne κ (continuous_subtype_val.tendsto x₀ |>.comp hx) hP
      hb).congr (fun k ↦ ((isSupportingOvalLtNegOne_iff.mp (hsupp k)).2.2.2.2).symm)

/-- Filter limit stability of `IsSupportingOvalGtNegOne` when $(x_k, P_k, b_k) \to (x_0, P_0, b_0)$
with $\kappa \|P_0\| < b_0 < \|P_0\|$, $\rho_k \to \rho_0$ pointwise on $\overline{\Omega}$, and
$\rho_k(x_k) \to \rho_0(x_0)$. -/
theorem isSupportingOvalGtNegOne_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {n : ℕ} (κ : ℝ)
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : α → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : α → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : α → EuclideanSpace ℝ (Fin n)} {P₀ : EuclideanSpace ℝ (Fin n)}
    {b : α → ℝ} {b₀ : ℝ}
    (hb₁ : κ * ‖P₀‖ < b₀) (hb₂ : b₀ < ‖P₀‖)
    (hx : Tendsto x l (𝓝 x₀)) (hP : Tendsto P l (𝓝 P₀)) (hb : Tendsto b l (𝓝 b₀))
    (hρ_pt : ∀ y ∈ closure Ω, Tendsto (fun k ↦ ρ k y) l (𝓝 (ρ₀ y)))
    (hρ_x : Tendsto (fun k ↦ ρ k (x k)) l (𝓝 (ρ₀ x₀)))
    (hsupp : ∀ k, IsSupportingOvalGtNegOne κ Ω (ρ k) (x k) (P k) (b k)) :
    IsSupportingOvalGtNegOne κ Ω ρ₀ x₀ P₀ b₀ := by
  rw [isSupportingOvalGtNegOne_iff]
  refine ⟨hb₁, hb₂, fun y hy ↦ ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto (hρ_pt y hy)
      (tendsto_ovalProfileGtNegOne κ tendsto_const_nhds hP hb)
      (Eventually.of_forall fun k ↦ (isSupportingOvalGtNegOne_iff.mp (hsupp k)).2.2.1 y hy)
  · refine tendsto_nhds_unique hρ_x ?_
    exact (tendsto_ovalProfileGtNegOne κ (continuous_subtype_val.tendsto x₀ |>.comp hx) hP
      hb).congr (fun k ↦ ((isSupportingOvalGtNegOne_iff.mp (hsupp k)).2.2.2).symm)

end

end Papers.arxiv_2603_10483
