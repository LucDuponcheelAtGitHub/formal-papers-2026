/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frida Fejne, "On an evolutionary equation
   involving the nonlocal infinity Laplacian", arXiv:2609.11311,
   https://arxiv.org/abs/2609.11311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11311.Defs
public import Papers.arxiv_2609_11311.ViscosityOperators
public import Papers.arxiv_2609_11311.ComparisonPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Semicontinuous Envelopes of Suprema and Infima of Viscosity Sub- and Supersolutions

Formalization of Appendix Lemma A.2 and Lemma 3.1
of Fejne (`arXiv:2609.11311`), showing that the upper
semicontinuous envelope $u^*$ of a pointwise supremum of viscosity subsolutions is a viscosity
subsolution, and dually that $v_*$ for an infimum of viscosity supersolutions is a viscosity
supersolution.

## Main declarations

* `pointwiseSupFun`, `pointwiseInfFun`: pointwise supremum and infimum of a family of functions.
* `exists_strict_max_seq`: Appendix Lemma A.2.
* `isViscositySubsol_uscEnv_sSup`, `isViscositySupersol_lscEnv_sInf`: Lemma 3.1.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace Papers.arxiv_2609_11311

section PointwiseSupInf

variable {n : ℕ}

/-- Pointwise supremum $u(x, t) = \sup_{w \in \mathcal{A}} w(x, t)$ (Eq. (3.1)). -/
@[expose, nolint defsWithUnderscore]
def pointwiseSupFun (A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  sSup {val : ℝ | ∃ w ∈ A, w p = val}

/-- Pointwise infimum $v(x, t) = \inf_{w \in \mathcal{A}} w(x, t)$ (Eq. (3.1)). -/
@[expose, nolint defsWithUnderscore]
def pointwiseInfFun (A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : ℝ :=
  sInf {val : ℝ | ∃ w ∈ A, w p = val}

theorem pointwiseSupFun_def (A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    pointwiseSupFun A p = sSup {val : ℝ | ∃ w ∈ A, w p = val} := rfl

theorem pointwiseInfFun_def (A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    pointwiseInfFun A p = sInf {val : ℝ | ∃ w ∈ A, w p = val} := rfl

/-- Boundedness of the image set $\{w(p) \mid w \in \mathcal{A}\}$ from a uniform bound on
$s$. -/
theorem bddAbove_eval_set {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)}
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {M : ℝ}
    (hbdd : ∀ w ∈ A, ∀ p ∈ s, |w p| ≤ M) {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ s) :
    BddAbove {val : ℝ | ∃ w ∈ A, w p = val} :=
  ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.1 (hbdd w hw p hp)).2⟩

/-- Lower boundedness of $\{w(p) \mid w \in \mathcal{A}\}$ from a uniform bound on $s$. -/
theorem bddBelow_eval_set {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)}
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {M : ℝ}
    (hbdd : ∀ w ∈ A, ∀ p ∈ s, |w p| ≤ M) {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ s) :
    BddBelow {val : ℝ | ∃ w ∈ A, w p = val} :=
  ⟨-M, by rintro _ ⟨w, hw, rfl⟩; exact (abs_le.1 (hbdd w hw p hp)).1⟩

/-- Every $w \in \mathcal{A}$ satisfies $w(p) \le \sup_{v \in \mathcal{A}} v(p)$ when uniformly
bounded on $s$. -/
theorem le_pointwiseSupFun {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)}
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {M : ℝ}
    (hbdd : ∀ w ∈ A, ∀ p ∈ s, |w p| ≤ M) {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hw : w ∈ A)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ s) :
    w p ≤ pointwiseSupFun A p :=
  le_csSup (bddAbove_eval_set hbdd hp) ⟨w, hw, rfl⟩

/-- Upper bound for `pointwiseSupFun` from a pointwise upper bound on $\mathcal{A}$. -/
theorem pointwiseSupFun_le {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)} (hA : A.Nonempty)
    {b : ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ} (hb : ∀ w ∈ A, w p ≤ b) :
    pointwiseSupFun A p ≤ b := by
  obtain ⟨w₀, hw₀⟩ := hA
  refine csSup_le ⟨w₀ p, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hb w hw

/-- Uniform bound on `pointwiseSupFun` inherited from a uniform bound on $\mathcal{A}$. -/
theorem abs_pointwiseSupFun_le {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)} (hA : A.Nonempty)
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {M : ℝ}
    (hbdd : ∀ w ∈ A, ∀ p ∈ s, |w p| ≤ M) {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ s) :
    |pointwiseSupFun A p| ≤ M := by
  obtain ⟨w₀, hw₀⟩ := hA
  refine abs_le.2 ⟨((abs_le.1 (hbdd w₀ hw₀ p hp)).1).trans (le_pointwiseSupFun hbdd hw₀ hp), ?_⟩
  exact pointwiseSupFun_le ⟨w₀, hw₀⟩ fun w hw ↦ (abs_le.1 (hbdd w hw p hp)).2

/-- Every $w \in \mathcal{A}$ satisfies $\inf_{v \in \mathcal{A}} v(p) \le w(p)$ when uniformly
bounded on $s$. -/
theorem pointwiseInfFun_le {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)}
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {M : ℝ}
    (hbdd : ∀ w ∈ A, ∀ p ∈ s, |w p| ≤ M) {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hw : w ∈ A)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ s) :
    pointwiseInfFun A p ≤ w p :=
  csInf_le (bddBelow_eval_set hbdd hp) ⟨w, hw, rfl⟩

/-- Lower bound for `pointwiseInfFun` from a pointwise lower bound on $\mathcal{A}$. -/
theorem le_pointwiseInfFun {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)} (hA : A.Nonempty)
    {b : ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ} (hb : ∀ w ∈ A, b ≤ w p) :
    b ≤ pointwiseInfFun A p := by
  obtain ⟨w₀, hw₀⟩ := hA
  refine le_csInf ⟨w₀ p, w₀, hw₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hb w hw

/-- Uniform bound on `pointwiseInfFun` inherited from a uniform bound on $\mathcal{A}$. -/
theorem abs_pointwiseInfFun_le {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)} (hA : A.Nonempty)
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {M : ℝ}
    (hbdd : ∀ w ∈ A, ∀ p ∈ s, |w p| ≤ M) {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ s) :
    |pointwiseInfFun A p| ≤ M := by
  obtain ⟨w₀, hw₀⟩ := hA
  refine abs_le.2 ⟨le_pointwiseInfFun ⟨w₀, hw₀⟩ fun w hw ↦ (abs_le.1 (hbdd w hw p hp)).1, ?_⟩
  exact (pointwiseInfFun_le hbdd hw₀ hp).trans (abs_le.1 (hbdd w₀ hw₀ p hp)).2

/-- Negation duality between `pointwiseSupFun` and `pointwiseInfFun`. -/
theorem pointwiseSupFun_neg_image (A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    pointwiseSupFun ((fun w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ ↦ -w) '' A) p =
      -pointwiseInfFun A p := by
  rw [pointwiseSupFun_def, pointwiseInfFun_def, ← Real.sSup_neg]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and, Pi.neg_apply, Set.mem_neg]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by ring⟩
  · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by linarith⟩

/-- Negation duality between `uscEnv` and `lscEnv`. -/
theorem uscEnv_neg (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    uscEnv Ω (-f) p = -lscEnv Ω f p := by
  rw [uscEnv_def, lscEnv_def, PDE.uscEnvelopeOn_def, PDE.lscEnvelopeOn_def,
    Filter.limsup_eq, Filter.liminf_eq]
  have h := Real.sInf_neg {a : ℝ | ∀ᶠ q in 𝓝[parabolicDomain Ω] p, a ≤ f q}
  rw [← h]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_neg, Pi.neg_apply, neg_le]

end PointwiseSupInf

section StrictMaxAndStability

variable {n : ℕ}

private lemma uscEnv_eq_uscEnvelopeOn_inter_open
    {Ω B : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hB : IsOpen B)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ B) :
    uscEnv Ω u p = PDE.uscEnvelopeOn (parabolicDomain Ω ∩ B) u p := by
  rw [uscEnv_def, PDE.uscEnvelopeOn_def,
    ← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hB.mem_nhds hp)),
    Set.inter_comm B (parabolicDomain Ω), ← PDE.uscEnvelopeOn_def]

/-- Appendix Lemma A.2: If $\varphi \in C^1(N \times I)$ touches
$u^* = \mathrm{uscEnv}_\Omega (\sup_{v \in \mathcal{A}} v)$ strictly from above at
$(x_0, t_0) \in N \times I \subseteq \Omega$ and $\mathcal{A}$ is uniformly bounded on compact
subsets of $N \times I$, then there exist a cylinder $Q_r(x_0, t_0) \subset\subset N \times I$, a
sequence $(x_k, t_k) \in Q_r(x_0, t_0)$ converging to $(x_0, t_0)$, and functions
$u_k \in \mathcal{A}$ attaining $\sup_{Q_r} (u_k - \varphi)$ at $(x_k, t_k)$ with
$u_k(x_k, t_k) \to u^*(x_0, t_0)$. -/
theorem exists_strict_max_seq
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)} (hA : A.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (_hΩ : (x₀, t₀) ∈ Ω)
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) (hxI : (x₀, t₀) ∈ N ×ˢ I) (hsubΩ : N ×ˢ I ⊆ Ω)
    (hbddA : ∀ K : Set (EuclideanSpace ℝ (Fin n) × ℝ),
      IsCompact K → K ⊆ N ×ˢ I → ∃ M : ℝ, ∀ v ∈ A, ∀ p ∈ K, |v p| ≤ M)
    (huscA : ∀ v ∈ A, UpperSemicontinuousOn v Ω)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I))
    (heq : φ (x₀, t₀) = uscEnv Ω (pointwiseSupFun A) (x₀, t₀))
    (hstrict : ∀ p ∈ N ×ˢ I, p ≠ (x₀, t₀) →
      uscEnv Ω (pointwiseSupFun A) p < φ p) :
    ∃ r > 0, closure (nbhdCyl x₀ t₀ r) ⊆ N ×ˢ I ∧
      ∃ (xk : ℕ → EuclideanSpace ℝ (Fin n)) (tk : ℕ → ℝ)
        (uk : ℕ → (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)),
        (∀ k, (xk k, tk k) ∈ nbhdCyl x₀ t₀ r) ∧
        Tendsto xk atTop (𝓝 x₀) ∧
        Tendsto tk atTop (𝓝 t₀) ∧
        (∀ k, uk k ∈ A) ∧
        (∀ k, ∀ p ∈ nbhdCyl x₀ t₀ r,
          uk k p - φ p ≤ uk k (xk k, tk k) - φ (xk k, tk k)) ∧
        Tendsto (fun k ↦ uk k (xk k, tk k)) atTop
          (𝓝 (uscEnv Ω (pointwiseSupFun A) (x₀, t₀))) := by
  let u := pointwiseSupFun A
  let uStar := uscEnv Ω u
  obtain ⟨r₁, hr₁, hcb₁⟩ := exists_closed_nbhdCyl_subset hN hI hxI
  let r := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  let U := nbhdCyl x₀ t₀ r₁
  let K₁ := closure U
  have hU_open : IsOpen U := isOpen_nbhdCyl x₀ t₀ r₁
  have hK₁_comp : IsCompact K₁ := isCompact_closure_nbhdCyl x₀ t₀ hr₁
  have hK₁_sub_NI : K₁ ⊆ N ×ˢ I := by
    dsimp [K₁, U]; rw [closure_nbhdCyl_eq x₀ t₀ hr₁]; exact hcb₁
  have hU_sub_NI : U ⊆ N ×ˢ I := subset_closure.trans hK₁_sub_NI
  have hU_sub_slab : U ⊆ parabolicDomain Ω :=
    (hU_sub_NI.trans hsubΩ).trans (subset_parabolicDomain hopen hbdd)
  have hcl_sub_U : closure (nbhdCyl x₀ t₀ r) ⊆ U := by
    rw [closure_nbhdCyl_eq x₀ t₀ hr]
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨Metric.closedBall_subset_ball (half_lt_self hr₁) hx,
      ⟨by dsimp [r] at ht; linarith [ht.1], by dsimp [r] at ht; linarith [ht.2]⟩⟩
  have hcl_sub_NI : closure (nbhdCyl x₀ t₀ r) ⊆ N ×ˢ I := hcl_sub_U.trans hU_sub_NI
  obtain ⟨M, hM⟩ := hbddA K₁ hK₁_comp hK₁_sub_NI
  have hu_bnd_U : ∀ p ∈ U, |u p| ≤ M :=
    fun p hp ↦ abs_pointwiseSupFun_le (hA := hA) hM (subset_closure hp)
  have huStar_eq_U : ∀ p ∈ U, uStar p = PDE.uscEnvelopeOn U u p := fun p hp ↦ by
    change uscEnv Ω u p = PDE.uscEnvelopeOn U u p
    rw [uscEnv_eq_uscEnvelopeOn_inter_open hU_open u hp, Set.inter_eq_right.2 hU_sub_slab]
  have huStar_usc_U : UpperSemicontinuousOn uStar U := by
    intro p hp b hb
    rw [huStar_eq_U p hp] at hb
    exact ((PDE.upperSemicontinuousOn_uscEnvelopeOn hu_bnd_U p hp b hb).and
      self_mem_nhdsWithin).mono fun q ⟨hq_lt, hqU⟩ ↦ by
        change uStar q < b; rw [huStar_eq_U q hqU]; exact hq_lt
  -- Helper: strict negative upper bound for `uStar - φ` on `closure Q_r \ Q_ρ` for `0 < ρ < r`
  have hgap : ∀ {ρ : ℝ}, 0 < ρ → ρ < r →
      ∃ s > 0, ∀ p ∈ closure (nbhdCyl x₀ t₀ r) \ nbhdCyl x₀ t₀ ρ, uStar p - φ p ≤ -s := by
    intro ρ hρ hρr
    let K_ann := closure (nbhdCyl x₀ t₀ r) \ nbhdCyl x₀ t₀ ρ
    have hK_comp : IsCompact K_ann :=
      (isCompact_closure_nbhdCyl x₀ t₀ hr).diff (isOpen_nbhdCyl x₀ t₀ ρ)
    have hK_ne : K_ann.Nonempty := by
      refine ⟨(x₀, t₀ + (ρ + r) / 2), ?_, ?_⟩
      · rw [closure_nbhdCyl_eq x₀ t₀ hr]
        exact ⟨Metric.mem_closedBall_self hr.le, ⟨by linarith, by linarith⟩⟩
      · intro hmem
        rw [nbhdCyl_def] at hmem
        linarith [hmem.2.2]
    have hK_sub_NI : K_ann ⊆ N ×ˢ I := Set.sdiff_subset.trans hcl_sub_NI
    have hK_sub_U : K_ann ⊆ U := Set.sdiff_subset.trans hcl_sub_U
    have husc_ann : UpperSemicontinuousOn (fun p ↦ uStar p - φ p) K_ann := by
      have heq_fn : (fun p ↦ uStar p - φ p) = fun p ↦ uStar p + (-φ p) := by ext p; ring
      rw [heq_fn]
      exact (huStar_usc_U.mono hK_sub_U).add
        (hφ.continuousOn.mono hK_sub_NI).neg.upperSemicontinuousOn
    obtain ⟨p_max, hp_maxK, hmax⟩ := husc_ann.exists_isMaxOn hK_ne hK_comp
    have hp_ne : p_max ≠ (x₀, t₀) := fun h ↦
      hp_maxK.2 (h ▸ mem_nbhdCyl_self x₀ t₀ hρ)
    have hlt_zero : uStar p_max - φ p_max < 0 :=
      sub_neg.2 (hstrict p_max (hK_sub_NI hp_maxK) hp_ne)
    refine ⟨-(uStar p_max - φ p_max), neg_pos.2 hlt_zero, fun p hp ↦ ?_⟩
    have h1 : uStar p - φ p ≤ uStar p_max - φ p_max := hmax hp
    linarith
  obtain ⟨s₀, hs₀, hgap₀⟩ := hgap (half_pos hr) (half_lt_self hr)
  -- Sequence `z_m ∈ U` converging to `(x₀, t₀)` with `u (z_m) → uStar (x₀, t₀)`
  obtain ⟨z_seq, _, hz_lim, hzu_lim⟩ :=
    PDE.exists_seq_tendsto_uscEnvelopeOn hu_bnd_U (mem_nbhdCyl_self x₀ t₀ hr₁)
  rw [← huStar_eq_U (x₀, t₀) (mem_nbhdCyl_self x₀ t₀ hr₁)] at hzu_lim
  have hzφ_lim : Tendsto (fun m ↦ φ (z_seq m)) atTop (𝓝 (φ (x₀, t₀))) :=
    (hφ.continuousOn.continuousAt (hN.prod hI |>.mem_nhds hxI)).tendsto.comp hz_lim
  -- Choose `u_k ∈ A` and `p_k ∈ closure Q_r` maximizing `u_k - φ` on `closure Q_r`
  have hex_step : ∀ k : ℕ, ∃ (uk : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (pk : EuclideanSpace ℝ (Fin n) × ℝ),
      uk ∈ A ∧ pk ∈ nbhdCyl x₀ t₀ (r / 2) ∧
      (∀ p ∈ closure (nbhdCyl x₀ t₀ r), uk p - φ p ≤ uk pk - φ pk) ∧
      -(3 / ((k : ℝ) + 1)) ≤ uk pk - φ pk := by
    intro k
    let η : ℝ := min (s₀ / 4) (1 / ((k : ℝ) + 1))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hev_m : ∀ᶠ m in atTop,
        z_seq m ∈ nbhdCyl x₀ t₀ (r / 2) ∧
        uStar (x₀, t₀) - η < u (z_seq m) ∧
        |φ (z_seq m) - φ (x₀, t₀)| < η := by
      refine ((hz_lim.eventually
        ((isOpen_nbhdCyl x₀ t₀ (r / 2)).mem_nhds (mem_nbhdCyl_self x₀ t₀ (half_pos hr)))).and
        ((hzu_lim.eventually (Ioi_mem_nhds (sub_lt_self _ hη))).and
        (Metric.tendsto_nhds.1 hzφ_lim η hη)))
    obtain ⟨m, hzm_cyl, hzm_u, hzm_φ⟩ := hev_m.exists
    have hex_u : ∃ v ∈ A, u (z_seq m) - η < v (z_seq m) := by
      have hlt_sSup : u (z_seq m) - η < sSup {val : ℝ | ∃ v ∈ A, v (z_seq m) = val} := by
        rw [← pointwiseSupFun_def]; linarith
      have hne_set : {val : ℝ | ∃ v ∈ A, v (z_seq m) = val}.Nonempty := by
        obtain ⟨v₀, hv₀⟩ := hA
        exact ⟨v₀ (z_seq m), v₀, hv₀, rfl⟩
      obtain ⟨val, ⟨v, hvA, rfl⟩, hval⟩ := exists_lt_of_lt_csSup hne_set hlt_sSup
      exact ⟨v, hvA, hval⟩
    obtain ⟨v_k, hv_kA, hv_k_gt⟩ := hex_u
    have hv_k_zm : -3 * η < v_k (z_seq m) - φ (z_seq m) := by
      have hφ_abs := abs_lt.1 hzm_φ
      dsimp [uStar] at hzm_u
      linarith
    have husc_vk : UpperSemicontinuousOn (fun p ↦ v_k p - φ p) (closure (nbhdCyl x₀ t₀ r)) := by
      have heq_fn : (fun p ↦ v_k p - φ p) = fun p ↦ v_k p + (-φ p) := by ext p; ring
      rw [heq_fn]
      exact ((huscA v_k hv_kA).mono (hcl_sub_NI.trans hsubΩ)).add
        (hφ.continuousOn.mono hcl_sub_NI).neg.upperSemicontinuousOn
    obtain ⟨p_k, hp_k_cl, hp_k_max⟩ := husc_vk.exists_isMaxOn
      ⟨(x₀, t₀), subset_closure (mem_nbhdCyl_self x₀ t₀ hr)⟩ (isCompact_closure_nbhdCyl x₀ t₀ hr)
    have hzm_cl : z_seq m ∈ closure (nbhdCyl x₀ t₀ r) :=
      subset_closure (nbhdCyl_subset_nbhdCyl (half_le_self hr.le) hzm_cyl)
    have hp_k_gt : -3 * η < v_k p_k - φ p_k :=
      hv_k_zm.trans_le (hp_k_max hzm_cl)
    have hp_k_cyl : p_k ∈ nbhdCyl x₀ t₀ (r / 2) := by
      by_contra hnot_half
      have hle_ann := hgap₀ p_k ⟨hp_k_cl, hnot_half⟩
      have hp_k_U : p_k ∈ U := hcl_sub_U hp_k_cl
      have hvk_le_uStar : v_k p_k ≤ uStar p_k :=
        ((le_pointwiseSupFun hM hv_kA (subset_closure hp_k_U)).trans
          (PDE.le_uscEnvelopeOn hu_bnd_U hp_k_U)).trans_eq (huStar_eq_U p_k hp_k_U).symm
      have hη_le : η ≤ s₀ / 4 := min_le_left _ _
      linarith
    have hη_le2 : η ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
    refine ⟨v_k, p_k, hv_kA, hp_k_cyl, fun p hp ↦ hp_k_max hp, ?_⟩
    have h3 : -(3 * (1 / ((k : ℝ) + 1))) ≤ -(3 * η) := by linarith
    have h4 : -(3 * (1 / ((k : ℝ) + 1))) = -(3 / ((k : ℝ) + 1)) := by ring
    linarith
  choose uk pk hukA hpk_half hpk_max hpk_lb using hex_step
  have hpk_cyl : ∀ k, pk k ∈ nbhdCyl x₀ t₀ r := fun k ↦
    nbhdCyl_subset_nbhdCyl (half_le_self hr.le) (hpk_half k)
  -- Convergence `pk k → (x₀, t₀)`
  have hpk_lim : Tendsto pk atTop (𝓝 (x₀, t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ρ := min (min (r / 2) (ε / 2)) (r / 2)
    have hρ : 0 < ρ := lt_min (lt_min (half_pos hr) (half_pos hε)) (half_pos hr)
    have hρ_lt : ρ < r := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
    obtain ⟨s_ρ, hs_ρ, hgap_ρ⟩ := hgap hρ hρ_lt
    obtain ⟨K, hK⟩ := exists_nat_gt (3 / s_ρ)
    filter_upwards [eventually_ge_atTop K] with k hk
    have h3_lt : 3 / ((k : ℝ) + 1) < s_ρ := by
      rw [div_lt_iff₀ (by positivity)]
      have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      have h1 : 3 < (K : ℝ) * s_ρ := (div_lt_iff₀ hs_ρ).1 hK
      nlinarith
    have hpk_in_ρ : pk k ∈ nbhdCyl x₀ t₀ ρ := by
      by_contra hnot_ρ
      have hle_ann := hgap_ρ (pk k) ⟨subset_closure (hpk_cyl k), hnot_ρ⟩
      have hpk_U : pk k ∈ U := hcl_sub_U (subset_closure (hpk_cyl k))
      have hvk_le_uStar : uk k (pk k) ≤ uStar (pk k) :=
        ((le_pointwiseSupFun hM (hukA k) (subset_closure hpk_U)).trans
          (PDE.le_uscEnvelopeOn hu_bnd_U hpk_U)).trans_eq (huStar_eq_U (pk k) hpk_U).symm
      have hlb := hpk_lb k
      linarith
    rw [nbhdCyl_def, Set.mem_prod, Metric.mem_ball, Set.mem_Ioo] at hpk_in_ρ
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    have hρ_le_eps : ρ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨lt_of_lt_of_le hpk_in_ρ.1 (by linarith),
      ⟨by linarith [hpk_in_ρ.2.1], by linarith [hpk_in_ρ.2.2]⟩⟩
  have hxk_lim : Tendsto (fun k ↦ (pk k).1) atTop (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hpk_lim
  have htk_lim : Tendsto (fun k ↦ (pk k).2) atTop (𝓝 t₀) :=
    continuous_snd.continuousAt.tendsto.comp hpk_lim
  -- Convergence `uk k (pk k) → uStar (x₀, t₀)`
  have hdiff_lim : Tendsto (fun k ↦ uk k (pk k) - φ (pk k)) atTop (𝓝 0) := by
    have hneg_tend : Tendsto (fun k : ℕ ↦ (-3 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (-3 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_tend tendsto_const_nhds
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    · have hlb := hpk_lb k
      have h3_eq : (-3 : ℝ) * (1 / ((k : ℝ) + 1)) = -(3 / ((k : ℝ) + 1)) := by ring
      linarith
    · have hpk_U : pk k ∈ U := hcl_sub_U (subset_closure (hpk_cyl k))
      have hvk_le_uStar : uk k (pk k) ≤ uStar (pk k) :=
        ((le_pointwiseSupFun hM (hukA k) (subset_closure hpk_U)).trans
          (PDE.le_uscEnvelopeOn hu_bnd_U hpk_U)).trans_eq (huStar_eq_U (pk k) hpk_U).symm
      have huStar_le_φ : uStar (pk k) ≤ φ (pk k) := by
        by_cases hpk0 : pk k = (x₀, t₀)
        · rw [hpk0, heq]
        · exact (hstrict (pk k) (hcl_sub_NI (subset_closure (hpk_cyl k))) hpk0).le
      linarith
  have hφpk_lim : Tendsto (fun k ↦ φ (pk k)) atTop (𝓝 (uStar (x₀, t₀))) := by
    dsimp [uStar]
    rw [← heq]
    exact (hφ.continuousOn.continuousAt ((hN.prod hI).mem_nhds hxI)).tendsto.comp hpk_lim
  have huk_lim : Tendsto (fun k ↦ uk k (pk k)) atTop (𝓝 (uStar (x₀, t₀))) := by
    have heq_fn : (fun k ↦ uk k (pk k)) = fun k ↦ (uk k (pk k) - φ (pk k)) + φ (pk k) := by
      ext k; ring
    rw [heq_fn]
    simpa using hdiff_lim.add hφpk_lim
  refine ⟨r, hr, hcl_sub_NI, fun k ↦ (pk k).1, fun k ↦ (pk k).2, uk,
    fun k ↦ hpk_cyl k, hxk_lim, htk_lim, hukA,
    fun k p hp ↦ hpk_max k p (subset_closure hp), huk_lim⟩

/-- Strict-touching criterion for viscosity subsolutions: if $w$ satisfies the viscosity
subsolution inequality whenever a $C^1$ test function $\varphi$ touches $w$ strictly from above at
$(x_0, t_0) \in \Omega$, then $w$ is a viscosity subsolution in $\Omega$. -/
theorem isViscositySubsol_of_strict_touch {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw_usc : UpperSemicontinuousOn w Ω)
    (hw_gr : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) w)
    (hstrict : ∀ x₀ t₀, (x₀, t₀) ∈ Ω →
      ∀ (N : Set (EuclideanSpace ℝ (Fin n))) (I : Set ℝ),
        IsOpen N → IsOpen I → (x₀, t₀) ∈ N ×ˢ I → N ×ˢ I ⊆ Ω →
        ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
          ContDiffOn ℝ 1 φ (N ×ˢ I) →
          φ (x₀, t₀) = w (x₀, t₀) →
          (∀ p ∈ N ×ˢ I, p ≠ (x₀, t₀) → w p < φ p) →
          BddAbove ((fun y ↦ (patchTestFun w N I φ (y, t₀) -
            patchTestFun w N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) '' {y | y ≠ x₀}) →
          deriv (fun t ↦ φ (x₀, t)) t₀ - nonlocalInfLap α (patchTestFun w N I φ) x₀ t₀ ≤ 0) :
    IsViscositySubsol α Ω 0 w := by
  rw [isViscositySubsol_iff_strict hα0 hα1 hopen hbdd 0 w]
  refine ⟨hw_usc, hw_gr, fun x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hle hSN ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₀, hr₀, hcb⟩ := exists_closed_nbhdCyl_subset hN hI hxI
  let r := min r₀ (1 / 2)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr_lt1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let R_r := Metric.ball x₀ r
  let I_r := Set.Ioo (t₀ - r) (t₀ + r)
  have hcl_sub_NI : closure (nbhdCyl x₀ t₀ r) ⊆ N ×ˢ I := by
    rw [closure_nbhdCyl_eq x₀ t₀ hr]
    refine (Set.prod_mono (Metric.closedBall_subset_closedBall (min_le_left _ _)) ?_).trans hcb
    intro s hs
    have hmin : r ≤ r₀ := min_le_left _ _
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hRI_sub_NI : R_r ×ˢ I_r ⊆ N ×ˢ I := subset_closure.trans hcl_sub_NI
  have ht₀_slab : t₀ ∈ Set.Icc (timeInf Ω) (timeSup Ω) := (subset_parabolicDomain hopen hbdd hΩ).2
  let φTilde : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    φ p + (ε / 4) * (‖p.1 - x₀‖ ^ 4 + (p.2 - t₀) ^ 2)
  have hφTilde_cd : ContDiffOn ℝ 1 φTilde (N ×ˢ I) := by
    have h4 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 4) := by
      have heq4 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖ ^ 4) =
          fun x ↦ (‖x - x₀‖ ^ 2) ^ 2 := by ext x; ring
      rw [heq4]
      exact ((((contDiff_id (E := EuclideanSpace ℝ (Fin n))).sub contDiff_const).norm_sq ℝ).pow
        2).of_le le_top
    have hpert : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (ε / 4) * (‖p.1 - x₀‖ ^ 4 + (p.2 - t₀) ^ 2))
        (N ×ˢ I) :=
      ((contDiff_const (E := EuclideanSpace ℝ (Fin n) × ℝ)).mul ((h4.comp contDiff_fst).add
        ((contDiff_snd.sub contDiff_const).pow 2))).contDiffOn
    exact ContDiffOn.add hφ hpert
  have hle' : ∀ p ∈ N ×ˢ I, w p ≤ φ p := by
    intro p hp
    by_cases hp0 : p = (x₀, t₀)
    · rw [hp0, heq]
    · exact (hle p hp hp0).le
  have hφTilde_eq : φTilde (x₀, t₀) = w (x₀, t₀) := by simp [φTilde, heq]
  have hφTilde_strict : ∀ p ∈ R_r ×ˢ I_r, p ≠ (x₀, t₀) → w p < φTilde p := by
    intro p hp hne
    have hpos_pert : 0 < (ε / 4) * (‖p.1 - x₀‖ ^ 4 + (p.2 - t₀) ^ 2) := by
      have hnonneg1 : 0 ≤ ‖p.1 - x₀‖ ^ 4 := by positivity
      have hnonneg2 : 0 ≤ (p.2 - t₀) ^ 2 := sq_nonneg _
      have hor : p.1 ≠ x₀ ∨ p.2 ≠ t₀ := by
        by_contra hnot
        push Not at hnot
        exact hne (Prod.ext hnot.1 hnot.2)
      have hsum_pos : 0 < ‖p.1 - x₀‖ ^ 4 + (p.2 - t₀) ^ 2 := by
        rcases hor with hx | ht
        · have : 0 < ‖p.1 - x₀‖ := norm_sub_pos_iff.2 hx
          linarith [pow_pos this 4]
        · have : p.2 - t₀ ≠ 0 := sub_ne_zero.2 ht
          linarith [sq_pos_of_ne_zero this]
      exact mul_pos (by linarith) hsum_pos
    have hle_p : w p ≤ φ p := hle' p (hRI_sub_NI hp)
    dsimp [φTilde]
    linarith
  have hderiv_eq : deriv (fun t ↦ φTilde (x₀, t)) t₀ = deriv (fun t ↦ φ (x₀, t)) t₀ := by
    have h1 : deriv (fun t ↦ φTilde (x₀, t)) t₀ =
        deriv (fun t ↦ φ (x₀, t) + (ε / 4) * (t - t₀) ^ 2) t₀ := by
      congr 1; ext t; simp [φTilde]
    rw [h1]
    have hdiff_t : DifferentiableAt ℝ (fun t ↦ φ (x₀, t)) t₀ :=
      differentiableAt_snd_of_contDiffOn hI hφ hxI
    have hpert : HasDerivAt (fun t : ℝ ↦ (ε / 4) * (t - t₀) ^ 2) 0 t₀ := by
      have heq_sq : (fun t : ℝ ↦ (ε / 4) * (t - t₀) ^ 2) =
          fun t ↦ (ε / 4) * ((t - t₀) * (t - t₀)) := by ext t; ring
      rw [heq_sq]
      have hd : HasDerivAt (fun t : ℝ ↦ (t - t₀) * (t - t₀))
          (1 * (t₀ - t₀) + (t₀ - t₀) * 1) t₀ :=
        ((hasDerivAt_id t₀).sub_const t₀).mul ((hasDerivAt_id t₀).sub_const t₀)
      have h0 : (1 : ℝ) * (t₀ - t₀) + (t₀ - t₀) * 1 = 0 := by ring
      rw [h0] at hd
      simpa using hd.const_mul (ε / 4)
    exact (HasDerivAt.deriv (hdiff_t.hasDerivAt.add hpert)).trans (add_zero _)
  have hbnd_R := bdd_diffQuot_patchTestFun_any hα0 hα1 hw_gr hr ht₀_slab (hφ.mono hcl_sub_NI)
  have hbnd_R_tilde :=
    bdd_diffQuot_patchTestFun_any hα0 hα1 hw_gr hr ht₀_slab (hφTilde_cd.mono hcl_sub_NI)
  have hstrict_R := hstrict x₀ t₀ hΩ R_r I_r Metric.isOpen_ball isOpen_Ioo
    (mem_nbhdCyl_self x₀ t₀ hr) (hRI_sub_NI.trans hsubΩ)
    φTilde (hφTilde_cd.mono hRI_sub_NI) hφTilde_eq hφTilde_strict hbnd_R_tilde.1
  have hlap_pert : nonlocalInfLap α (patchTestFun w R_r I_r φTilde) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun w R_r I_r φ) x₀ t₀ + 2 * (ε / 4) := by
    refine nonlocalInfLap_le_of_quot_add_le (by linarith) (fun y hy ↦ ?_) hbnd_R_tilde.2 hbnd_R.1
    have h0_a : patchTestFun w R_r I_r φTilde (x₀, t₀) = φ (x₀, t₀) := by
      rw [patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr)]; simp [φTilde]
    have h0_b : patchTestFun w R_r I_r φ (x₀, t₀) = φ (x₀, t₀) :=
      patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr)
    by_cases hyR : y ∈ R_r
    · have hyRI : (y, t₀) ∈ R_r ×ˢ I_r := ⟨hyR, (mem_nbhdCyl_self x₀ t₀ hr).2⟩
      rw [patchTestFun_of_mem hyRI, patchTestFun_of_mem hyRI, h0_a, h0_b]
      have hd_pos : 0 < ‖y - x₀‖ := norm_sub_pos_iff.2 hy
      have hd_le1 : ‖y - x₀‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hyR
        linarith
      have hpow4_le_pow2 : ‖y - x₀‖ ^ 4 ≤ ‖y - x₀‖ ^ 2 := by
        have hsq_le1 : ‖y - x₀‖ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖y - x₀‖]
      have hpow2_le_rpow : ‖y - x₀‖ ^ 2 ≤ ‖x₀ - y‖ ^ α := by
        rw [norm_sub_rev x₀ y]
        have h1 : ‖y - x₀‖ ^ (2 : ℝ) ≤ ‖y - x₀‖ ^ α :=
          Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 (by linarith : α ≤ 2)
        simpa [Real.rpow_natCast] using h1
      have hquot_pert : ((ε / 4) * (‖y - x₀‖ ^ 4 + (t₀ - t₀) ^ 2)) / ‖x₀ - y‖ ^ α ≤ ε / 4 := by
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.2 (Ne.symm hy)) α)]
        have : ‖y - x₀‖ ^ 4 ≤ ‖x₀ - y‖ ^ α := hpow4_le_pow2.trans hpow2_le_rpow
        nlinarith
      have hsplit : (φTilde (y, t₀) - φ (x₀, t₀)) / ‖x₀ - y‖ ^ α =
          (φ (y, t₀) - φ (x₀, t₀)) / ‖x₀ - y‖ ^ α +
            ((ε / 4) * (‖y - x₀‖ ^ 4 + (t₀ - t₀) ^ 2)) / ‖x₀ - y‖ ^ α := by
        dsimp [φTilde]; ring
      linarith
    · have hyRI : (y, t₀) ∉ R_r ×ˢ I_r := fun h ↦ hyR h.1
      rw [patchTestFun_of_notMem hyRI, patchTestFun_of_notMem hyRI, h0_a, h0_b]
      linarith
  have hlap_mono : nonlocalInfLap α (patchTestFun w R_r I_r φ) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun w N I φ) x₀ t₀ :=
    nonlocalInfLap_patchTestFun_mono_domain hRI_sub_NI (mem_nbhdCyl_self x₀ t₀ hr) hle'
      hbnd_R.2 hSN
  linarith

private lemma bdd_diffQuot_patchTestFun_in_cyl {α T₀ T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw_gr : HasSubAlphaGrowth α T₀ T w)
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {t₀ t₁ r : ℝ}
    (hr : 0 < r) (ht₁ : t₁ ∈ Set.Icc T₀ T)
    (hp₁ : (x₁, t₁) ∈ Metric.ball x₀ r ×ˢ Set.Ioo (t₀ - r) (t₀ + r))
    (hφ : ContDiffOn ℝ 1 φ (closure (nbhdCyl x₀ t₀ r))) :
    BddAbove ((fun y ↦ (patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (y, t₁) -
      patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (x₁, t₁)) /
        ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) ∧
    BddBelow ((fun y ↦ (patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (y, t₁) -
      patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (x₁, t₁)) /
        ‖x₁ - y‖ ^ α) '' {y | y ≠ x₁}) := by
  obtain ⟨rk, hrk, hcb_k⟩ := exists_closed_nbhdCyl_subset Metric.isOpen_ball isOpen_Ioo hp₁
  have hcl_k_sub : closure (nbhdCyl x₁ t₁ rk) ⊆ closure (nbhdCyl x₀ t₀ r) := by
    rw [closure_nbhdCyl_eq x₁ t₁ hrk]
    exact hcb_k.trans subset_closure
  have hbnd_sm := bdd_diffQuot_patchTestFun_any hα0 hα1 hw_gr hrk ht₁ (hφ.mono hcl_k_sub)
  obtain ⟨M1_up, hM1_up⟩ := hbnd_sm.1
  obtain ⟨M1_lo, hM1_lo⟩ := hbnd_sm.2
  obtain ⟨Mφ, hMφ⟩ :=
    (isCompact_closure_nbhdCyl x₀ t₀ hr).exists_bound_of_continuousOn hφ.continuousOn
  have hMφ0 : 0 ≤ Mφ :=
    (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hMφ (x₁, t₁) (subset_closure hp₁))
  obtain ⟨Mout, hMout⟩ := bdd_diffQuot_outside_ball hα0 hw_gr x₁ ht₁ (r := rk) hrk
  let B := max (max |M1_up| |M1_lo|)
    (max (2 * Mφ / rk ^ α) (Mout + |w (x₁, t₁) - φ (x₁, t₁)| / rk ^ α))
  have hB : ∀ y ≠ x₁, |(patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (y, t₁) -
      patchTestFun w (Metric.ball x₀ r) (Set.Ioo (t₀ - r) (t₀ + r)) φ (x₁, t₁)) /
        ‖x₁ - y‖ ^ α| ≤ B := by
    intro y hy
    have hxy_pos : 0 < ‖x₁ - y‖ := norm_sub_pos_iff.2 (Ne.symm hy)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α), patchTestFun_of_mem hp₁]
    by_cases hyk : y ∈ Metric.ball x₁ rk
    · have hyk_cyl : (y, t₁) ∈
          Metric.ball x₁ rk ×ˢ (Set.Ioo (t₁ - rk) (t₁ + rk) : Set ℝ) :=
        ⟨hyk, (mem_nbhdCyl_self x₁ t₁ hrk).2⟩
      have hy0_cyl : (y, t₁) ∈ Metric.ball x₀ r ×ˢ Set.Ioo (t₀ - r) (t₀ + r) := by
        have hmem_cl : (y, t₁) ∈
            (Metric.closedBall x₁ rk : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
              (Set.Icc (t₁ - rk) (t₁ + rk) : Set ℝ) := by
          rw [← closure_nbhdCyl_eq x₁ t₁ hrk]
          exact subset_closure hyk_cyl
        exact hcb_k hmem_cl
      rw [patchTestFun_of_mem hy0_cyl]
      have hup := hM1_up ⟨y, hy, rfl⟩
      have hlo := hM1_lo ⟨y, hy, rfl⟩
      dsimp only at hup hlo
      have hself_mem : (x₁, t₁) ∈
          Metric.ball x₁ rk ×ˢ (Set.Ioo (t₁ - rk) (t₁ + rk) : Set ℝ) := by
        simpa [nbhdCyl_def] using mem_nbhdCyl_self x₁ t₁ hrk
      rw [patchTestFun_of_mem hyk_cyl] at hup hlo
      rw [patchTestFun_of_mem hself_mem] at hup hlo
      have habs : |(φ (y, t₁) - φ (x₁, t₁)) / ‖x₁ - y‖ ^ α| ≤ max |M1_up| |M1_lo| :=
        abs_le.2 ⟨((neg_abs_le M1_lo).trans hlo).trans' (neg_le_neg (le_max_right _ _)),
          hup.trans ((le_abs_self M1_up).trans (le_max_left _ _))⟩
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)] at habs
      exact habs.trans (le_max_left _ _)
    · have hyk_ge : rk ≤ ‖x₁ - y‖ := by
        rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hyk; exact hyk
      by_cases hy0 : y ∈ Metric.ball x₀ r
      · have hy0_cyl : (y, t₁) ∈ Metric.ball x₀ r ×ˢ Set.Ioo (t₀ - r) (t₀ + r) := ⟨hy0, hp₁.2⟩
        rw [patchTestFun_of_mem hy0_cyl]
        have hby : |φ (y, t₁)| ≤ Mφ := by
          simpa [Real.norm_eq_abs] using hMφ (y, t₁) (subset_closure hy0_cyl)
        have hbx : |φ (x₁, t₁)| ≤ Mφ := by
          simpa [Real.norm_eq_abs] using hMφ (x₁, t₁) (subset_closure hp₁)
        exact (div_le_div₀ (by positivity) (by linarith [abs_sub (φ (y, t₁)) (φ (x₁, t₁))])
          (Real.rpow_pos_of_pos hrk α) (Real.rpow_le_rpow hrk.le hyk_ge hα0.le)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · rw [patchTestFun_of_notMem (fun h ↦ hy0 h.1)]
        have hnum : |w (y, t₁) - φ (x₁, t₁)| ≤
            |w (y, t₁) - w (x₁, t₁)| + |w (x₁, t₁) - φ (x₁, t₁)| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le (w (y, t₁) - w (x₁, t₁)) (w (x₁, t₁) - φ (x₁, t₁))
        have hdiv1 : |w (y, t₁) - w (x₁, t₁)| / ‖x₁ - y‖ ^ α ≤ Mout := by
          simpa [abs_div, abs_of_pos (Real.rpow_pos_of_pos hxy_pos α)] using hMout y hyk_ge
        have hdiv2 : |w (x₁, t₁) - φ (x₁, t₁)| / ‖x₁ - y‖ ^ α ≤
            |w (x₁, t₁) - φ (x₁, t₁)| / rk ^ α :=
          div_le_div₀ (abs_nonneg _) le_rfl (Real.rpow_pos_of_pos hrk α)
            (Real.rpow_le_rpow hrk.le hyk_ge hα0.le)
        calc |w (y, t₁) - φ (x₁, t₁)| / ‖x₁ - y‖ ^ α
            ≤ (|w (y, t₁) - w (x₁, t₁)| + |w (x₁, t₁) - φ (x₁, t₁)|) / ‖x₁ - y‖ ^ α :=
              div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hxy_pos.le α)
          _ = |w (y, t₁) - w (x₁, t₁)| / ‖x₁ - y‖ ^ α +
              |w (x₁, t₁) - φ (x₁, t₁)| / ‖x₁ - y‖ ^ α := by ring
          _ ≤ Mout + |w (x₁, t₁) - φ (x₁, t₁)| / rk ^ α := add_le_add hdiv1 hdiv2
          _ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨⟨B, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hB y hy)).2⟩,
    ⟨-B, forall_mem_image.2 fun y hy ↦ (abs_le.1 (hB y hy)).1⟩⟩

/-- Lemma 3.1 (subsolution part): Let $\mathcal{A}$ be a nonempty
family of viscosity subsolutions of $\partial_t u - (\mathcal{L}_\infty)^\alpha u = 0$ in
$\Omega$ ($0 < \alpha \le 1$) satisfying a uniform sub-$\alpha$ growth bound on
$\mathbb{R}^n \times [T_0, T]$. Then the upper semicontinuous envelope $u^*$ of
$u(x, t) = \sup_{w \in \mathcal{A}} w(x, t)$ is a viscosity subsolution in $\Omega$. -/
theorem isViscositySubsol_uscEnv_sSup {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)} (hA : A.Nonempty)
    (hgrowthA : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
      ∀ w ∈ A, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (timeInf Ω) (timeSup Ω),
        |w (x, t)| ≤ C * (1 + ‖x‖ ^ β))
    (hsubA : ∀ w ∈ A, IsViscositySubsol α Ω 0 w) :
    IsViscositySubsol α Ω 0 (uscEnv Ω (pointwiseSupFun A)) := by
  obtain ⟨C, hC, β, hβ0, hβα, hgrA⟩ := hgrowthA
  let u := pointwiseSupFun A
  let uStar := uscEnv Ω u
  have hu_bnd_on_ball : ∀ R > 0, ∀ p ∈
      parabolicDomain Ω ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.univ),
      |u p| ≤ C * (1 + R ^ β) := by
    intro R hR p hp
    refine abs_pointwiseSupFun_le (hA := hA) (fun w hw q hq ↦ ?_) hp
    have hq_norm : ‖q.1‖ ≤ R := by
      have h1 := Metric.mem_ball.1 hq.2.1
      rw [dist_zero_right] at h1
      exact h1.le
    exact (hgrA w hw q.1 q.2 hq.1.2).trans (by gcongr)
  have huStar_eq_ball : ∀ R : ℝ,
      ∀ {p : EuclideanSpace ℝ (Fin n) × ℝ},
        p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.univ →
      uStar p = PDE.uscEnvelopeOn
        (parabolicDomain Ω ∩ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.univ)) u p :=
    fun R p hp ↦ uscEnv_eq_uscEnvelopeOn_inter_open (Metric.isOpen_ball.prod isOpen_univ) u hp
  have huStar_usc_slab : UpperSemicontinuousOn uStar (parabolicDomain Ω) := by
    intro p hp
    let R := ‖p.1‖ + 1
    have hR : 0 < R := by positivity
    let B : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.univ
    have hpB : p ∈ B := ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith, trivial⟩
    have hnhds : 𝓝[parabolicDomain Ω ∩ B] p = 𝓝[parabolicDomain Ω] p := by
      rw [Set.inter_comm]
      exact nhdsWithin_inter_of_mem
        (mem_nhdsWithin_of_mem_nhds ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hpB))
    intro b hb
    rw [huStar_eq_ball R hpB] at hb
    have h1 : ∀ᶠ q in 𝓝[parabolicDomain Ω ∩ B] p, uStar q < b :=
      ((PDE.upperSemicontinuousOn_uscEnvelopeOn (hu_bnd_on_ball R hR)
        p ⟨hp, hpB⟩ b hb).and self_mem_nhdsWithin).mono fun q ⟨hq_lt, hqS⟩ ↦ by
          rw [huStar_eq_ball R hqS.2]; exact hq_lt
    rwa [hnhds] at h1
  have huStar_usc : UpperSemicontinuousOn uStar Ω :=
    huStar_usc_slab.mono (subset_parabolicDomain hopen hbdd)
  have huStar_gr : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) uStar := by
    refine ⟨C * (1 + 2 ^ β), by positivity, β, hβ0, hβα, fun x t ht ↦ ?_⟩
    let R := ‖x‖ + 1
    have hR : 0 < R := by positivity
    have hpB : (x, t) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.univ :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith, trivial⟩
    have hle_env : |uStar (x, t)| ≤ C * (1 + (‖x‖ + 1) ^ β) := by
      rw [huStar_eq_ball R hpB]
      exact PDE.abs_uscEnvelopeOn_le (hu_bnd_on_ball R hR) ⟨⟨trivial, ht⟩, hpB⟩
    have hpow_le : (‖x‖ + 1) ^ β ≤ 2 ^ β * (1 + ‖x‖ ^ β) := by
      by_cases hx1 : ‖x‖ ≤ 1
      · have h1 : (‖x‖ + 1) ^ β ≤ (2 : ℝ) ^ β :=
          Real.rpow_le_rpow (by positivity) (by linarith) hβ0
        have h2 : (2 : ℝ) ^ β ≤ 2 ^ β * (1 + ‖x‖ ^ β) :=
          le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg (norm_nonneg x) β])
        exact h1.trans h2
      · push Not at hx1
        have h1 : (‖x‖ + 1) ^ β ≤ (2 * ‖x‖) ^ β :=
          Real.rpow_le_rpow (by positivity) (by linarith) hβ0
        rw [Real.mul_rpow (by positivity) (norm_nonneg x)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hadd_le : 1 + (‖x‖ + 1) ^ β ≤ (1 + 2 ^ β) * (1 + ‖x‖ ^ β) := by
      nlinarith [Real.rpow_nonneg (norm_nonneg x) β, show (0 : ℝ) ≤ 2 ^ β by positivity]
    exact hle_env.trans ((mul_le_mul_of_nonneg_left hadd_le hC.le).trans_eq (by ring))
  refine isViscositySubsol_of_strict_touch hα0 hα1 hopen hbdd huStar_usc huStar_gr
    fun x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hstrict hSN ↦ ?_
  have hbddA_loc : ∀ K : Set (EuclideanSpace ℝ (Fin n) × ℝ),
      IsCompact K → K ⊆ N ×ˢ I → ∃ M : ℝ, ∀ w ∈ A, ∀ p ∈ K, |w p| ≤ M := by
    intro K hK_comp hK_sub
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
    refine ⟨C * (1 + max R 0 ^ β), fun w hw p hp ↦ ?_⟩
    have hp_norm : ‖p.1‖ ≤ max R 0 := by
      have hd : ‖p.1‖ ≤ dist p 0 := by rw [dist_zero_right]; exact norm_fst_le p
      exact hd.trans ((Metric.mem_closedBall.1 (hR hp)).trans (le_max_left R 0))
    have hp_slab := (subset_parabolicDomain hopen hbdd (hsubΩ (hK_sub hp))).2
    exact (hgrA w hw p.1 p.2 hp_slab).trans (by gcongr)
  obtain ⟨r, hr, hcl_sub_NI, xk, tk, uk, hpk_cyl, hxk_lim, htk_lim, hukA, hpk_max, huk_lim⟩ :=
    exists_strict_max_seq hopen hbdd hA hΩ hN hI hxI hsubΩ hbddA_loc (fun w hw ↦ (hsubA w hw).1)
      hφ heq hstrict
  let R_r := Metric.ball x₀ r
  let I_r := Set.Ioo (t₀ - r) (t₀ + r)
  have hRI_sub_NI : R_r ×ˢ I_r ⊆ N ×ˢ I := subset_closure.trans hcl_sub_NI
  have hRI_sub_Ω : R_r ×ˢ I_r ⊆ Ω := hRI_sub_NI.trans hsubΩ
  have ht₀_slab : t₀ ∈ Set.Icc (timeInf Ω) (timeSup Ω) := (subset_parabolicDomain hopen hbdd hΩ).2
  have hpk_lim : Tendsto (fun k ↦ (xk k, tk k)) atTop (𝓝 (x₀, t₀)) := hxk_lim.prodMk_nhds htk_lim
  let Mk : ℕ → ℝ := fun k ↦ φ (xk k, tk k) - uk k (xk k, tk k)
  have hφ_pk_lim : Tendsto (fun k ↦ φ (xk k, tk k)) atTop (𝓝 (uStar (x₀, t₀))) := by
    dsimp [uStar]
    rw [← heq]
    exact (hφ.continuousOn.continuousAt ((hN.prod hI).mem_nhds hxI)).tendsto.comp hpk_lim
  have hMk_lim : Tendsto Mk atTop (𝓝 0) := by
    have hsub_zero : uStar (x₀, t₀) - uscEnv Ω (pointwiseSupFun A) (x₀, t₀) = 0 := sub_self _
    simpa [Mk, hsub_zero] using hφ_pk_lim.sub huk_lim
  have hderiv_lim : Tendsto (fun k ↦ deriv (fun t ↦ φ (xk k, t)) (tk k)) atTop
      (𝓝 (deriv (fun t ↦ φ (x₀, t)) t₀)) :=
    ((continuousOn_deriv_snd_of_contDiffOn hN hI hφ).continuousAt
      ((hN.prod hI).mem_nhds hxI)).tendsto.comp hpk_lim
  have husc_lap := upperSemicontinuousOn_nonlocalInfLap_patchTestFun hα0 hα1 huStar_gr
    (huStar_usc_slab.mono (Set.prod_mono_right Set.Ioo_subset_Icc_self))
    Metric.isOpen_ball isOpen_Ioo
    (hRI_sub_Ω.trans ((subset_spatialProj_prod_Ioo hopen hbdd).trans
      (Set.prod_mono_left (Set.subset_univ _))))
    ((isCompact_closure_nbhdCyl x₀ t₀ hr).isBounded.subset subset_closure)
    (hφ.mono hRI_sub_NI) (hφ.mono hcl_sub_NI).continuousOn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hr2_pos : 0 < (r / 2) ^ α := Real.rpow_pos_of_pos (half_pos hr) α
  have hev_pk : ∀ᶠ k in atTop, (xk k, tk k) ∈ nbhdCyl x₀ t₀ (r / 2) :=
    hpk_lim.eventually
      ((isOpen_nbhdCyl x₀ t₀ (r / 2)).mem_nhds (mem_nbhdCyl_self x₀ t₀ (half_pos hr)))
  have hev_deriv : ∀ᶠ k in atTop,
      deriv (fun t ↦ φ (x₀, t)) t₀ - ε / 4 < deriv (fun t ↦ φ (xk k, t)) (tk k) :=
    hderiv_lim.eventually (Ioi_mem_nhds (sub_lt_self _ (by linarith)))
  have hev_Mk : ∀ᶠ k in atTop, |Mk k| / (r / 2) ^ α < ε / 4 := by
    have hlim_div : Tendsto (fun k ↦ |Mk k| / (r / 2) ^ α) atTop (𝓝 0) := by
      simpa using hMk_lim.abs.div_const ((r / 2) ^ α)
    exact hlim_div.eventually (Iio_mem_nhds (by linarith))
  have hev_lap : ∀ᶠ k in atTop,
      nonlocalInfLap α (patchTestFun uStar R_r I_r φ) (xk k) (tk k) <
        nonlocalInfLap α (patchTestFun uStar R_r I_r φ) x₀ t₀ + ε / 4 := by
    have hlt := husc_lap (x₀, t₀) (mem_nbhdCyl_self x₀ t₀ hr)
      (nonlocalInfLap α (patchTestFun uStar R_r I_r φ) x₀ t₀ + ε / 4) (by linarith)
    rw [eventually_nhdsWithin_iff] at hlt
    exact (hpk_lim.eventually hlt).mono fun k hk ↦ hk (hpk_cyl k)
  obtain ⟨k, hpk_half, hk_deriv, hk_Mk, hk_lap⟩ :=
    (hev_pk.and (hev_deriv.and (hev_Mk.and hev_lap))).exists
  let ψk : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ φ p - Mk k
  have hψk_cd : ContDiffOn ℝ 1 ψk (R_r ×ˢ I_r) :=
    (hφ.mono hRI_sub_NI).sub contDiffOn_const
  have hψk_eq : ψk (xk k, tk k) = uk k (xk k, tk k) := by dsimp [ψk, Mk]; ring
  have hψk_ge : ∀ p ∈ R_r ×ˢ I_r, uk k p ≤ ψk p := by
    intro p hp
    have h1 := hpk_max k p hp
    dsimp [ψk, Mk]; linarith
  have htk_slab : tk k ∈ Set.Icc (timeInf Ω) (timeSup Ω) :=
    (subset_parabolicDomain hopen hbdd (hRI_sub_Ω (hpk_cyl k))).2
  have hbnd_ψk_both := bdd_diffQuot_patchTestFun_in_cyl (φ := ψk) hα0 hα1
    (hsubA (uk k) (hukA k)).2.1 hr htk_slab (hpk_cyl k)
    ((hφ.mono hcl_sub_NI).sub (contDiffOn_const (c := Mk k)))
  have hsub_k := (hsubA (uk k) (hukA k)).2.2 (xk k) (tk k) (hRI_sub_Ω (hpk_cyl k))
    R_r I_r Metric.isOpen_ball isOpen_Ioo (hpk_cyl k) hRI_sub_Ω ψk hψk_cd hψk_eq hψk_ge
    hbnd_ψk_both.1
  have hbnd_uStar_k := bdd_diffQuot_patchTestFun_in_cyl hα0 hα1 huStar_gr
    hr htk_slab (hpk_cyl k) (hφ.mono hcl_sub_NI)
  have hlap_k_le :
      nonlocalInfLap α (patchTestFun (uk k) R_r I_r ψk) (xk k) (tk k) ≤
        nonlocalInfLap α (patchTestFun uStar R_r I_r φ) (xk k) (tk k) +
          2 * (|Mk k| / (r / 2) ^ α) := by
    refine nonlocalInfLap_le_of_quot_add_le (by positivity) (fun y hy ↦ ?_)
      hbnd_ψk_both.2 hbnd_uStar_k.1
    have h0_ψk : patchTestFun (uk k) R_r I_r ψk (xk k, tk k) = φ (xk k, tk k) - Mk k := by
      rw [patchTestFun_of_mem (hpk_cyl k)]
    have h0_uStar : patchTestFun uStar R_r I_r φ (xk k, tk k) = φ (xk k, tk k) :=
      patchTestFun_of_mem (hpk_cyl k)
    by_cases hyR : y ∈ R_r
    · have hyRI : (y, tk k) ∈ R_r ×ˢ I_r := ⟨hyR, (hpk_cyl k).2⟩
      rw [patchTestFun_of_mem hyRI, patchTestFun_of_mem hyRI, h0_ψk, h0_uStar]
      have heq_q : (ψk (y, tk k) - (φ (xk k, tk k) - Mk k)) / ‖xk k - y‖ ^ α =
          (φ (y, tk k) - φ (xk k, tk k)) / ‖xk k - y‖ ^ α := by
        dsimp [ψk]; ring
      rw [heq_q]
      linarith [show (0 : ℝ) ≤ |Mk k| / (r / 2) ^ α by positivity]
    · have hyRI : (y, tk k) ∉ R_r ×ˢ I_r := fun h ↦ hyR h.1
      rw [patchTestFun_of_notMem hyRI, patchTestFun_of_notMem hyRI, h0_ψk, h0_uStar]
      have hy_slab : (y, tk k) ∈ parabolicDomain Ω := ⟨trivial, htk_slab⟩
      have huk_le_u : uk k (y, tk k) ≤ u (y, tk k) :=
        le_pointwiseSupFun (s := {(y, tk k)}) (fun w hw _ hq ↦ hq ▸ hgrA w hw y (tk k) htk_slab)
          (hukA k) rfl
      have hu_le_uStar : u (y, tk k) ≤ uStar (y, tk k) := by
        let R := ‖y‖ + 1
        have hpB : (y, tk k) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Set.univ :=
          ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith, trivial⟩
        exact (PDE.le_uscEnvelopeOn (hu_bnd_on_ball R (by positivity))
          ⟨hy_slab, hpB⟩).trans_eq (huStar_eq_ball R hpB).symm
      have huk_le_uStar : uk k (y, tk k) ≤ uStar (y, tk k) := huk_le_u.trans hu_le_uStar
      have hdist_ge : r / 2 ≤ ‖xk k - y‖ := by
        have hx_half : dist (xk k) x₀ < r / 2 := hpk_half.1
        have hy_out : r ≤ dist y x₀ := by
          rw [Metric.mem_ball, not_lt] at hyR; exact hyR
        rw [dist_eq_norm] at hx_half hy_out
        have htri : ‖y - x₀‖ ≤ ‖y - xk k‖ + ‖xk k - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev y (xk k)] at htri
        linarith
      have hrpow_ge : (r / 2) ^ α ≤ ‖xk k - y‖ ^ α :=
        Real.rpow_le_rpow (half_pos hr).le hdist_ge hα0.le
      have hMk_div : Mk k / ‖xk k - y‖ ^ α ≤ |Mk k| / (r / 2) ^ α :=
        (div_le_div_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) α)).trans
          (div_le_div_of_nonneg_left (abs_nonneg _) hr2_pos hrpow_ge)
      have hq_le : (uk k (y, tk k) - φ (xk k, tk k)) / ‖xk k - y‖ ^ α ≤
          (uStar (y, tk k) - φ (xk k, tk k)) / ‖xk k - y‖ ^ α :=
        div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) α)
      have hsplit : (uk k (y, tk k) - (φ (xk k, tk k) - Mk k)) / ‖xk k - y‖ ^ α =
          (uk k (y, tk k) - φ (xk k, tk k)) / ‖xk k - y‖ ^ α + Mk k / ‖xk k - y‖ ^ α := by ring
      linarith
  have hderiv_ψk : deriv (fun t ↦ ψk (xk k, t)) (tk k) = deriv (fun t ↦ φ (xk k, t)) (tk k) := by
    have heq_t : (fun t ↦ ψk (xk k, t)) = fun t ↦ φ (xk k, t) - Mk k := by ext t; simp [ψk]
    rw [heq_t, deriv_sub_const]
  have hbnd_R_0 :=
    bdd_diffQuot_patchTestFun_any hα0 hα1 huStar_gr hr ht₀_slab (hφ.mono hcl_sub_NI)
  have hlap_mono := nonlocalInfLap_patchTestFun_mono_domain hRI_sub_NI (mem_nbhdCyl_self x₀ t₀ hr)
    (fun p hp ↦ by
      by_cases hp0 : p = (x₀, t₀)
      · rw [hp0, heq]
      · exact (hstrict p hp hp0).le)
    hbnd_R_0.2 hSN
  linarith

/-- Lemma 3.1 (supersolution part): Let $\mathcal{A}$ be a nonempty
family of viscosity supersolutions of $\partial_t v - (\mathcal{L}_\infty)^\alpha v = 0$ in
$\Omega$ ($0 < \alpha \le 1$) satisfying a uniform sub-$\alpha$ growth bound on
$\mathbb{R}^n \times [T_0, T]$. Then the lower semicontinuous envelope $v_*$ of
$v(x, t) = \inf_{w \in \mathcal{A}} w(x, t)$ is a viscosity supersolution in $\Omega$. -/
theorem isViscositySupersol_lscEnv_sInf {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {A : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ)} (hA : A.Nonempty)
    (hgrowthA : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
      ∀ w ∈ A, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (timeInf Ω) (timeSup Ω),
        |w (x, t)| ≤ C * (1 + ‖x‖ ^ β))
    (hsupA : ∀ w ∈ A, IsViscositySupersol α Ω 0 w) :
    IsViscositySupersol α Ω 0 (lscEnv Ω (pointwiseInfFun A)) := by
  obtain ⟨C, hC, β, hβ0, hβα, hgrA⟩ := hgrowthA
  let negA : Set (EuclideanSpace ℝ (Fin n) × ℝ → ℝ) := (fun w ↦ -w) '' A
  have hnegA : negA.Nonempty := hA.image _
  have hgrowth_negA : ∃ C > 0, ∃ β, 0 ≤ β ∧ β < α ∧
      ∀ u ∈ negA, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Set.Icc (timeInf Ω) (timeSup Ω),
        |u (x, t)| ≤ C * (1 + ‖x‖ ^ β) := by
    refine ⟨C, hC, β, hβ0, hβα, ?_⟩
    rintro _ ⟨w, hw, rfl⟩ x t ht
    simpa [abs_neg] using hgrA w hw x t ht
  have hsub_negA : ∀ u ∈ negA, IsViscositySubsol α Ω 0 u := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hsupA w hw
    rw [isViscositySupersol_def, neg_zero] at h1
    exact h1
  have hsub := isViscositySubsol_uscEnv_sSup hα0 hα1 hopen hbdd hnegA hgrowth_negA hsub_negA
  have heq_fn : -lscEnv Ω (pointwiseInfFun A) = uscEnv Ω (pointwiseSupFun negA) := by
    ext p
    have h1 : -pointwiseInfFun A = pointwiseSupFun negA := by
      ext q; exact (pointwiseSupFun_neg_image A q).symm
    rw [← h1, uscEnv_neg]
    rfl
  rw [isViscositySupersol_def, neg_zero, heq_fn]
  exact hsub

private lemma isViscositySubsol_sup_touch_left {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub₁ : IsViscositySubsol α Ω 0 u₁)
    (hmax_gr : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) (fun p ↦ max (u₁ p) (u₂ p)))
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hΩ : (x₀, t₀) ∈ Ω)
    {N : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hN : IsOpen N) (hI : IsOpen I) (hxI : (x₀, t₀) ∈ N ×ˢ I) (hsubΩ : N ×ˢ I ⊆ Ω)
    {φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (N ×ˢ I))
    (heq : φ (x₀, t₀) = max (u₁ (x₀, t₀)) (u₂ (x₀, t₀)))
    (hle' : ∀ p ∈ N ×ˢ I, max (u₁ p) (u₂ p) ≤ φ p)
    (h12 : u₂ (x₀, t₀) ≤ u₁ (x₀, t₀))
    (hSN : BddAbove ((fun y ↦ (patchTestFun (fun p ↦ max (u₁ p) (u₂ p)) N I φ (y, t₀) -
      patchTestFun (fun p ↦ max (u₁ p) (u₂ p)) N I φ (x₀, t₀)) / ‖x₀ - y‖ ^ α) ''
        {y | y ≠ x₀})) :
    deriv (fun t ↦ φ (x₀, t)) t₀ -
      nonlocalInfLap α (patchTestFun (fun p ↦ max (u₁ p) (u₂ p)) N I φ) x₀ t₀ ≤ 0 := by
  obtain ⟨r, hr, hcb⟩ := exists_closed_nbhdCyl_subset hN hI hxI
  let R_r := Metric.ball x₀ r
  let I_r := Set.Ioo (t₀ - r) (t₀ + r)
  have hcl : closure (nbhdCyl x₀ t₀ r) ⊆ N ×ˢ I := by
    rw [closure_nbhdCyl_eq x₀ t₀ hr]; exact hcb
  have hRI : R_r ×ˢ I_r ⊆ N ×ˢ I := subset_closure.trans hcl
  have ht₀ : t₀ ∈ Set.Icc (timeInf Ω) (timeSup Ω) := (subset_parabolicDomain hopen hbdd hΩ).2
  have hbnd₁ := bdd_diffQuot_patchTestFun_any hα0 hα1 hsub₁.2.1 hr ht₀ (hφ.mono hcl)
  have hbnd_m := bdd_diffQuot_patchTestFun_any hα0 hα1 hmax_gr hr ht₀ (hφ.mono hcl)
  have hm1 : max (u₁ (x₀, t₀)) (u₂ (x₀, t₀)) = u₁ (x₀, t₀) := max_eq_left h12
  have hsub := hsub₁.2.2 x₀ t₀ hΩ R_r I_r Metric.isOpen_ball isOpen_Ioo
    (mem_nbhdCyl_self x₀ t₀ hr) (hRI.trans hsubΩ) φ (hφ.mono hRI) (heq.trans hm1)
    (fun p hp ↦ (le_max_left _ _).trans (hle' p (hRI hp))) hbnd₁.1
  have hlap₁ : nonlocalInfLap α (patchTestFun u₁ R_r I_r φ) x₀ t₀ ≤
      nonlocalInfLap α (patchTestFun (fun p ↦ max (u₁ p) (u₂ p)) R_r I_r φ) x₀ t₀ := by
    refine nonlocalInfLap_le_of_pointwise_le
      (by rw [patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr),
        patchTestFun_of_mem (mem_nbhdCyl_self x₀ t₀ hr)]) (fun y ↦ ?_) hbnd₁.2 hbnd_m.1
    by_cases hyR : y ∈ R_r
    · rw [patchTestFun_of_mem ⟨hyR, (mem_nbhdCyl_self x₀ t₀ hr).2⟩,
        patchTestFun_of_mem ⟨hyR, (mem_nbhdCyl_self x₀ t₀ hr).2⟩]
    · rw [patchTestFun_of_notMem (fun h ↦ hyR h.1), patchTestFun_of_notMem (fun h ↦ hyR h.1)]
      exact le_max_left _ _
  have hlap₂ := nonlocalInfLap_patchTestFun_mono_domain hRI (mem_nbhdCyl_self x₀ t₀ hr) hle'
    hbnd_m.2 hSN
  linarith

/-- Pointwise maximum of two viscosity subsolutions for the full range $0 < \alpha \le 1$. -/
theorem isViscositySubsol_sup_of_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hsub₁ : IsViscositySubsol α Ω 0 u₁) (hsub₂ : IsViscositySubsol α Ω 0 u₂) :
    IsViscositySubsol α Ω 0 (fun p ↦ max (u₁ p) (u₂ p)) := by
  have hgr : HasSubAlphaGrowth α (timeInf Ω) (timeSup Ω) (fun p ↦ max (u₁ p) (u₂ p)) := by
    obtain ⟨C₁, hC₁_pos, β₁, hβ₁0, hβ₁, hC₁⟩ := hsub₁.2.1
    obtain ⟨C₂, hC₂_pos, β₂, hβ₂0, hβ₂, hC₂⟩ := hsub₂.2.1
    let C := max (max C₁ C₂) 0
    let β := max (max β₁ β₂) 0
    refine ⟨2 * C + 1, by positivity, β, le_max_of_le_left (le_max_of_le_left hβ₁0),
      max_lt (max_lt hβ₁ hβ₂) hα0, fun x t ht ↦ ?_⟩
    have hx_le : 1 + ‖x‖ ^ β₁ ≤ 2 * (1 + ‖x‖ ^ β) ∧ 1 + ‖x‖ ^ β₂ ≤ 2 * (1 + ‖x‖ ^ β) := by
      have h3 : (0 : ℝ) ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) β
      by_cases hx1 : ‖x‖ ≤ 1
      · exact ⟨by linarith [Real.rpow_le_one (norm_nonneg _) hx1 hβ₁0],
          by linarith [Real.rpow_le_one (norm_nonneg _) hx1 hβ₂0]⟩
      · push Not at hx1
        have h1 : ‖x‖ ^ β₁ ≤ ‖x‖ ^ β :=
          Real.rpow_le_rpow_of_exponent_le hx1.le ((le_max_left β₁ β₂).trans (le_max_left _ _))
        have h2 : ‖x‖ ^ β₂ ≤ ‖x‖ ^ β :=
          Real.rpow_le_rpow_of_exponent_le hx1.le ((le_max_right β₁ β₂).trans (le_max_left _ _))
        exact ⟨by linarith, by linarith⟩
    have hxβ0 : (0 : ℝ) ≤ 1 + ‖x‖ ^ β := by linarith [Real.rpow_nonneg (norm_nonneg x) β]
    have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ _)
    have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ _)
    exact abs_max_le_max_abs_abs.trans
      (max_le ((hC₁ x t ht).trans (by nlinarith)) ((hC₂ x t ht).trans (by nlinarith)))
  refine isViscositySubsol_of_strict_touch hα0 hα1 hopen hbdd (hsub₁.1.sup hsub₂.1) hgr
    fun x₀ t₀ hΩ N I hN hI hxI hsubΩ φ hφ heq hstrict hSN ↦ ?_
  have hle' : ∀ p ∈ N ×ˢ I, max (u₁ p) (u₂ p) ≤ φ p := fun p hp ↦
    if hp0 : p = (x₀, t₀) then hp0 ▸ heq.ge else (hstrict p hp hp0).le
  rcases le_total (u₂ (x₀, t₀)) (u₁ (x₀, t₀)) with h12 | h21
  · exact isViscositySubsol_sup_touch_left hα0 hα1 hopen hbdd hsub₁ hgr hΩ hN hI hxI hsubΩ
      hφ heq hle' h12 hSN
  · have hswap : (fun p ↦ max (u₁ p) (u₂ p)) = fun p ↦ max (u₂ p) (u₁ p) := by
      ext p; exact max_comm _ _
    rw [hswap] at hgr hSN ⊢
    exact isViscositySubsol_sup_touch_left hα0 hα1 hopen hbdd hsub₂ hgr hΩ hN hI hxI hsubΩ
      hφ (heq.trans (max_comm _ _)) (fun p hp ↦ (max_comm _ _).trans_le (hle' p hp)) h21 hSN

end StrictMaxAndStability

end Papers.arxiv_2609_11311
