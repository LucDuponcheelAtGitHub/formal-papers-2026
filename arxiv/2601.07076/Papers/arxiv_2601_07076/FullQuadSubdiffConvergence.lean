module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, "Primal-Dual
   algorithms for Abstract convex functions with respect to quadratic functions",
   arXiv:2601.07076, https://arxiv.org/abs/2601.07076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07076.FullQuadSubdiffPrimalDual

/-!
# Convergence of Fully `\Phi_{lsc}^\mathbb{R}`-Subdifferential Primal-Dual Algorithm

Formalization of Theorem 4.3(iii) from Section 4.2 of Bednarczuk and Tran, *Primal-Dual algorithms
for Abstract convex functions with respect to quadratic functions* (`arXiv:2601.07076v1`, lines
1133–1137), together with a counterexample showing that `(WithLp.ofLp (φ (N + 1))).1 ≤
  (WithLp.ofLp ψ).1` cannot be omitted in Theorem 4.3(i), and a non-vacuity witness for
Theorem 4.3(iii).

## Main declarations

* `Papers.arxiv_2601_07076.alg3_tendsto_saddle`: Theorem 4.3(iii), finite-dimensional
  convergence of Algorithm 3 iterates to a saddle/KKT point
  (without assuming `(WithLp.ofLp (φ n)).1 ≤ (WithLp.ofLp φStar).1`).
* `Papers.arxiv_2601_07076.exists_alg3_nontrivial_witness`: concrete non-vacuity witness for
  `alg3_tendsto_saddle` with strictly moving dual iterates `φ 0 ≠ φ 1`.
* `Papers.arxiv_2601_07076.exists_alg3_sum_ineq_false_of_gt`: counterexample showing Theorem
  4.3(i) fails when `(WithLp.ofLp (φ (N + 1))).1 > (WithLp.ofLp ψ).1`.

## Source correspondence

Read against `main_v2.tex` (1133–1137):
* `\label{thm: pd full lsc prox convergence v1}` (iii): `alg3_tendsto_saddle`,
  `exists_alg3_nontrivial_witness`, `exists_alg3_sum_ineq_false_of_gt`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2601_07076

/-! ### Theorem 4.3(iii): Finite-dimensional convergence to a saddle / KKT point -/

section Theorem4_3_iii

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma continuous_withLp_fst :
    Continuous (fun ψ : WithLp 2 (ℝ × X) ↦ (WithLp.ofLp ψ).1) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).continuous

private lemma continuous_withLp_snd :
    Continuous (fun ψ : WithLp 2 (ℝ × X) ↦ (WithLp.ofLp ψ).2) :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).continuous

private lemma continuous_withLp_toLp :
    Continuous (fun p : ℝ × X ↦ (WithLp.toLp 2 p : WithLp 2 (ℝ × X))) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).symm.continuous

private lemma add_le_of_lowerSemicontinuous_tendsto {E : Type*} [TopologicalSpace E]
    {h : E → EReal} (hlsc : LowerSemicontinuous h) (hbot : ∀ z, h z ≠ ⊥)
    {u : ℕ → E} {uHat : E} (hu : Tendsto u atTop (𝓝 uHat)) {d : ℕ → ℝ} {dHat : ℝ}
    (hd : Tendsto d atTop (𝓝 dHat)) {w : E} (hbound : ∀ k : ℕ, h (u k) + (d k : EReal) ≤ h w) :
    h uHat + (dHat : EReal) ≤ h w := by
  rcases eq_or_ne (h w) ⊤ with hw | hw
  · rw [hw]; exact le_top
  obtain ⟨r, hr⟩ : ∃ r : ℝ, h w = (r : EReal) := ⟨(h w).toReal, (EReal.coe_toReal hw (hbot w)).symm⟩
  have hle_real (k : ℕ) : h (u k) ≤ ((r - d k : ℝ) : EReal) := by
    have hk := hbound k; rw [hr] at hk
    rcases eq_or_ne (h (u k)) ⊤ with huk | huk
    · rw [huk, EReal.top_add_coe, top_le_iff] at hk; exact absurd hk (EReal.coe_ne_top r)
    · rw [← EReal.coe_toReal huk (hbot (u k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
      rw [← EReal.coe_toReal huk (hbot (u k)), EReal.coe_le_coe_iff]; linarith
  have hle_lim : h uHat ≤ ((r - dHat : ℝ) : EReal) := by
    by_contra! hgt
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    obtain ⟨k, hk1, hk2⟩ := ((hu.eventually ((hlsc.isOpen_preimage (t : EReal)).mem_nhds ht2)).and
      ((tendsto_const_nhds.sub hd).eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.1 ht1)))).exists
    exact not_lt_of_ge (hle_real k) (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hk2.le) hk1)
  have hu_top : h uHat ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_lim
  rw [hr, ← EReal.coe_toReal hu_top (hbot uHat), ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [← EReal.coe_toReal hu_top (hbot uHat), EReal.coe_le_coe_iff] at hle_lim; linarith

private lemma tendsto_zero_of_sum_nonneg_le {s : ℕ → ℝ} {C : ℝ}
    (hs_nn : ∀ n : ℕ, 0 ≤ s n) (hsum : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), s n ≤ C) :
    Tendsto s atTop (𝓝 0) :=
  (summable_of_sum_range_le (c := max C 0) hs_nn fun N ↦ by
    cases N with
    | zero => simp
    | succ M => exact (hsum M).trans (le_max_left C 0)).tendsto_atTop_zero

private lemma tendsto_zero_of_Ico_sum_nonneg_le {s : ℕ → ℝ} {m : ℕ} {C : ℝ}
    (hs_nn : ∀ n : ℕ, 0 ≤ s n) (hsum : ∀ N ≥ m, ∑ i ∈ Finset.Ico m (N + 1), s i ≤ C) :
    Tendsto s atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat m]
  refine tendsto_zero_of_sum_nonneg_le (C := C) (fun k ↦ hs_nn (k + m)) fun K ↦ ?_
  have h1 := hsum (m + K) (Nat.le_add_right m K)
  rw [Finset.sum_Ico_eq_sum_range, show m + K + 1 - m = K + 1 by omega] at h1
  simpa [Nat.add_comm m] using h1

private lemma alg3_cluster_kkt
    {f g : X → EReal} {τ σ : ℝ} (hf_lsc : LowerSemicontinuous f)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {xStar : X} {φStar : WithLp 2 (ℝ × X)} (hsad : IsAlg3Saddle f g xStar φStar)
    (hσ : 0 < σ) {B R : ℝ} (hB : ∀ n, |aBar n| ≤ B) (hR : ∀ n, ‖x n‖ ≤ R ∧ ‖φ n‖ ≤ R)
    (haBar_diff : Tendsto (fun n ↦ aBar n - aBar (n + 1)) atTop (𝓝 0))
    (hx_diff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0))
    (hφ_diff : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop (𝓝 0))
    (halg : IsAlg3Seq f g τ σ x φ aBar) {κ : ℕ → ℕ} (hκ_mono : StrictMono κ)
    {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hx_sub : Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xHat))
    (hφ_sub : Tendsto (fun k ↦ φ (κ k)) atTop (𝓝 φHat)) :
    -φHat ∈ quadSubdifferential f xHat ∧ xHat ∈ primalSubdifferential (quadConjugate g) φHat := by
  have hf := halg.isProper_primal; have hgStar := halg.isProper_quadConjugate
  have hx_sub1 : Tendsto (fun k ↦ x (κ k + 1)) atTop (𝓝 xHat) := by
    simpa only [Function.comp_def, add_sub_cancel, add_zero] using
      hx_sub.add (hx_diff.comp hκ_mono.tendsto_atTop)
  have hφ_sub1 : Tendsto (fun k ↦ φ (κ k + 1)) atTop (𝓝 φHat) := by
    simpa only [Function.comp_def, add_sub_cancel, add_zero] using
      hφ_sub.add (hφ_diff.comp hκ_mono.tendsto_atTop)
  have hx_prev_zero : Tendsto (fun n ↦ Nat.casesOn n (x 0) x - x n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h : Tendsto (fun n ↦ Nat.casesOn (n + 1) (x 0) x - x (n + 1)) atTop (𝓝 (-0)) :=
      hx_diff.neg.congr fun n ↦ by dsimp only; abel
    simpa only [neg_zero] using h
  have hx_prev_sub : Tendsto (fun k ↦ Nat.casesOn (κ k) (x 0) x) atTop (𝓝 xHat) := by
    simpa only [zero_add] using
      ((hx_prev_zero.comp hκ_mono.tendsto_atTop).add hx_sub).congr fun k ↦ by dsimp; abel
  have hlift_cont : Continuous (quadLift (X := X)) :=
    continuous_withLp_toLp.comp ((continuous_norm.pow 2).neg.prodMk continuous_id')
  have hlift_sub : Tendsto (fun k ↦ (2 : ℝ) • quadLift (x (κ k)) -
      quadLift (Nat.casesOn (κ k) (x 0) x)) atTop (𝓝 (quadLift xHat)) := by
    have h := ((hlift_cont.continuousAt.tendsto.comp hx_sub).const_smul (2 : ℝ)).sub
      (hlift_cont.continuousAt.tendsto.comp hx_prev_sub)
    rw [two_smul, add_sub_cancel_right] at h
    exact h
  have hu_diff : Tendsto (fun n ↦ (WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2)
      atTop (𝓝 0) := by
    have h := (continuous_withLp_snd.continuousAt.tendsto.comp hφ_diff).neg.congr fun n ↦ by
      change -((WithLp.ofLp (φ (n + 1) - φ n)).2) = _
      rw [WithLp.ofLp_sub, Prod.snd_sub, neg_sub]
    simpa only [WithLp.ofLp_zero, Prod.snd_zero, neg_zero] using h
  have hw_sub : Tendsto (fun k ↦ τ⁻¹ • ((WithLp.ofLp (φ (κ k))).2 -
      (WithLp.ofLp (φ (κ k + 1))).2)) atTop (𝓝 0) := by
    have h := (hu_diff.comp hκ_mono.tendsto_atTop).const_smul τ⁻¹
    rw [smul_zero] at h
    exact h
  have hq_cont : ∀ w : X, Continuous (fun ψ : WithLp 2 (ℝ × X) ↦ quadEval ψ w) := fun w ↦ by
    simpa only [quadEval_eq_inner] using
      (continuous_id' (X := WithLp 2 (ℝ × X))).inner continuous_const
  have hq_cont_pair : Continuous (fun p : WithLp 2 (ℝ × X) × X ↦ quadEval p.1 p.2) := by
    have h : (fun p : WithLp 2 (ℝ × X) × X ↦ quadEval p.1 p.2) =
        fun p ↦ ⟪p.1, (quadLift ∘ Prod.snd) p⟫_ℝ :=
      funext fun p ↦ quadEval_eq_inner p.1 p.2
    rw [h]
    exact continuous_fst.inner (hlift_cont.comp continuous_snd)
  have hdual_lsc (ψ : WithLp 2 (ℝ × X)) :
      quadConjugate g φHat + ((quadEval ψ xHat - quadEval φHat xHat : ℝ) : EReal) ≤
        quadConjugate g ψ := by
    let lift_seq : ℕ → WithLp 2 (ℝ × X) := fun k ↦
      (2 : ℝ) • quadLift (x (κ k)) - quadLift (Nat.casesOn (κ k) (x 0) x)
    let w_seq : ℕ → X := fun k ↦
      τ⁻¹ • ((WithLp.ofLp (φ (κ k))).2 - (WithLp.ofLp (φ (κ k + 1))).2)
    have hd_lim : Tendsto
        (fun k ↦ quadEval ψ (w_seq k) - quadEval (φ (κ k + 1)) (w_seq k) +
          ⟪ψ - φ (κ k + 1), lift_seq k⟫_ℝ)
        atTop (𝓝 (quadEval ψ xHat - quadEval φHat xHat)) := by
      have h1 : Tendsto (fun k ↦ quadEval ψ (w_seq k)) atTop (𝓝 0) := by
        have ht := (hq_cont_pair.comp
          ((continuous_const (y := ψ)).prodMk continuous_id')).tendsto (0 : X)
        simp only [Function.comp_def, quadEval_apply_zero] at ht
        exact ht.comp hw_sub
      have h2 : Tendsto (fun k ↦ quadEval (φ (κ k + 1)) (w_seq k)) atTop (𝓝 0) := by
        have ht := hq_cont_pair.continuousAt.tendsto (x := (φHat, (0 : X)))
        rw [quadEval_apply_zero] at ht
        exact ht.comp (hφ_sub1.prodMk_nhds hw_sub)
      have h3 : Tendsto (fun k ↦ ⟪ψ - φ (κ k + 1), lift_seq k⟫_ℝ) atTop
          (𝓝 (quadEval ψ xHat - quadEval φHat xHat)) := by
        have ht := Filter.Tendsto.inner (𝕜 := ℝ)
          ((tendsto_const_nhds (x := ψ)).sub hφ_sub1) hlift_sub
        rw [← quadEval_eq_inner, quadEval_sub] at ht
        exact ht
      simpa only [sub_zero, zero_add] using (h1.sub h2).add h3
    refine add_le_of_lowerSemicontinuous_tendsto (lowerSemicontinuous_quadConjugate g)
      hgStar.ne_bot hφ_sub1 hd_lim fun k ↦ ?_
    have hsub := (mem_primalSubdifferential_iff.1 (halg.1 (κ k))).2.2 ψ
    rcases eq_or_ne (quadConjugate g ψ) ⊤ with hψ_top | hψ_top
    · rw [hψ_top]; exact le_top
    · have hφ1_top := alg3_dual_succ_ne_top halg (κ k)
      have h1 : quadConjugate g (φ (κ k + 1)) - ((⟪φ (κ k + 1), lift_seq k⟫_ℝ : ℝ) : EReal) =
          (((quadConjugate g (φ (κ k + 1))).toReal - ⟪φ (κ k + 1), lift_seq k⟫_ℝ : ℝ) : EReal) := by
        conv_lhs => lhs; rw [← EReal.coe_toReal hφ1_top (hgStar.ne_bot _)]
        rw [← EReal.coe_sub]
      have h2 : quadConjugate g ψ - ((⟪ψ, lift_seq k⟫_ℝ : ℝ) : EReal) =
          (((quadConjugate g ψ).toReal - ⟪ψ, lift_seq k⟫_ℝ : ℝ) : EReal) := by
        conv_lhs => lhs; rw [← EReal.coe_toReal hψ_top (hgStar.ne_bot ψ)]
        rw [← EReal.coe_sub]
      change quadConjugate g (φ (κ k + 1)) - ((⟪φ (κ k + 1), lift_seq k⟫_ℝ : ℝ) : EReal) +
          ((quadEval ψ (w_seq k) - quadEval (φ (κ k + 1)) (w_seq k) : ℝ) : EReal) ≤
        quadConjugate g ψ - ((⟪ψ, lift_seq k⟫_ℝ : ℝ) : EReal) at hsub
      rw [h1, h2, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      rw [← EReal.coe_toReal hφ1_top (hgStar.ne_bot _),
        ← EReal.coe_toReal hψ_top (hgStar.ne_bot ψ), ← EReal.coe_add, EReal.coe_le_coe_iff,
        inner_sub_left]
      linarith only [hsub]
  have hφHat_top : quadConjugate g φHat ≠ ⊤ := fun htop ↦ by
    have h := hdual_lsc φStar; rw [htop, EReal.top_add_coe] at h; exact hsad.2.1 (top_le_iff.1 h)
  let ξ : ℕ → WithLp 2 (ℝ × X) := fun k ↦
    WithLp.toLp 2 (aBar (κ k), (σ⁻¹ + 2 * aBar (κ k)) • x (κ k)) -
      WithLp.toLp 2 (aBar (κ k + 1), (σ⁻¹ + 2 * aBar (κ k + 1)) • x (κ k + 1))
  have hcoeff : Tendsto (fun k ↦ (σ⁻¹ + 2 * aBar (κ k)) • x (κ k) -
      (σ⁻¹ + 2 * aBar (κ k + 1)) • x (κ k + 1)) atTop (𝓝 (0 : X)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa only [Function.comp_def, mul_zero, zero_mul, abs_zero, add_zero, norm_sub_rev] using
        ((tendsto_norm_zero.comp (hx_diff.comp hκ_mono.tendsto_atTop)).const_mul
          (σ⁻¹ + 2 * B)).add (((continuous_abs.continuousAt.tendsto.comp
          (haBar_diff.comp hκ_mono.tendsto_atTop)).const_mul 2).mul_const R))
    rw [show (σ⁻¹ + 2 * aBar (κ k)) • x (κ k) - (σ⁻¹ + 2 * aBar (κ k + 1)) • x (κ k + 1) =
        (σ⁻¹ + 2 * aBar (κ k)) • (x (κ k) - x (κ k + 1)) +
          (2 * (aBar (κ k) - aBar (κ k + 1))) • x (κ k + 1) by module]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
        (by rw [abs_of_pos (inv_pos.2 hσ), abs_mul, abs_of_pos zero_lt_two]; linarith [hB (κ k)]))
        (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (hR (κ k + 1)).1 (by positivity)
  have hξ_zero : Tendsto ξ atTop (𝓝 0) := by
    have hξ_eq : ∀ k, WithLp.toLp 2 (aBar (κ k) - aBar (κ k + 1),
        (σ⁻¹ + 2 * aBar (κ k)) • x (κ k) - (σ⁻¹ + 2 * aBar (κ k + 1)) • x (κ k + 1)) = ξ k :=
      fun k ↦ by apply WithLp.ofLp_injective; rfl
    have h := (continuous_withLp_toLp.continuousAt.tendsto.comp
      ((haBar_diff.comp hκ_mono.tendsto_atTop).prodMk_nhds hcoeff)).congr fun k ↦ hξ_eq k
    simpa only [← Prod.zero_eq_mk, WithLp.toLp_zero] using h
  have hprimal_lsc (z : X) :
      f xHat + ((quadEval (-φHat) z - quadEval (-φHat) xHat : ℝ) : EReal) ≤ f z := by
    have hd_lim : Tendsto
        (fun k ↦ quadEval (ξ k - φ (κ k + 1)) z - quadEval (ξ k - φ (κ k + 1)) (x (κ k + 1)))
        atTop (𝓝 (quadEval (-φHat) z - quadEval (-φHat) xHat)) := by
      have hdiff : Tendsto (fun k ↦ ξ k - φ (κ k + 1)) atTop (𝓝 (-φHat)) := by
        simpa only [zero_sub] using hξ_zero.sub hφ_sub1
      have ht1 := (hq_cont z).continuousAt.tendsto.comp hdiff
      have ht2 := hq_cont_pair.continuousAt.tendsto.comp (hdiff.prodMk_nhds hx_sub1)
      exact ht1.sub ht2
    refine add_le_of_lowerSemicontinuous_tendsto hf_lsc hf.ne_bot hx_sub1 hd_lim fun k ↦ ?_
    exact (mem_quadSubdifferential_iff.1 (halg.2.2.2 (κ k))).2.2 z
  have hxHat_top : f xHat ≠ ⊤ := fun htop ↦ by
    have h := hprimal_lsc xStar; rw [htop, EReal.top_add_coe] at h; exact hsad.1 (top_le_iff.1 h)
  exact ⟨⟨hf.ne_bot xHat, hxHat_top, hprimal_lsc⟩, ⟨hgStar.ne_bot φHat, hφHat_top, hdual_lsc⟩⟩

private lemma alg3_cluster_dist_lt
    {f g : X → EReal} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hστ : σ * τ < 1) (hτστ : τ * Real.sqrt (σ * τ) < 1)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {B c R : ℝ} (hB : ∀ n, |aBar n| ≤ B) (hc_pos : 0 < c)
    (hc : ∀ n, Real.sqrt (σ * τ) + c ≤ 1 + 2 * σ * aBar n)
    (hx_step : ∀ n : ℕ,
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ) ≥ 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2)
    (hu_step : ∀ n : ℕ,
      τ⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 ≥
        Real.sqrt (σ * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2)
    (hR : ∀ n, ‖x n‖ ≤ R ∧ ‖φ n‖ ≤ R)
    (halg : IsAlg3Seq f g τ σ x φ aBar) {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hsad_hat : IsAlg3Saddle f g xHat φHat)
    (ha_hat_upper : ∀ m : ℕ, (WithLp.ofLp (φ m)).1 ≤ (WithLp.ofLp φHat).1)
    {ε : ℝ} (hε : 0 < ε) {m N : ℕ} (hm : m ≤ N)
    (htail_lt : (1 / (2 * σ) + B) * ‖xHat - x m‖ ^ 2 +
        1 / (2 * τ ^ 2) * ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1) ^ 2 +
        1 / (2 * τ) * ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ m)).2‖ ^ 2 +
        |(WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1| * (2 * R * ‖alg3Prev x m - x m‖) +
        ‖(WithLp.ofLp (φ m)).2 - (WithLp.ofLp φHat).2‖ * ‖alg3Prev x m - x m‖ +
        Real.sqrt (σ * τ) / (2 * σ) * (2 * R * ‖alg3Prev x m - x m‖) ^ 2 +
        Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x m - x m‖ ^ 2 <
      min (c / (2 * σ)) (min ((1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2))
        ((1 - Real.sqrt (σ * τ)) / (2 * τ))) * (ε / 2) ^ 2) :
    ‖x (N + 1) - xHat‖ < ε ∧ ‖φ (N + 1) - φHat‖ < ε := by
  have hsqrt_lt : Real.sqrt (σ * τ) < 1 := alg3_sqrt_mul_lt_one hτ hσ hστ
  have hcx_pos : 0 < c / (2 * σ) := by positivity
  have hca_pos : 0 < (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) :=
    div_pos (sub_pos.2 hτστ) (by positivity)
  have hcu_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) :=
    div_pos (sub_pos.2 hsqrt_lt) (by positivity)
  set cm := min (c / (2 * σ)) (min ((1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2))
    ((1 - Real.sqrt (σ * τ)) / (2 * τ)))
  have hcm : 0 < cm := lt_min hcx_pos (lt_min hca_pos hcu_pos)
  have hR0 : 0 ≤ R := (norm_nonneg (x 0)).trans (hR 0).1
  have hIco := alg3_Ico_lagrangian_sum_toReal_le hτ hσ halg hsad_hat.1 hsad_hat.2.1
    hm (ha_hat_upper (N + 1))
  have hgap : ∑ i ∈ Finset.Ico m (N + 1),
      ((alg3Lagrangian f g xHat (φ (i + 1))).toReal -
        (alg3Lagrangian f g (x (i + 1)) φHat).toReal) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ alg3_saddle_gap_toReal_nonpos halg hsad_hat i
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1), alg3StepDiss τ σ x φ aBar i := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have h1 := x_step_dissipation_nonneg hτ hσ _ _ (hx_step i)
    have h2 := u_step_dissipation_nonneg hτ hσ (hu_step i)
    rw [alg3StepDiss_apply]
    linarith [show 0 ≤ Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
          (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 by positivity,
      mul_nonneg hcu_pos.le (sq_nonneg ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖)]
  have hbnd_sq : 0 ≤ Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
        (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 := by positivity
  have hprev_norm : ‖alg3Prev x m‖ ≤ R := by
    cases hm0 : m with
    | zero => rw [alg3Prev_zero]; exact (hR 0).1
    | succ k => rw [alg3Prev_succ]; exact (hR k).1
  have hnsq_diff : |‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2| ≤ 2 * R * ‖alg3Prev x m - x m‖ := by
    rw [show ‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2 =
        (‖x m‖ + ‖alg3Prev x m‖) * (‖x m‖ - ‖alg3Prev x m‖) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [(hR m).1, hprev_norm])
      ((abs_norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)) (abs_nonneg _) (by positivity)
  have hfc_bd : quadEval (φ m - φHat) (x m) - quadEval (φ m - φHat) (alg3Prev x m) ≤
      |(WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1| * (2 * R * ‖alg3Prev x m - x m‖) +
        ‖(WithLp.ofLp (φ m)).2 - (WithLp.ofLp φHat).2‖ * ‖alg3Prev x m - x m‖ := by
    have hid : quadEval (φ m - φHat) (x m) - quadEval (φ m - φHat) (alg3Prev x m) =
        ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1) * (‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2) +
          ⟪(WithLp.ofLp (φ m)).2 - (WithLp.ofLp φHat).2, x m - alg3Prev x m⟫_ℝ := by
      rw [quadEval_sub, quadEval_sub]
      simp only [quadEval_apply, inner_sub_left, inner_sub_right]; ring
    rw [hid]
    have h1 : ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1) *
          (‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2) ≤
        |(WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1| * (2 * R * ‖alg3Prev x m - x m‖) :=
      calc ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1) * (‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2)
          ≤ |((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1) *
              (‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2)| := le_abs_self _
        _ = |(WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1| *
              |‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2| := abs_mul _ _
        _ ≤ |(WithLp.ofLp φHat).1 - (WithLp.ofLp (φ m)).1| *
              (2 * R * ‖alg3Prev x m - x m‖) := mul_le_mul_of_nonneg_left hnsq_diff (abs_nonneg _)
    have h2 : ⟪(WithLp.ofLp (φ m)).2 - (WithLp.ofLp φHat).2, x m - alg3Prev x m⟫_ℝ ≤
        ‖(WithLp.ofLp (φ m)).2 - (WithLp.ofLp φHat).2‖ * ‖alg3Prev x m - x m‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_sub_rev (x m)]))
    linarith only [h1, h2]
  have hdx_bd : Real.sqrt (σ * τ) / (2 * σ) * (‖alg3Prev x m‖ ^ 2 - ‖x m‖ ^ 2) ^ 2 ≤
      Real.sqrt (σ * τ) / (2 * σ) * (2 * R * ‖alg3Prev x m - x m‖) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show (‖alg3Prev x m‖ ^ 2 - ‖x m‖ ^ 2) ^ 2 =
        |‖x m‖ ^ 2 - ‖alg3Prev x m‖ ^ 2| ^ 2 by rw [sq_abs]; ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hnsq_diff 2
  have ha_bd1 : (1 / (2 * σ) + aBar m) * ‖xHat - x m‖ ^ 2 ≤
      (1 / (2 * σ) + B) * ‖xHat - x m‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [(abs_le.1 (hB m)).2]) (sq_nonneg _)
  have ha_bd2 : c / (2 * σ) * ‖xHat - x (N + 1)‖ ^ 2 ≤
      (1 / (2 * σ) + aBar (N + 1)) * ‖xHat - x (N + 1)‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h0 : 0 ≤ Real.sqrt (σ * τ) := Real.sqrt_nonneg _
    rw [show 1 / (2 * σ) + aBar (N + 1) = (1 + 2 * σ * aBar (N + 1)) / (2 * σ) by
      field_simp [hσ.ne']]
    exact div_le_div_of_nonneg_right (by linarith only [hc (N + 1), h0]) (by positivity)
  have hsum_lt : c / (2 * σ) * ‖xHat - x (N + 1)‖ ^ 2 +
      (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
        ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 < cm * (ε / 2) ^ 2 := by
    linarith only [hIco, hgap, hsum_nn, hbnd_sq, hfc_bd, hdx_bd, ha_bd1, ha_bd2, htail_lt]
  have hm1 : cm ≤ c / (2 * σ) := min_le_left _ _
  have hm2 : cm ≤ (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : cm ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hx_lt : ‖x (N + 1) - xHat‖ < ε / 2 := by
    rw [norm_sub_rev]
    have h1 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖xHat - x (N + 1)‖)
    have h2 : 0 ≤ (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
        ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 := by positivity
    have h3 : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le
      ((mul_lt_mul_iff_right₀ hcm).1 (by linarith only [h1, h2, h3, hsum_lt]))
  have ha_lt : |(WithLp.ofLp (φ (N + 1))).1 - (WithLp.ofLp φHat).1| < ε / 2 := by
    rw [abs_sub_comm]
    have h1 := mul_le_mul_of_nonneg_right hm2
      (sq_nonneg ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1))
    have h2 : 0 ≤ c / (2 * σ) * ‖xHat - x (N + 1)‖ ^ 2 := by positivity
    have h3 : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 := by positivity
    rw [← sq_abs ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1)] at h1 hsum_lt
    exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le
      ((mul_lt_mul_iff_right₀ hcm).1 (by linarith only [h1, h2, h3, hsum_lt]))
  have hu_lt : ‖(WithLp.ofLp (φ (N + 1))).2 - (WithLp.ofLp φHat).2‖ < ε / 2 := by
    rw [norm_sub_rev]
    have h1 := mul_le_mul_of_nonneg_right hm3
      (sq_nonneg ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ (N + 1))).2‖)
    have h2 : 0 ≤ c / (2 * σ) * ‖xHat - x (N + 1)‖ ^ 2 := by positivity
    have h3 : 0 ≤ (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
        ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le
      ((mul_lt_mul_iff_right₀ hcm).1 (by linarith only [h1, h2, h3, hsum_lt]))
  have hφ_lt : ‖φ (N + 1) - φHat‖ < ε := by
    have ha_nn : 0 ≤ |(WithLp.ofLp (φ (N + 1))).1 - (WithLp.ofLp φHat).1| := abs_nonneg _
    have hu_nn : 0 ≤ ‖(WithLp.ofLp (φ (N + 1))).2 - (WithLp.ofLp φHat).2‖ := norm_nonneg _
    have hsq : ‖φ (N + 1) - φHat‖ ^ 2 < ε ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
      have hsum_sq : |(φ (N + 1) - φHat).fst| ^ 2 + ‖(φ (N + 1) - φHat).snd‖ ^ 2 ≤
          (|(WithLp.ofLp (φ (N + 1))).1 - (WithLp.ofLp φHat).1| +
            ‖(WithLp.ofLp (φ (N + 1))).2 - (WithLp.ofLp φHat).2‖) ^ 2 := by
        change |(WithLp.ofLp (φ (N + 1))).1 - (WithLp.ofLp φHat).1| ^ 2 +
          ‖(WithLp.ofLp (φ (N + 1))).2 - (WithLp.ofLp φHat).2‖ ^ 2 ≤ _
        rw [add_sq]
        linarith only [mul_nonneg ha_nn hu_nn]
      exact hsum_sq.trans_lt
        (pow_lt_pow_left₀ (by linarith only [ha_lt, hu_lt]) (add_nonneg ha_nn hu_nn) two_ne_zero)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  exact ⟨hx_lt.trans (half_lt_self hε), hφ_lt⟩

private lemma alg3_tendsto_of_cluster_saddle
    {f g : X → EReal} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hστ : σ * τ < 1) (hτστ : τ * Real.sqrt (σ * τ) < 1)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {B c R : ℝ} (hB : ∀ n, |aBar n| ≤ B) (hc_pos : 0 < c)
    (hc : ∀ n, Real.sqrt (σ * τ) + c ≤ 1 + 2 * σ * aBar n)
    (hx_step : ∀ n : ℕ,
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ) ≥ 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2)
    (hu_step : ∀ n : ℕ,
      τ⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 ≥
        Real.sqrt (σ * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2)
    (hR : ∀ n, ‖x n‖ ≤ R ∧ ‖φ n‖ ≤ R)
    (halg : IsAlg3Seq f g τ σ x φ aBar) {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hsad_hat : IsAlg3Saddle f g xHat φHat) {κ : ℕ → ℕ} (hκ_mono : StrictMono κ)
    (hx_sub : Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xHat))
    (hφ_sub : Tendsto (fun k ↦ φ (κ k)) atTop (𝓝 φHat))
    (hx_prev_zero : Tendsto (fun n ↦ alg3Prev x n - x n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xHat) ∧ Tendsto φ atTop (𝓝 φHat) := by
  have ha_sub : Tendsto (fun k ↦ (WithLp.ofLp (φ (κ k))).1) atTop (𝓝 (WithLp.ofLp φHat).1) :=
    continuous_withLp_fst.continuousAt.tendsto.comp hφ_sub
  have hu_sub : Tendsto (fun k ↦ (WithLp.ofLp (φ (κ k))).2) atTop (𝓝 (WithLp.ofLp φHat).2) :=
    continuous_withLp_snd.continuousAt.tendsto.comp hφ_sub
  have ha_hat_upper : ∀ m : ℕ, (WithLp.ofLp (φ m)).1 ≤ (WithLp.ofLp φHat).1 := fun m ↦
    (halg.monotone_fst (hκ_mono.id_le m)).trans
      ((halg.monotone_fst.comp hκ_mono.monotone).ge_of_tendsto ha_sub m)
  have hsqrt_lt : Real.sqrt (σ * τ) < 1 := alg3_sqrt_mul_lt_one hτ hσ hστ
  have hcx_pos : 0 < c / (2 * σ) := by positivity
  have hca_pos : 0 < (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) :=
    div_pos (sub_pos.2 hτστ) (by positivity)
  have hcu_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) :=
    div_pos (sub_pos.2 hsqrt_lt) (by positivity)
  set cm := min (c / (2 * σ)) (min ((1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2))
    ((1 - Real.sqrt (σ * τ)) / (2 * τ)))
  have hcm : 0 < cm := lt_min hcx_pos (lt_min hca_pos hcu_pos)
  have hp_norm : Tendsto (fun k ↦ ‖alg3Prev x (κ k) - x (κ k)‖) atTop (𝓝 0) :=
    tendsto_norm_zero.comp (hx_prev_zero.comp hκ_mono.tendsto_atTop)
  let tail : ℕ → ℝ := fun k ↦
    (1 / (2 * σ) + B) * ‖xHat - x (κ k)‖ ^ 2 +
      1 / (2 * τ ^ 2) * ((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (κ k))).1) ^ 2 +
      1 / (2 * τ) * ‖(WithLp.ofLp φHat).2 - (WithLp.ofLp (φ (κ k))).2‖ ^ 2 +
      |(WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (κ k))).1| *
        (2 * R * ‖alg3Prev x (κ k) - x (κ k)‖) +
      ‖(WithLp.ofLp (φ (κ k))).2 - (WithLp.ofLp φHat).2‖ *
        ‖alg3Prev x (κ k) - x (κ k)‖ +
      Real.sqrt (σ * τ) / (2 * σ) * (2 * R * ‖alg3Prev x (κ k) - x (κ k)‖) ^ 2 +
      Real.sqrt (σ * τ) / (2 * σ) * ‖alg3Prev x (κ k) - x (κ k)‖ ^ 2
  have htail : Tendsto tail atTop (𝓝 0) := by
    have ht1 := (((tendsto_const_nhds (x := xHat)).sub hx_sub).norm.pow 2).const_mul
      (1 / (2 * σ) + B)
    have ht2 := (((tendsto_const_nhds (x := (WithLp.ofLp φHat).1)).sub ha_sub).pow 2).const_mul
      (1 / (2 * τ ^ 2))
    have ht3 := (((tendsto_const_nhds (x := (WithLp.ofLp φHat).2)).sub hu_sub).norm.pow 2).const_mul
      (1 / (2 * τ))
    have ht4 := ((tendsto_const_nhds (x := (WithLp.ofLp φHat).1)).sub ha_sub).abs.mul
      (hp_norm.const_mul (2 * R))
    have ht5 := (hu_sub.sub (tendsto_const_nhds (x := (WithLp.ofLp φHat).2))).norm.mul hp_norm
    have ht6 := ((hp_norm.const_mul (2 * R)).pow 2).const_mul (Real.sqrt (σ * τ) / (2 * σ))
    have ht7 := (hp_norm.pow 2).const_mul (Real.sqrt (σ * τ) / (2 * σ))
    simpa only [tail, sub_self, norm_zero, abs_zero, zero_pow two_ne_zero, mul_zero,
      zero_mul, add_zero] using (((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7
  have hconv : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ‖x n - xHat‖ < ε ∧ ‖φ n - φHat‖ < ε := fun ε hε ↦ by
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 htail (cm * (ε / 2) ^ 2)
      (mul_pos hcm (sq_pos_of_pos (half_pos hε)))
    specialize hk k le_rfl
    have htail_nn : 0 ≤ tail k := by
      have hB0 : 0 ≤ B := (abs_nonneg (aBar 0)).trans (hB 0)
      have hR0 : 0 ≤ R := (norm_nonneg (x 0)).trans (hR 0).1
      dsimp only [tail]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nn] at hk
    refine ⟨κ k + 1, fun n hn ↦ ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    exact alg3_cluster_dist_lt hτ hσ hστ hτστ hB hc_pos hc hx_step hu_step hR halg hsad_hat
      ha_hat_upper hε (by omega : κ k ≤ N) hk
  refine ⟨?_, ?_⟩ <;> rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop] <;>
    intro ε hε <;> obtain ⟨N₀, hN₀⟩ := hconv ε hε
  · exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN₀ n hn).1⟩
  · exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN₀ n hn).2⟩

/-- **Theorem 4.3(iii)**: in finite dimension, under `LowerSemicontinuous f`, `TauCeti.IsProper g`,
existence of a saddle point `(xStar, φStar)`, `0 < τ`, `0 < σ`, `σ * τ < 1`,
`τ * Real.sqrt (σ * τ) < 1`, the step-size conditions `\eqref{eq: alg2 ass boundedness v1}`,
boundedness of `(aBar n)`, `aBar n - aBar (n + 1) → 0`, and uniform gap
`Real.sqrt (σ * τ) + c ≤ 1 + 2 * σ * aBar n` (`c > 0`), `(x_n, φ_n)` converges to a saddle point
`(xHat, φHat)` satisfying the KKT conditions `\eqref{eq: kkt full lsc L=Id}`. -/
theorem alg3_tendsto_saddle [FiniteDimensional ℝ X] {f g : X → EReal} {τ σ : ℝ}
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {xStar : X} {φStar : WithLp 2 (ℝ × X)} (hsad : IsAlg3Saddle f g xStar φStar)
    (hτ : 0 < τ) (hσ : 0 < σ) (hστ : σ * τ < 1) (hτστ : τ * Real.sqrt (σ * τ) < 1)
    (hx_step : ∀ n : ℕ,
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ) ≥ 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2)
    (hu_step : ∀ n : ℕ,
      τ⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 ≥
        Real.sqrt (σ * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2)
    (haBar_bdd : ∃ B : ℝ, ∀ n : ℕ, |aBar n| ≤ B)
    (haBar_diff : Tendsto (fun n ↦ aBar n - aBar (n + 1)) atTop (𝓝 0))
    (haBar_gap : ∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) + c ≤ 1 + 2 * σ * aBar n)
    (halg : IsAlg3Seq f g τ σ x φ aBar) :
    ∃ xHat : X, ∃ φHat : WithLp 2 (ℝ × X),
      IsAlg3Saddle f g xHat φHat ∧
        (-φHat ∈ quadSubdifferential f xHat ∧
          xHat ∈ primalSubdifferential (quadConjugate g) φHat) ∧
        Tendsto x atTop (𝓝 xHat) ∧ Tendsto φ atTop (𝓝 φHat) := by
  have hf := halg.isProper_primal
  obtain ⟨B, hB⟩ := haBar_bdd; obtain ⟨c, hc_pos, hc⟩ := haBar_gap
  obtain ⟨R, hR⟩ := alg3_bounded hτ hσ hστ hτστ hsad hx_step hu_step halg
  have hsqrt_lt : Real.sqrt (σ * τ) < 1 := alg3_sqrt_mul_lt_one hτ hσ hστ
  have hcu_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) := by positivity
  obtain ⟨m, ca, C, hca_pos, _, hbound⟩ :=
    alg3_Ico_dissipation_bound_exists hτ hσ hτστ halg hsad hu_step
  have hterm_nn : ∀ N : ℕ,
      0 ≤ (1 / (2 * σ) + aBar (N + 1)) * ‖xStar - x (N + 1)‖ ^ 2 +
        ca * ((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp φStar).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 := fun N ↦ by
    have h1 : 0 ≤ 1 / (2 * σ) + aBar (N + 1) :=
      x_step_term_nonneg (X := X) (aBar_i := aBar (N + 1)) hτ hσ (by
        have hxs := hx_step (N + 1)
        have hsq : (0 : ℝ) ≤ (‖x (N + 1)‖ + ‖x (N + 2)‖) ^ 2 := sq_nonneg _
        have h0 : (‖(0 : X)‖ + ‖(0 : X)‖) ^ 2 = 0 := by simp
        rw [h0, add_zero, ge_iff_le]
        exact le_trans (by linarith only [hsq]) hxs)
    positivity
  have hx_diss_nn : ∀ i : ℕ, 0 ≤ ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) *
      ‖x i - x (i + 1)‖ ^ 2 - Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 :=
    fun i ↦ x_step_dissipation_nonneg hτ hσ _ _ (hx_step i)
  have hsq_diss_nn : ∀ i : ℕ, 0 ≤ Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
        (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 := fun _ ↦ by positivity
  have hu_diss_nn : ∀ i : ℕ, 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
      ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 := fun _ ↦ by positivity
  have hu_norm_sq_zero : Tendsto (fun i ↦
      ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2) atTop (𝓝 0) := by
    have hlim := tendsto_zero_of_Ico_sum_nonneg_le (m := m) (C := C) hu_diss_nn fun N hNm ↦ by
      have h1 := hbound N hNm
      have h2 := hterm_nn N
      have h3 : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1),
          (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
            Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ hx_diss_nn i
      have h4 : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1),
          (Real.sqrt (σ * τ) / 2 *
            (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
              (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ hsq_diss_nn i
      linarith only [h1, h2, h3, h4]
    have hmul := hlim.const_mul (((1 - Real.sqrt (σ * τ)) / (2 * τ))⁻¹)
    rw [mul_zero] at hmul
    exact hmul.congr fun i ↦ by rw [← mul_assoc, inv_mul_cancel₀ hcu_pos.ne', one_mul]
  have hu_diff : Tendsto (fun n ↦ (WithLp.ofLp (φ (n + 1))).2 - (WithLp.ofLp (φ n)).2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using
      (Real.continuous_sqrt.tendsto 0).comp hu_norm_sq_zero
  obtain ⟨aLim, ha_lim⟩ : ∃ aLim : ℝ, Tendsto (fun n ↦ (WithLp.ofLp (φ n)).1) atTop (𝓝 aLim) := by
    have hR0 : 0 ≤ R := (norm_nonneg (x 0)).trans (hR 0).1
    refine ⟨⨆ n, (WithLp.ofLp (φ n)).1, tendsto_atTop_ciSup halg.monotone_fst ⟨R, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    refine (le_abs_self _).trans (le_of_sq_le_sq ?_ hR0)
    have hsq2 : ‖φ n‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR n).2 2
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs] at hsq2
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hsq2
  have ha_diff : Tendsto (fun n ↦ (WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      sub_self] using ha_lim.sub (ha_lim.comp (tendsto_add_atTop_nat 1))
  have hφ_diff : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop (𝓝 0) := by
    have ha_diff' : Tendsto (fun n ↦ (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1)
        atTop (𝓝 0) := by simpa only [neg_sub, neg_zero] using ha_diff.neg
    have hφ_eq : ∀ n, WithLp.toLp 2 ((WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1,
        (WithLp.ofLp (φ (n + 1))).2 - (WithLp.ofLp (φ n)).2) = φ (n + 1) - φ n := fun n ↦ by
      apply WithLp.ofLp_injective; rfl
    have h := (continuous_withLp_toLp.continuousAt.tendsto.comp
      (ha_diff'.prodMk_nhds hu_diff)).congr fun n ↦ hφ_eq n
    simpa only [← Prod.zero_eq_mk, WithLp.toLp_zero] using h
  have hsq_term_zero : Tendsto (fun i ↦
      (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
        (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2) atTop (𝓝 0) := by
    have hlim := tendsto_zero_of_Ico_sum_nonneg_le (m := m) (C := C) hsq_diss_nn fun N hNm ↦ by
      have h1 := hbound N hNm
      have h2 := hterm_nn N
      have h3 : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1),
          (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
            Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ hx_diss_nn i
      have h4 : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1),
          ((1 - Real.sqrt (σ * τ)) / (2 * τ) *
            ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ hu_diss_nn i
      linarith only [h1, h2, h3, h4]
    have hc2 : 0 < Real.sqrt (σ * τ) / 2 := by positivity
    have hmul := hlim.const_mul ((Real.sqrt (σ * τ) / 2)⁻¹)
    rw [mul_zero] at hmul
    exact hmul.congr fun i ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul]
  have hnsq_prev_zero : Tendsto (fun i ↦ ‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) atTop (𝓝 0) := by
    have habs_zero : Tendsto (fun i ↦
        |((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
          (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ|) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_term_zero
    have hsub_zero := ((tendsto_zero_iff_abs_tendsto_zero _).2 habs_zero).sub
      (ha_diff.div_const (Real.sqrt τ))
    have hσ_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
    simpa [add_sub_cancel_left, div_mul_cancel₀ _ hσ_ne, zero_mul] using
      hsub_zero.mul_const (Real.sqrt σ)
  have hnsq_step_zero : Tendsto (fun i ↦ (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ ‖alg3Prev x (i + 1)‖ ^ 2 - ‖x (i + 1)‖ ^ 2) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 hnsq_prev_zero
    have h1 : Tendsto (fun i ↦ ‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [alg3Prev_succ] using h0
    simpa using h1.pow 2
  have hx_diss_zero : Tendsto (fun i ↦
      ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_Ico_sum_nonneg_le (m := m) (C := C) hx_diss_nn fun N hNm ↦ ?_
    have h1 := hbound N hNm
    have h2 := hterm_nn N
    have h3 : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1),
        (Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
            (‖alg3Prev x i‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ hsq_diss_nn i
    have h4 : 0 ≤ ∑ i ∈ Finset.Ico m (N + 1),
        ((1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ hu_diss_nn i
    linarith only [h1, h2, h3, h4]
  have hx_weighted_zero : Tendsto (fun i ↦
      ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2) atTop (𝓝 0) := by
    simpa using hx_diss_zero.add (hnsq_step_zero.const_mul (Real.sqrt (σ * τ) / (2 * σ)))
  have hx_norm_sq_zero : Tendsto (fun i ↦ ‖x i - x (i + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      (by simpa only [mul_zero] using hx_weighted_zero.const_mul ((c / (2 * σ))⁻¹))
    have hci : c / (2 * σ) ≤ (1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i := by
      rw [show (1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i =
          (1 + 2 * σ * aBar i - Real.sqrt (σ * τ)) / (2 * σ) by field_simp [hσ.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [hc i]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hci (sq_nonneg ‖x i - x (i + 1)‖)
    have hpos : 0 < c / (2 * σ) := by positivity
    calc ‖x i - x (i + 1)‖ ^ 2 = (c / (2 * σ))⁻¹ * (c / (2 * σ) * ‖x i - x (i + 1)‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (c / (2 * σ))⁻¹ * (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) *
            ‖x i - x (i + 1)‖ ^ 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hx_diff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using
      (Real.continuous_sqrt.tendsto 0).comp hx_norm_sq_zero
  have hx_prev_zero : Tendsto (fun n ↦ alg3Prev x n - x n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h : Tendsto (fun n ↦ alg3Prev x (n + 1) - x (n + 1)) atTop (𝓝 (-0)) :=
      hx_diff.neg.congr fun n ↦ by rw [alg3Prev_succ]; abel
    simpa only [neg_zero] using h
  have hfd_phi : FiniteDimensional ℝ (WithLp 2 (ℝ × X)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X).toLinearEquiv.symm.finiteDimensional
  have hps_prod : ProperSpace (X × WithLp 2 (ℝ × X)) := FiniteDimensional.proper ℝ _
  obtain ⟨pHat, _, κ, hκ_mono, hκ_lim⟩ :=
    (isCompact_closedBall (0 : X × WithLp 2 (ℝ × X)) R).tendsto_subseq
      (x := fun n ↦ (x n, φ n)) fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]; exact max_le (hR n).1 (hR n).2
  set xHat := pHat.1; set φHat := pHat.2
  have hx_sub := continuous_fst.continuousAt.tendsto.comp hκ_lim
  have hφ_sub := continuous_snd.continuousAt.tendsto.comp hκ_lim
  have hkkt := alg3_cluster_kkt hf_lsc hsad hσ hB hR haBar_diff hx_diff hφ_diff
    halg hκ_mono hx_sub hφ_sub
  have hsad_hat : IsAlg3Saddle f g xHat φHat :=
    (isAlg3Saddle_iff_mem_subdifferential hf hg).2 hkkt
  obtain ⟨hx_lim, hφ_lim⟩ := alg3_tendsto_of_cluster_saddle hτ hσ hστ hτστ hB hc_pos hc
    hx_step hu_step hR halg hsad_hat hκ_mono hx_sub hφ_sub hx_prev_zero
  exact ⟨xHat, φHat, hsad_hat, hkkt, hx_lim, hφ_lim⟩

end Theorem4_3_iii

/-! ### Concrete non-vacuity witness and Theorem 4.3(i) counterexample -/

section CounterexampleAndWitness

/-- **Concrete non-vacuity witness**: on `X = ℝ` with `f(x) = |x| + x ^ 2`,
`g(y) = (1 / 18) y ^ 2 + (2 / 81) y ^ 4`, `τ = 1`, `σ = 1 / 10000`, `x n = 0`, `aBar n = 1`, and
`φ n = (-4 u_n ^ 2, u_n)` where `u_n = (1 / 16) (1 / 10) ^ n`, every hypothesis of
`alg3_tendsto_saddle` holds with strictly moving dual iterates `φ 0 ≠
  φ 1` converging to `(0, 0)`. -/
theorem exists_alg3_nontrivial_witness :
    let f : ℝ → EReal := fun x ↦ ((|x| + x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ (((1 / 18 : ℝ) * y ^ 2 + (2 / 81 : ℝ) * y ^ 4 : ℝ) : EReal)
    let τ : ℝ := 1
    let σ : ℝ := 1 / 10000
    let x : ℕ → ℝ := fun _ ↦ 0
    let u : ℕ → ℝ := fun n ↦ (1 / 16 : ℝ) * (1 / 10 : ℝ) ^ n
    let φ : ℕ → WithLp 2 (ℝ × ℝ) := fun n ↦ WithLp.toLp 2 (-4 * (u n) ^ 2, u n)
    let aBar : ℕ → ℝ := fun _ ↦ 1
    φ 0 ≠ φ 1 ∧
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
      IsAlg3Saddle f g 0 0 ∧ 0 < τ ∧ 0 < σ ∧ σ * τ < 1 ∧ τ * Real.sqrt (σ * τ) < 1 ∧
      (∀ n : ℕ, (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ) ≥ 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2) ∧
      (∀ n : ℕ, τ⁻¹ * ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 ≥
        Real.sqrt (σ * τ) * ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2) ∧
      (∃ B : ℝ, ∀ n : ℕ, |aBar n| ≤ B) ∧
      Tendsto (fun n ↦ aBar n - aBar (n + 1)) atTop (𝓝 0) ∧
      (∃ c > 0, ∀ n : ℕ, Real.sqrt (σ * τ) + c ≤ 1 + 2 * σ * aBar n) ∧
      IsAlg3Seq f g τ σ x φ aBar ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto φ atTop (𝓝 0) := by
  intro f g τ σ x u φ aBar
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (continuous_abs.add (continuous_pow 2))).lowerSemicontinuous
  have hg_lsc : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp
      (((continuous_pow 2).const_mul _).add ((continuous_pow 4).const_mul _))).lowerSemicontinuous
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe _
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ by dsimp only [u]; positivity
  have hu_le : ∀ n : ℕ, u n ≤ 1 / 16 := fun n ↦ by
    dsimp only [u]
    nlinarith [pow_le_one₀ (a := (1 / 10 : ℝ)) (n := n) (by norm_num) (by norm_num),
      show (0 : ℝ) ≤ (1 / 10 : ℝ) ^ n by positivity]
  have hu_succ : ∀ n : ℕ, u (n + 1) = (1 / 10 : ℝ) * u n := fun n ↦ by
    dsimp only [u]; rw [pow_succ]; ring
  have hdu : ∀ n : ℕ, (WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2 = 9 * u (n + 1) :=
    fun n ↦ by change u n - u (n + 1) = 9 * u (n + 1); rw [hu_succ n]; ring
  have hda : ∀ n : ℕ, (WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1 =
      396 * (u (n + 1)) ^ 2 := fun n ↦ by
    change -4 * (u (n + 1)) ^ 2 - -4 * (u n) ^ 2 = 396 * (u (n + 1)) ^ 2; rw [hu_succ n]; ring
  have hdu_sq : ∀ n : ℕ,
      ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2 = 81 * (u (n + 1)) ^ 2 :=
    fun n ↦ by rw [hdu n, Real.norm_eq_abs, sq_abs]; ring
  have hsqrt : Real.sqrt (σ * τ) = 1 / 100 := by
    dsimp only [σ, τ]
    rw [show (1 / 10000 : ℝ) * 1 = (1 / 100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconj_nonneg : ∀ ψ : WithLp 2 (ℝ × ℝ), (0 : EReal) ≤ quadConjugate g ψ := fun ψ ↦ by
    have hle := sub_le_quadConjugate g (0 : ℝ) ψ
    rw [quadEval_apply_zero] at hle
    simpa [g] using hle
  have hconj0 : quadConjugate g (0 : WithLp 2 (ℝ × ℝ)) = 0 := by
    refine le_antisymm (quadConjugate_le fun y ↦ ?_) (hconj_nonneg 0)
    simp only [g, quadEval_zero, ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hconj_step : ∀ n : ℕ, quadConjugate g (φ (n + 1)) =
      ((quadEval (φ (n + 1)) (9 * u (n + 1)) -
        ((1 / 18 : ℝ) * (9 * u (n + 1)) ^ 2 + (2 / 81 : ℝ) * (9 * u (n + 1)) ^ 4) : ℝ) : EReal) :=
    fun n ↦ by
      refine le_antisymm (quadConjugate_le fun y ↦ ?_)
        (sub_le_quadConjugate g (9 * u (n + 1)) (φ (n + 1)))
      dsimp only [φ]
      simp only [g, quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid : (-(-4 * (u (n + 1)) ^ 2 * (9 * u (n + 1)) ^ 2) + u (n + 1) * (9 * u (n + 1)) -
            ((1 / 18 : ℝ) * (9 * u (n + 1)) ^ 2 + (2 / 81 : ℝ) * (9 * u (n + 1)) ^ 4)) -
          (-(-4 * (u (n + 1)) ^ 2 * y ^ 2) + u (n + 1) * y -
            ((1 / 18 : ℝ) * y ^ 2 + (2 / 81 : ℝ) * y ^ 4)) =
          (y - 9 * u (n + 1)) ^ 2 * (1 / 18 + 2 / 81 * (y + 9 * u (n + 1)) ^ 2) := by ring
      have hnn : 0 ≤ (y - 9 * u (n + 1)) ^ 2 * (1 / 18 + 2 / 81 * (y + 9 * u (n + 1)) ^ 2) := by
        positivity
      linarith
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 10 : ℝ) < 1)).const_mul (1 / 16 : ℝ)
  have hφ_lim : Tendsto φ atTop (𝓝 (0 : WithLp 2 (ℝ × ℝ))) := by
    have ha_lim : Tendsto (fun n : ℕ ↦ -4 * (u n) ^ 2) atTop (𝓝 0) := by
      simpa using (hu_lim.pow 2).const_mul (-4 : ℝ)
    simpa only [Function.comp_def, ← Prod.zero_eq_mk, WithLp.toLp_zero] using
      continuous_withLp_toLp.continuousAt.tendsto.comp (ha_lim.prodMk_nhds hu_lim)
  refine ⟨fun h ↦ by
      have h1 := congrArg (fun ψ : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp ψ).2) h
      change u 0 = u 1 at h1; dsimp [u] at h1; norm_num at h1,
    TauCeti.isProper_coe _, hf_lsc, hg_prop, hg_lsc,
    ⟨EReal.coe_ne_top _, by rw [hconj0]; exact EReal.coe_ne_top 0, fun w ψ ↦ ?_⟩,
    by norm_num [τ], by norm_num [σ], by norm_num [σ, τ], by rw [hsqrt]; norm_num [τ],
    fun n ↦ by simp only [x, aBar, σ, hsqrt, norm_zero]; norm_num,
    fun n ↦ by
      rw [show ‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 4 =
          (‖(WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2‖ ^ 2) ^ 2 by ring,
        hdu_sq n, show ((WithLp.ofLp (φ n)).1 - (WithLp.ofLp (φ (n + 1))).1) ^ 2 =
          ((WithLp.ofLp (φ (n + 1))).1 - (WithLp.ofLp (φ n)).1) ^ 2 by ring,
        hda n, hsqrt]; dsimp only [τ]
      nlinarith [sq_nonneg ((u (n + 1)) ^ 2)],
    ⟨1, fun _ ↦ by norm_num [aBar]⟩, by simp [aBar],
    ⟨1 / 2, by norm_num, fun _ ↦ by simp only [aBar, σ, hsqrt]; norm_num⟩,
    ⟨fun n ↦ ?_, fun n ↦ by rw [hdu_sq n, hda n]; nlinarith [sq_nonneg (u (n + 1))],
      fun _ ↦ by norm_num [σ, aBar], fun n ↦ ?_⟩,
    tendsto_const_nhds, hφ_lim⟩
  · simp only [alg3Lagrangian_apply, f, quadEval_apply_zero, quadEval_zero, EReal.coe_zero,
      add_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hconj0, sub_zero]
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne (quadConjugate g ψ) ⊤ with htop | htop
      · rw [htop, EReal.sub_top]; exact bot_le
      · have hle := hconj_nonneg ψ
        rw [← EReal.coe_toReal htop (quadConjugate_ne_bot hg_prop.exists_ne_top.choose_spec ψ),
          ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
        rw [← EReal.coe_toReal htop (quadConjugate_ne_bot hg_prop.exists_ne_top.choose_spec ψ),
          ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    · rw [sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
  · rw [mem_primalSubdifferential_iff]
    have hlift0 : ∀ χ : WithLp 2 (ℝ × ℝ),
        ((⟪χ, (2 : ℝ) • quadLift (x n) - quadLift (Nat.casesOn n (x 0) x)⟫_ℝ : ℝ) : EReal) = 0 := by
      intro χ
      have h0 : (2 : ℝ) • quadLift (x n) - quadLift (Nat.casesOn n (x 0) x) = 0 := by
        cases n <;> (apply WithLp.ofLp_injective; ext <;> simp [x, quadLift_apply])
      rw [h0, inner_zero_right, EReal.coe_zero]
    refine ⟨by rw [hconj_step n, hlift0, sub_zero]; exact EReal.coe_ne_bot _,
      by rw [hconj_step n, hlift0, sub_zero]; exact EReal.coe_ne_top _, fun ψ ↦ ?_⟩
    rw [hconj_step n, hlift0, hlift0, sub_zero, sub_zero]
    have hstep : τ⁻¹ • ((WithLp.ofLp (φ n)).2 - (WithLp.ofLp (φ (n + 1))).2) = 9 * u (n + 1) := by
      rw [hdu n]; dsimp only [τ]; norm_num
    rw [hstep]
    refine (le_of_eq ?_).trans (sub_le_quadConjugate g (9 * u (n + 1)) ψ)
    simp only [g, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring
  · rw [mem_quadSubdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    simp only [f, x, φ, aBar, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, EReal.coe_zero, smul_zero, sub_self, zero_sub, zero_add, EReal.coe_le_coe_iff,
      quadEval_apply, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]
    have hup := hu_pos (n + 1); have hul := hu_le (n + 1)
    have h1 : z * (-u (n + 1)) ≤ |z| := by
      have habs : |z * (-u (n + 1))| = |z| * |u (n + 1)| := by rw [abs_mul, abs_neg]
      have hmul : |z| * |u (n + 1)| ≤ |z| * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg z)
      linarith [le_abs_self (z * (-u (n + 1)))]
    have h2 : 0 ≤ 4 * u (n + 1) ^ 2 * z ^ 2 := by positivity
    have h3 : - -(-4 * u (n + 1) ^ 2) * z ^ 2 + z * -u (n + 1) -
        (- -(-4 * u (n + 1) ^ 2) * 0 + 0 * -u (n + 1)) =
        -(4 * u (n + 1) ^ 2 * z ^ 2) + z * (-u (n + 1)) := by ring
    rw [h3]
    linarith [sq_nonneg z]

/-- **Counterexample to Theorem 4.3(i) without `a_{N+1} ≤ a`**: on `X = ℝ` with `f = ind_{0}`,
`g = 0`, `τ = 1`, `σ = 1 / 4`, `x n = 0`, `aBar n = 0`, `φ n = (n + 1, 0)`, `u = 0`, `ψ = 0`, and
`N = 0`, all hypotheses of `alg3_lagrangian_sum_le_of_le` hold except `(WithLp.ofLp (φ 1)).1 ≤
  (WithLp.ofLp (0 : WithLp 2 (ℝ × ℝ))).1`, and the finite-sum Lagrangian inequality fails. -/
theorem exists_alg3_sum_ineq_false_of_gt :
    let f : ℝ → EReal := fun z ↦ if z = 0 then (0 : EReal) else ⊤
    let g : ℝ → EReal := fun _ ↦ (0 : EReal)
    let τ : ℝ := 1
    let σ : ℝ := 1 / 4
    let x : ℕ → ℝ := fun _ ↦ 0
    let φ : ℕ → WithLp 2 (ℝ × ℝ) := fun n ↦ WithLp.toLp 2 ((n + 1 : ℝ), 0)
    let aBar : ℕ → ℝ := fun _ ↦ 0
    let u : ℝ := 0
    let ψ : WithLp 2 (ℝ × ℝ) := 0
    let N : ℕ := 0
    0 < τ ∧ 0 < σ ∧ σ * τ < 1 ∧ τ * Real.sqrt (σ * τ) < 1 ∧
      IsAlg3Seq f g τ σ x φ aBar ∧ (WithLp.ofLp ψ).1 < (WithLp.ofLp (φ (N + 1))).1 ∧
      ¬ ((((1 / (2 * σ) + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
            (1 / (2 * σ) + aBar 0) * ‖u - x 0‖ ^ 2 + (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
              ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 -
            1 / (2 * τ ^ 2) * ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ 0)).1) ^ 2 +
            (1 - Real.sqrt (σ * τ)) / (2 * τ) *
              ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 -
            1 / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2 +
            Real.sqrt (σ * τ) / 2 *
              (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
                (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 +
            ∑ i ∈ Finset.range (N + 1), (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) *
                ‖x i - x (i + 1)‖ ^ 2 - Real.sqrt (σ * τ) / (2 * σ) *
                (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 + Real.sqrt (σ * τ) / 2 *
                (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
                  (‖(Nat.casesOn i (x 0) x : ℝ)‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
              (1 - Real.sqrt (σ * τ)) / (2 * τ) *
                ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 +
              1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
              Real.sqrt (σ * τ) / (2 * τ) *
                ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2) : ℝ) : EReal) ≤
          ∑ i ∈ Finset.range (N + 1),
            (alg3Lagrangian f g u (φ (i + 1)) - alg3Lagrangian f g (x (i + 1)) ψ)) := by
  intro f g τ σ x φ aBar u ψ N
  have hsqrt : Real.sqrt (σ * τ) = 1 / 2 := by
    dsimp only [σ, τ]
    rw [show (1 / 4 : ℝ) * 1 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconj_nonneg : ∀ χ : WithLp 2 (ℝ × ℝ), (0 : EReal) ≤ quadConjugate g χ := fun χ ↦ by
    have hle := sub_le_quadConjugate g (0 : ℝ) χ
    rw [quadEval_apply_zero] at hle
    simpa [g] using hle
  have hconj0 : quadConjugate g 0 = 0 := by
    refine le_antisymm (quadConjugate_le fun y ↦ ?_) (hconj_nonneg 0)
    simp [g]
  have hconj_step : ∀ n : ℕ, quadConjugate g (φ (n + 1)) = 0 := fun n ↦ by
    refine le_antisymm (quadConjugate_le fun y ↦ ?_) (hconj_nonneg _)
    dsimp only [φ, g]
    simp only [quadEval_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
      ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    nlinarith [sq_nonneg y]
  refine ⟨by norm_num [τ], by norm_num [σ], by norm_num [σ, τ], by rw [hsqrt]; norm_num [τ],
    ⟨fun n ↦ ?_, fun n ↦ by
        simp only [φ, sub_self, norm_zero, zero_pow two_ne_zero, Nat.cast_add, Nat.cast_one]
        linarith,
      fun _ ↦ by norm_num [σ, aBar], fun n ↦ ?_⟩,
    by simp only [φ, ψ, N, WithLp.ofLp_zero, Prod.fst_zero, Nat.cast_add, Nat.cast_one]
       norm_num, ?_⟩
  · rw [mem_primalSubdifferential_iff]
    have hlift0 : ∀ χ : WithLp 2 (ℝ × ℝ),
        ((⟪χ, (2 : ℝ) • quadLift (x n) - quadLift (Nat.casesOn n (x 0) x)⟫_ℝ : ℝ) : EReal) = 0 := by
      intro χ
      have h0 : (2 : ℝ) • quadLift (x n) - quadLift (Nat.casesOn n (x 0) x) = 0 := by
        cases n <;> (apply WithLp.ofLp_injective; ext <;> simp [x, quadLift_apply])
      rw [h0, inner_zero_right, EReal.coe_zero]
    refine ⟨by rw [hconj_step n, hlift0, sub_zero]; exact EReal.coe_ne_bot _,
      by rw [hconj_step n, hlift0, sub_zero]; exact EReal.coe_ne_top _, fun χ ↦ ?_⟩
    rw [hconj_step n, hlift0, hlift0, sub_zero, sub_zero]
    simp only [φ, sub_self, smul_zero, quadEval_apply_zero, EReal.coe_zero, add_zero, sub_zero]
    exact hconj_nonneg χ
  · rw [mem_quadSubdifferential_iff]
    refine ⟨by simp [f, x], by simp [f, x], fun z ↦ ?_⟩
    by_cases hz : z = 0
    · subst hz; simp [f, x]
    · simp [f, hz]
  · have hrhs : ∑ i ∈ Finset.range (N + 1),
        (alg3Lagrangian f g u (φ (i + 1)) - alg3Lagrangian f g (x (i + 1)) ψ) = 0 := by
      dsimp only [N]
      rw [Finset.sum_range_one]
      simp only [alg3Lagrangian_apply, f, x, u, ψ, quadEval_apply_zero, hconj_step 0, hconj0,
        EReal.coe_zero, sub_zero, add_zero, ite_true]
    rw [hrhs]
    have hlhs : ((1 / (2 * σ) + aBar (N + 1)) * ‖u - x (N + 1)‖ ^ 2 -
        (1 / (2 * σ) + aBar 0) * ‖u - x 0‖ ^ 2 + (1 - τ * Real.sqrt (σ * τ)) / (2 * τ ^ 2) *
          ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) ^ 2 -
        1 / (2 * τ ^ 2) * ((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ 0)).1) ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ (N + 1))).2‖ ^ 2 -
        1 / (2 * τ) * ‖(WithLp.ofLp ψ).2 - (WithLp.ofLp (φ 0)).2‖ ^ 2 +
        Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp ψ).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
            (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 +
        ∑ i ∈ Finset.range (N + 1), (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) *
            ‖x i - x (i + 1)‖ ^ 2 - Real.sqrt (σ * τ) / (2 * σ) *
            (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 + Real.sqrt (σ * τ) / 2 *
            (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
              (‖(Nat.casesOn i (x 0) x : ℝ)‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
          (1 - Real.sqrt (σ * τ)) / (2 * τ) *
            ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 2 +
          1 / (2 * τ ^ 2) * ‖(WithLp.ofLp (φ i)).2 - (WithLp.ofLp (φ (i + 1))).2‖ ^ 4 -
          Real.sqrt (σ * τ) / (2 * τ) *
            ((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) ^ 2)) = (3 / 2 : ℝ) := by
      dsimp only [N]
      rw [Finset.sum_range_one]
      simp only [x, u, ψ, φ, τ, σ, aBar, hsqrt, norm_zero, zero_pow two_ne_zero, sub_self,
        mul_zero, add_zero, sub_zero, zero_sub, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]
      norm_num
    rw [hlhs]
    norm_num

end CounterexampleAndWitness

end Papers.arxiv_2601_07076

end
