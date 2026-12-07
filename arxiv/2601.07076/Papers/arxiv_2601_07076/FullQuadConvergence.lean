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

public import Papers.arxiv_2601_07076.FullQuadPrimalDual

/-!
# Finite-Dimensional Convergence and Witness for Full Quadratic Primal-Dual

Finite-dimensional convergence (`alg2Op_tendsto_saddle`, Theorem 4.1(iii)), unconditional primal
convergence and saddle-point cluster existence (`alg2Op_tendsto_primal_and_exists_saddle_cluster`),
and non-vacuity witness (`exists_alg2OpSeq_nontrivial_witness`) for Algorithm 2 in Bednarczuk–Tran
(`arXiv:2601.07076v1`, Section 4.1, lines 875–1046).

## Main declarations

* `Papers.arxiv_2601_07076.alg2Op_tendsto_saddle`: Theorem 4.1(iii) convergence of `IsAlg2OpSeq`
  iterates `(x_n, φ_n)` to a full quadratic saddle point `(xHat, φHat)` in finite dimensions
  whenever `¬ Tendsto aBar atTop atTop` (strictly weaker than global boundedness of `aBar`, with no
  extra uniform-gap assumption).
* `Papers.arxiv_2601_07076.alg2Op_tendsto_primal_and_exists_saddle_cluster`: unconditional (no
  boundedness or gap assumption on `aBar`) full primal convergence and existence of a saddle-point
  cluster point of `(x_n, φ_n)` in all cases (with full `(x_n, φ_n)` convergence whenever
  `¬ Tendsto aBar atTop atTop`).
* `Papers.arxiv_2601_07076.exists_alg2OpSeq_nontrivial_witness`: concrete non-vacuity witness
  on `X = ℝ` with `f(x) = x^2` and `g(x) = x^2` converging to a saddle point `(0, (aHat, 0))`.

## Source correspondence

Read against `main_v2.tex`
(`\label{thm: pd full lsc prox convergence}`, lines 875–1046):
* `\label{thm: full lsc convergence-3}` (895–900): `alg2Op_tendsto_saddle`,
  `alg2Op_tendsto_primal_and_exists_saddle_cluster`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_07076

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

private lemma exists_strictMono_of_forall_exists {P : ℕ → ℕ → Prop}
    (hP : ∀ j N : ℕ, ∃ n ≥ N, P j n) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ j : ℕ, P j (m j) := by
  let m : ℕ → ℕ := Nat.rec (hP 0 0).choose (fun j prev ↦ (hP (j + 1) (prev + 1)).choose)
  refine ⟨m, strictMono_nat_of_lt_succ fun j ↦ ?_, fun j ↦ ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (m j)) (hP (j + 1) (m j + 1)).choose_spec.1
  · cases j with
    | zero => exact (hP 0 0).choose_spec.2
    | succ k => exact (hP (k + 1) (m k + 1)).choose_spec.2

private lemma not_summable_one_div_succ : ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  intro hsum
  have h0 : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hbd (k : ℕ) : (k : ℝ) / 2 ≤ ∑ n ∈ Finset.range (2 ^ k), (1 : ℝ) / ((n : ℝ) + 1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, mul_two, Finset.sum_range_add, Nat.cast_add, Nat.cast_one, add_div]
      refine add_le_add ih ?_
      have hterm : ∀ i ∈ Finset.range (2 ^ k),
          (1 : ℝ) / (2 * (2 ^ k : ℝ)) ≤ (1 : ℝ) / (((2 ^ k + i : ℕ) : ℝ) + 1) := fun i hi ↦ by
        have hlt : i + 1 ≤ 2 ^ k := Finset.mem_range.1 hi
        have hle : ((2 ^ k + i : ℕ) : ℝ) + 1 ≤ 2 * (2 ^ k : ℝ) := by
          push_cast; linarith [show (i : ℝ) + 1 ≤ (2 ^ k : ℝ) by exact_mod_cast hlt]
        exact one_div_le_one_div_of_le (by positivity) hle
      calc (1 : ℝ) / 2 = ∑ _i ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 * (2 ^ k : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp
        _ ≤ ∑ i ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + i : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum hterm
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1))
  have hle := (hbd k).trans (hsum.sum_le_tsum (Finset.range (2 ^ k)) fun n _ ↦ h0 n)
  linarith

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

private lemma tendsto_sub_zero_of_sum_norm_sq_le {Z : Type*} [NormedAddCommGroup Z]
    {z : ℕ → Z} {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hsum : ∀ N : ℕ, α * ∑ n ∈ Finset.range (N + 1), ‖z n - z (n + 1)‖ ^ 2 ≤ C) :
    Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ ‖z n - z (n + 1)‖ ^ 2) atTop (𝓝 0) :=
    (summable_of_sum_range_le (c := C / α) (fun _ ↦ sq_nonneg _) fun N ↦ by
      cases N with
      | zero => simp [div_nonneg hC hα.le]
      | succ M => exact (le_div_iff₀' hα).2 (hsum M)).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma continuous_quadLift {X : Type*} [NormedAddCommGroup X] :
    Continuous (quadLift (X := X)) := by
  rw [quadLift_def]
  exact (WithLp.prod_continuous_toLp 2 (α := ℝ) (β := X)).comp
    ((continuous_norm.pow 2).neg.prodMk continuous_id')

private lemma continuous_quadEval_prod {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Continuous (fun p : WithLp 2 (ℝ × X) × X ↦ quadEval p.1 p.2) := by
  have hof : Continuous (fun p : WithLp 2 (ℝ × X) × X ↦ WithLp.ofLp p.1) :=
    (WithLp.prod_continuous_ofLp 2 (α := ℝ) (β := X)).comp continuous_fst
  have h1 : Continuous (fun p : WithLp 2 (ℝ × X) × X ↦ (WithLp.ofLp p.1).1) :=
    continuous_fst.comp hof
  have h2 : Continuous (fun p : WithLp 2 (ℝ × X) × X ↦ (WithLp.ofLp p.1).2) :=
    continuous_snd.comp hof
  exact (h1.neg.mul (continuous_snd.norm.pow 2)).add (h2.inner continuous_snd)

section ClusterHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {f g : X → EReal} {τ σ : ℝ} {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}

private lemma alg2Op_cluster_dual_subdiff {φStar : WithLp 2 (ℝ × X)}
    (hgStar : TauCeti.IsProper (quadConjugate g)) (hτ : 0 < τ)
    (hφStar_top : quadConjugate g φStar ≠ ⊤)
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) {κ : ℕ → ℕ} {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hφ_sub1 : Tendsto (fun k ↦ φ (κ k + 1)) atTop (𝓝 φHat))
    (hw_sub : Tendsto (fun k ↦ τ⁻¹ • (φ (κ k) - φ (κ k + 1)) +
      ((2 : ℝ) • quadLift (x (κ k)) - quadLift (Nat.casesOn (κ k) (x 0) x))) atTop
      (𝓝 (quadLift xHat))) :
    quadLift xHat ∈
      TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × X))) (quadConjugate g) φHat := by
  have h_lsc (w : WithLp 2 (ℝ × X)) :
      quadConjugate g φHat + ((⟪w - φHat, quadLift xHat⟫_ℝ : ℝ) : EReal) ≤
        quadConjugate g w :=
    add_le_of_lowerSemicontinuous_tendsto (lowerSemicontinuous_quadConjugate g)
      hgStar.ne_bot hφ_sub1 (((tendsto_const_nhds (x := w)).sub hφ_sub1).inner hw_sub) fun k ↦ by
        simpa only [innerₗ_apply_apply] using TauCeti.add_le_of_mem_subdifferential
          (innerₗ (WithLp 2 (ℝ × X)))
          (quadConjugate_isMinOn_mem_subdifferential hgStar hτ ((isAlg2OpSeq_iff.1 halg).1 (κ k))) w
  have hφHat_top : quadConjugate g φHat ≠ ⊤ := fun htop ↦ by
    have h := h_lsc φStar; rw [htop, EReal.top_add_coe] at h; exact hφStar_top (top_le_iff.1 h)
  refine (TauCeti.mem_subdifferential_iff (innerₗ (WithLp 2 (ℝ × X)))).2
    ⟨hgStar.ne_bot φHat, hφHat_top, fun w ↦ ?_⟩
  simpa only [innerₗ_apply_apply] using h_lsc w

private lemma alg2Op_cluster_primal_quadSubdiff {xStar : X}
    (hf_lsc : LowerSemicontinuous f) (hxStar_top : f xStar ≠ ⊤)
    (ha_diff : Tendsto (fun n ↦ aBar n - aBar (n + 1)) atTop (𝓝 0))
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) {κ : ℕ → ℕ} (hκ_mono : StrictMono κ)
    {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hv_zero : Tendsto (fun k ↦ (σ⁻¹ + 2 * aBar (κ k)) • (x (κ k) - x (κ k + 1))) atTop (𝓝 (0 : X)))
    (hx_sub1 : Tendsto (fun k ↦ x (κ k + 1)) atTop (𝓝 xHat))
    (hφ_sub1 : Tendsto (fun k ↦ φ (κ k + 1)) atTop (𝓝 φHat)) :
    -φHat ∈ quadSubdifferential f xHat := by
  have hf := halg.isProper_primal
  let ξ : ℕ → WithLp 2 (ℝ × X) := fun k ↦ WithLp.toLp 2 (aBar k, (σ⁻¹ + 2 * aBar k) • x k)
  have hcoeff : Tendsto (fun k ↦ (σ⁻¹ + 2 * aBar (κ k)) • x (κ k) -
      (σ⁻¹ + 2 * aBar (κ k + 1)) • x (κ k + 1)) atTop (𝓝 (0 : X)) := by
    have hsplit : (fun k ↦ (σ⁻¹ + 2 * aBar (κ k)) • x (κ k) -
        (σ⁻¹ + 2 * aBar (κ k + 1)) • x (κ k + 1)) = fun k ↦
        (σ⁻¹ + 2 * aBar (κ k)) • (x (κ k) - x (κ k + 1)) +
          (2 * (aBar (κ k) - aBar (κ k + 1))) • x (κ k + 1) :=
      funext fun k ↦ by module
    rw [hsplit]
    simpa only [Function.comp_def, mul_zero, zero_smul, add_zero] using
      hv_zero.add (((ha_diff.comp hκ_mono.tendsto_atTop).const_mul 2).smul hx_sub1)
  have hq_lim (w : ℕ → X) (wHat : X) (hw : Tendsto w atTop (𝓝 wHat)) :
      Tendsto (fun k ↦ quadEval (ξ (κ k) - ξ (κ k + 1)) (w k)) atTop (𝓝 0) := by
    rw [show (fun k ↦ quadEval (ξ (κ k) - ξ (κ k + 1)) (w k)) = fun k ↦
        -(aBar (κ k) - aBar (κ k + 1)) * ‖w k‖ ^ 2 + ⟪(σ⁻¹ + 2 * aBar (κ k)) • x (κ k) -
          (σ⁻¹ + 2 * aBar (κ k + 1)) • x (κ k + 1), w k⟫_ℝ from funext fun k ↦ by
      dsimp only [ξ]; rw [quadEval_sub, quadEval_toLp, quadEval_toLp, inner_sub_left]; ring]
    simpa only [Function.comp_def, neg_zero, zero_mul, inner_zero_left, add_zero] using
      ((ha_diff.comp hκ_mono.tendsto_atTop).neg.mul (hw.norm.pow 2)).add (hcoeff.inner hw)
  have hφ_eval_z (z : X) : Tendsto (fun k ↦ quadEval (φ (κ k + 1)) z) atTop (𝓝 (quadEval φHat z)) :=
    (continuous_quadEval_flip z).continuousAt.tendsto.comp hφ_sub1
  have hφ_eval_x : Tendsto (fun k ↦ quadEval (φ (κ k + 1)) (x (κ k + 1))) atTop
      (𝓝 (quadEval φHat xHat)) := by
    have hpair : Tendsto (fun k ↦ (φ (κ k + 1), x (κ k + 1))) atTop (𝓝 (φHat, xHat)) := by
      rw [nhds_prod_eq]; exact hφ_sub1.prodMk hx_sub1
    exact continuous_quadEval_prod.continuousAt.tendsto.comp hpair
  have h_lsc (z : X) : f xHat + ((quadEval (-φHat) z - quadEval (-φHat) xHat : ℝ) : EReal) ≤ f z :=
    add_le_of_lowerSemicontinuous_tendsto hf_lsc hf.ne_bot hx_sub1 (by
      have hlim := ((hq_lim (fun _ ↦ z) z tendsto_const_nhds).sub (hφ_eval_z z)).sub
        ((hq_lim _ xHat hx_sub1).sub hφ_eval_x)
      convert hlim using 2
      simp only [quadEval_neg]; ring) fun k ↦ by
      have hsub := (mem_quadSubdifferential_iff.1 ((isAlg2OpSeq_iff.1 halg).2.2 (κ k))).2.2 z
      rcases eq_or_ne (f z) ⊤ with hz | hz
      · rw [hz]; exact le_top
      · have hx1_top := alg2Op_primal_succ_ne_top halg (κ k)
        rw [← EReal.coe_toReal hx1_top (hf.ne_bot _), ← EReal.coe_toReal hz (hf.ne_bot z),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub ⊢
        simp only [quadEval_sub] at hsub ⊢; dsimp only [ξ] at hsub ⊢
        linarith
  have hxHat_top : f xHat ≠ ⊤ := fun htop ↦ by
    have h := h_lsc xStar; rw [htop, EReal.top_add_coe] at h; exact hxStar_top (top_le_iff.1 h)
  exact mem_quadSubdifferential_iff.2 ⟨hf.ne_bot xHat, hxHat_top, h_lsc⟩

private lemma alg2Op_tendsto_of_cluster_saddle
    (hg : TauCeti.IsProper g) (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1)
    {B : ℝ} {κ : ℕ → ℕ} (hκ_mono : StrictMono κ) (hB : ∀ k, aBar (κ k) ≤ B)
    (ha_cond : ∀ n : ℕ, 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤
      (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ))
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) {xHat : X} {φHat : WithLp 2 (ℝ × X)}
    (hsad_hat : IsFullQuadSaddle f g xHat φHat)
    (hx_sub : Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xHat))
    (hφ_sub : Tendsto (fun k ↦ φ (κ k)) atTop (𝓝 φHat))
    (hφ_diff : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop (𝓝 0))
    (hx_prev_zero : Tendsto (fun n ↦ Nat.casesOn n (x 0) x - x n) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xHat) ∧ Tendsto φ atTop (𝓝 φHat) := by
  have hsad_hat' := isFullQuadSaddle_iff.1 hsad_hat
  have hgStar := isProper_quadConjugate_of_ne_top hg hsad_hat'.2.1
  have hcx_pos : 0 < Real.sqrt (σ * τ) / (2 * σ) := by positivity
  have hcφ_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) :=
    div_pos (sub_pos.2 (sqrt_mul_lt_one hτ hσ hτσ)) (by positivity)
  have hx_prev_sub : Tendsto (fun k ↦ Nat.casesOn (κ k) (x 0) x) atTop (𝓝 xHat) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hx_prev_zero.comp hκ_mono.tendsto_atTop).add hx_sub
  have hconv : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ‖x n - xHat‖ < ε ∧ ‖φ n - φHat‖ < ε := fun ε hε ↦ by
    have hcm := lt_min hcx_pos hcφ_pos
    set T : ℝ := min (Real.sqrt (σ * τ) / (2 * σ)) ((1 - Real.sqrt (σ * τ)) / (2 * τ)) * ε ^ 2
    have hΔ_lim : Tendsto (fun k ↦ quadEval (φ (κ k) - φHat) (x (κ k)) -
        quadEval (φ (κ k) - φHat) (Nat.casesOn (κ k) (x 0) x)) atTop (𝓝 0) := by
      have hφ0 : Tendsto (fun k ↦ φ (κ k) - φHat) atTop (𝓝 (0 : WithLp 2 (ℝ × X))) := by
        simpa only [sub_self] using hφ_sub.sub (tendsto_const_nhds (x := φHat))
      have hp1 : Tendsto (fun k ↦ (φ (κ k) - φHat, x (κ k))) atTop (𝓝 (0, xHat)) := by
        rw [nhds_prod_eq]; exact hφ0.prodMk hx_sub
      have hp2 : Tendsto (fun k ↦ (φ (κ k) - φHat, Nat.casesOn (κ k) (x 0) x)) atTop
          (𝓝 (0, xHat)) := by
        rw [nhds_prod_eq]; exact hφ0.prodMk hx_prev_sub
      have h1 := continuous_quadEval_prod.continuousAt.tendsto.comp hp1
      have h2 := continuous_quadEval_prod.continuousAt.tendsto.comp hp2
      simpa only [Function.comp_def, quadEval_zero, sub_self] using h1.sub h2
    have hE_lim : Tendsto (fun k ↦
        quadEval (φ (κ k + 1) - φ (κ k)) (Nat.casesOn (κ k) (x 0) x) -
          quadEval (φ (κ k + 1) - φ (κ k)) (x (κ k))) atTop (𝓝 0) := by
      have hφd := hφ_diff.comp hκ_mono.tendsto_atTop
      have hp1 : Tendsto (fun k ↦ (φ (κ k + 1) - φ (κ k), Nat.casesOn (κ k) (x 0) x)) atTop
          (𝓝 (0, xHat)) := by
        rw [nhds_prod_eq]; exact hφd.prodMk hx_prev_sub
      have hp2 : Tendsto (fun k ↦ (φ (κ k + 1) - φ (κ k), x (κ k))) atTop (𝓝 (0, xHat)) := by
        rw [nhds_prod_eq]; exact hφd.prodMk hx_sub
      have h1 := continuous_quadEval_prod.continuousAt.tendsto.comp hp1
      have h2 := continuous_quadEval_prod.continuousAt.tendsto.comp hp2
      simpa only [Function.comp_def, quadEval_zero, sub_self] using h1.sub h2
    have htail : Tendsto (fun k ↦ ((2 * σ)⁻¹ + B) * ‖xHat - x (κ k)‖ ^ 2 +
        (2 * τ)⁻¹ * ‖φHat - φ (κ k)‖ ^ 2 +
        (quadEval (φ (κ k) - φHat) (x (κ k)) -
          quadEval (φ (κ k) - φHat) (Nat.casesOn (κ k) (x 0) x)) -
        (quadEval (φ (κ k + 1) - φ (κ k)) (Nat.casesOn (κ k) (x 0) x) -
          quadEval (φ (κ k + 1) - φ (κ k)) (x (κ k)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
        add_zero, sub_zero] using
        ((((((tendsto_const_nhds (x := xHat)).sub hx_sub).norm.pow 2).const_mul
          ((2 * σ)⁻¹ + B)).add ((((tendsto_const_nhds (x := φHat)).sub hφ_sub).norm.pow
          2).const_mul (2 * τ)⁻¹)).add hΔ_lim).sub hE_lim
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 htail T (mul_pos hcm (sq_pos_of_pos hε))
    specialize hk k le_rfl
    rw [Real.dist_eq, sub_zero] at hk
    have hk_le := (le_abs_self _).trans_lt hk
    refine ⟨κ k + 1, fun n hn ↦ ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have halg' := isAlg2OpSeq_iff.1 halg
    have hIco := alg2Op_Ico_lagrangian_sum_toReal_le halg.isProper_primal hgStar hτ hσ
      (by omega : κ k ≤ N) (fun i _ _ ↦ halg'.1 i) (fun i _ _ ↦ halg'.2.2 i)
      hsad_hat'.1 hsad_hat'.2.1
    have hgap : ∑ i ∈ Finset.Ico (κ k) (N + 1),
        ((fullQuadLagrangian f g xHat (φ (i + 1))).toReal -
          (fullQuadLagrangian f g (x (i + 1)) φHat).toReal) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ fullQuadLagrangian_saddle_gap_toReal_nonpos hg hτ halg hsad_hat i
    have hdx_nn := alg2Op_step_dissipation_sum_nonneg hτ hσ ha_cond (Finset.Ico (κ k) (N + 1))
    have hdφ_nn : 0 ≤ ∑ i ∈ Finset.Ico (κ k) N,
        (Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp (φ (i + 1))).1 - (WithLp.ofLp (φ (i + 2))).1) / Real.sqrt τ +
            (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) / Real.sqrt σ) ^ 2 +
          (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ (i + 1) - φ (i + 2)‖ ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (by positivity)
        (mul_nonneg hcφ_pos.le (sq_nonneg _))
    have hQm_nn : 0 ≤ (2 * τ)⁻¹ * ‖φ (κ k) - φ (κ k + 1)‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hsq_top : 0 ≤ Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp φHat).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
          (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 := by positivity
    have ha_bd1 : ((2 * σ)⁻¹ + aBar (κ k)) * ‖xHat - x (κ k)‖ ^ 2 ≤
        ((2 * σ)⁻¹ + B) * ‖xHat - x (κ k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hB k]) (sq_nonneg _)
    have ha_bd2 := mul_le_mul_of_nonneg_right
      (inv_two_mul_add_ge_sqrt_div hτ hσ (ha_cond (N + 1))) (sq_nonneg ‖xHat - x (N + 1)‖)
    have hsum_lt : Real.sqrt (σ * τ) / (2 * σ) * ‖xHat - x (N + 1)‖ ^ 2 +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φHat - φ (N + 1)‖ ^ 2 < T := by
      linarith only [hIco, hgap, hdx_nn, hdφ_nn, hQm_nn, hsq_top, ha_bd1, ha_bd2, hk_le]
    have hmx := mul_le_mul_of_nonneg_right (min_le_left (Real.sqrt (σ * τ) / (2 * σ))
      ((1 - Real.sqrt (σ * τ)) / (2 * τ))) (sq_nonneg ‖xHat - x (N + 1)‖)
    have hmφ := mul_le_mul_of_nonneg_right (min_le_right (Real.sqrt (σ * τ) / (2 * σ))
      ((1 - Real.sqrt (σ * τ)) / (2 * τ))) (sq_nonneg ‖φHat - φ (N + 1)‖)
    rw [norm_sub_rev (x (N + 1)), norm_sub_rev (φ (N + 1))]
    exact ⟨lt_of_pow_lt_pow_left₀ 2 hε.le ((mul_lt_mul_iff_right₀ hcm).1
        (by linarith [mul_nonneg hcφ_pos.le (sq_nonneg ‖φHat - φ (N + 1)‖)])),
      lt_of_pow_lt_pow_left₀ 2 hε.le ((mul_lt_mul_iff_right₀ hcm).1
        (by linarith [mul_nonneg hcx_pos.le (sq_nonneg ‖xHat - x (N + 1)‖)]))⟩
  refine ⟨?_, ?_⟩ <;> rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop] <;>
    intro ε hε <;> obtain ⟨N₀, hN₀⟩ := hconv ε hε
  · exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN₀ n hn).1⟩
  · exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hN₀ n hn).2⟩

private lemma quadEval_coupling_sharp_lower_bound (hτ : 0 < τ) (hσ : 0 < σ)
    (φ₁ φ₂ : WithLp 2 (ℝ × X)) (u v : X) :
    Real.sqrt (σ * τ) / 2 *
        (((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) / Real.sqrt τ +
          (‖v‖ ^ 2 - ‖u‖ ^ 2) / Real.sqrt σ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ₁ - φ₂‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖v‖ ^ 2 - ‖u‖ ^ 2) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ‖v - u‖ ^ 2 ≤
      (2 * τ)⁻¹ * ‖φ₁ - φ₂‖ ^ 2 + (quadEval (φ₂ - φ₁) v - quadEval (φ₂ - φ₁) u) := by
  have hnorm_L2 : ‖φ₁ - φ₂‖ ^ 2 =
      ((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) ^ 2 +
        ‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]; rfl
  have hquad : quadEval (φ₂ - φ₁) v - quadEval (φ₂ - φ₁) u =
      ((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) * (‖v‖ ^ 2 - ‖u‖ ^ 2) +
        ⟪(WithLp.ofLp φ₂).2 - (WithLp.ofLp φ₁).2, v - u⟫_ℝ := by
    simp only [quadEval_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      inner_sub_left, inner_sub_right]; ring
  have hyoung : -(Real.sqrt (σ * τ) / (2 * τ) * ‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ ^ 2 +
      Real.sqrt (σ * τ) / (2 * σ) * ‖v - u‖ ^ 2) ≤
      ⟪(WithLp.ofLp φ₂).2 - (WithLp.ofLp φ₁).2, v - u⟫_ℝ := by
    have hid : Real.sqrt (σ * τ) / 2 *
        (‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ / Real.sqrt τ -
          ‖v - u‖ / Real.sqrt σ) ^ 2 =
        Real.sqrt (σ * τ) / (2 * τ) * ‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ ^ 2 +
          Real.sqrt (σ * τ) / (2 * σ) * ‖v - u‖ ^ 2 -
          ‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ * ‖v - u‖ := by
      rw [Real.sqrt_mul hσ.le τ, sub_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le]
      field_simp [hτ.ne', hσ.ne']; ring
    have hcs := (abs_le.1 (abs_real_inner_le_norm ((WithLp.ofLp φ₂).2 - (WithLp.ofLp φ₁).2)
      (v - u))).1
    rw [norm_sub_rev ((WithLp.ofLp φ₂).2) ((WithLp.ofLp φ₁).2)] at hcs
    linarith [show 0 ≤ Real.sqrt (σ * τ) / 2 *
      (‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ / Real.sqrt τ -
        ‖v - u‖ / Real.sqrt σ) ^ 2 by positivity]
  have hsq_id : Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) / Real.sqrt τ +
        (‖v‖ ^ 2 - ‖u‖ ^ 2) / Real.sqrt σ) ^ 2 =
      Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) ^ 2 +
        ((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) * (‖v‖ ^ 2 - ‖u‖ ^ 2) +
        Real.sqrt (σ * τ) / (2 * σ) * (‖v‖ ^ 2 - ‖u‖ ^ 2) ^ 2 := by
    rw [add_sq, div_pow, div_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hσ.le, Real.sqrt_mul hσ.le τ]
    field_simp [hτ.ne', hσ.ne']
  have hsplit : (2 * τ)⁻¹ * (((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) ^ 2 +
      ‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ ^ 2) -
      Real.sqrt (σ * τ) / (2 * τ) * ‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ ^ 2 =
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * (((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) ^ 2 +
        ‖(WithLp.ofLp φ₁).2 - (WithLp.ofLp φ₂).2‖ ^ 2) +
        Real.sqrt (σ * τ) / (2 * τ) * ((WithLp.ofLp φ₁).1 - (WithLp.ofLp φ₂).1) ^ 2 := by
    field_simp [hτ.ne']; ring
  rw [hquad, hnorm_L2]
  linarith

private lemma alg2Op_sharp_dissipation_sum_bound {xStar : X} {φStar : WithLp 2 (ℝ × X)}
    (hg : TauCeti.IsProper g) (hsad : IsFullQuadSaddle f g xStar φStar)
    (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1)
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1),
        (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
          Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) +
      ∑ i ∈ Finset.range (N + 1),
        Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
            (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) *
        ∑ i ∈ Finset.range (N + 1), ‖φ i - φ (i + 1)‖ ^ 2 ≤
      ((2 * σ)⁻¹ + aBar 0) * ‖xStar - x 0‖ ^ 2 + (2 * τ)⁻¹ * ‖φStar - φ 0‖ ^ 2 := by
  have hsad' := isFullQuadSaddle_iff.1 hsad
  have hf := halg.isProper_primal
  have hgStar := isProper_quadConjugate_of_ne_top hg hsad'.2.1
  have hcoe {u : X} {ψ : WithLp 2 (ℝ × X)} (hu : f u ≠ ⊤) (hψ : quadConjugate g ψ ≠ ⊤) :
      fullQuadLagrangian f g u ψ =
        (((f u).toReal + quadEval ψ u - (quadConjugate g ψ).toReal : ℝ) : EReal) := by
    rw [fullQuadLagrangian_apply]
    conv_lhs => rw [← EReal.coe_toReal hu (hf.ne_bot u), ← EReal.coe_toReal hψ (hgStar.ne_bot ψ)]
    rw [← EReal.coe_add, ← EReal.coe_sub]
  have hstep_nonpos (n : ℕ) :
      ((2 * σ)⁻¹ + aBar (n + 1)) * ‖xStar - x (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + aBar n) * (‖x n - x (n + 1)‖ ^ 2 - ‖xStar - x n‖ ^ 2) +
        (2 * τ)⁻¹ * (‖φStar - φ (n + 1)‖ ^ 2 - ‖φStar - φ n‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2) +
        ((quadEval (φ (n + 1) - φStar) (x (n + 1)) - quadEval (φ (n + 1) - φStar) (x n)) -
          (quadEval (φ n - φStar) (x n) - quadEval (φ n - φStar) (Nat.casesOn n (x 0) x))) +
        (quadEval (φ (n + 1) - φ n) (Nat.casesOn n (x 0) x) -
          quadEval (φ (n + 1) - φ n) (x n)) ≤ 0 := by
    have hstep := alg2Op_step_lagrangian_le hgStar hτ hσ halg xStar φStar n
    have h1 := hcoe hsad'.1 (alg2Op_dual_succ_ne_top hgStar hτ halg n)
    have h2 := hcoe (alg2Op_primal_succ_ne_top halg n) hsad'.2.1
    rw [h1, h2, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hstep
    have hgap := fullQuadLagrangian_saddle_gap_toReal_nonpos hg hτ halg hsad n
    rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe] at hgap
    exact hstep.trans hgap
  have hsum : ∑ n ∈ Finset.range (N + 1),
      (((2 * σ)⁻¹ + aBar (n + 1)) * ‖xStar - x (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + aBar n) * (‖x n - x (n + 1)‖ ^ 2 - ‖xStar - x n‖ ^ 2) +
        (2 * τ)⁻¹ * (‖φStar - φ (n + 1)‖ ^ 2 - ‖φStar - φ n‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2) +
        ((quadEval (φ (n + 1) - φStar) (x (n + 1)) - quadEval (φ (n + 1) - φStar) (x n)) -
          (quadEval (φ n - φStar) (x n) - quadEval (φ n - φStar) (Nat.casesOn n (x 0) x))) +
        (quadEval (φ (n + 1) - φ n) (Nat.casesOn n (x 0) x) -
          quadEval (φ (n + 1) - φ n) (x n))) ≤ 0 :=
    Finset.sum_nonpos fun n _ ↦ hstep_nonpos n
  let Fx : ℕ → ℝ := fun k ↦ ((2 * σ)⁻¹ + aBar k) * ‖xStar - x k‖ ^ 2
  let Fφ : ℕ → ℝ := fun k ↦ (2 * τ)⁻¹ * ‖φStar - φ k‖ ^ 2
  let Δ : ℕ → ℝ := fun k ↦
    quadEval (φ k - φStar) (x k) - quadEval (φ k - φStar) (Nat.casesOn k (x 0) x)
  let P : ℕ → ℝ := fun k ↦ ((2 * σ)⁻¹ + aBar k) * ‖x k - x (k + 1)‖ ^ 2
  let Q : ℕ → ℝ := fun k ↦ (2 * τ)⁻¹ * ‖φ k - φ (k + 1)‖ ^ 2
  let E : ℕ → ℝ := fun k ↦
    quadEval (φ (k + 1) - φ k) (Nat.casesOn k (x 0) x) - quadEval (φ (k + 1) - φ k) (x k)
  let dx : ℕ → ℝ := fun i ↦
    ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2
  let dsq : ℕ → ℝ := fun i ↦
    Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
        (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2
  have hrew : ∑ n ∈ Finset.range (N + 1),
      (((2 * σ)⁻¹ + aBar (n + 1)) * ‖xStar - x (n + 1)‖ ^ 2 +
        ((2 * σ)⁻¹ + aBar n) * (‖x n - x (n + 1)‖ ^ 2 - ‖xStar - x n‖ ^ 2) +
        (2 * τ)⁻¹ * (‖φStar - φ (n + 1)‖ ^ 2 - ‖φStar - φ n‖ ^ 2 + ‖φ n - φ (n + 1)‖ ^ 2) +
        ((quadEval (φ (n + 1) - φStar) (x (n + 1)) - quadEval (φ (n + 1) - φStar) (x n)) -
          (quadEval (φ n - φStar) (x n) - quadEval (φ n - φStar) (Nat.casesOn n (x 0) x))) +
        (quadEval (φ (n + 1) - φ n) (Nat.casesOn n (x 0) x) -
          quadEval (φ (n + 1) - φ n) (x n))) =
      (Fx (N + 1) - Fx 0) + (Fφ (N + 1) - Fφ 0) + (Δ (N + 1) - Δ 0) +
        (∑ n ∈ Finset.range (N + 1), P n + ∑ n ∈ Finset.range (N + 1), (Q n + E n)) := by
    rw [← Finset.sum_range_sub Fx (N + 1), ← Finset.sum_range_sub Fφ (N + 1),
      ← Finset.sum_range_sub Δ (N + 1), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [Fx, Fφ, Δ, P, Q, E]
    change _ = _ + ((quadEval (φ (n + 1) - φStar) (x (n + 1)) -
      quadEval (φ (n + 1) - φStar) (x n)) -
      (quadEval (φ n - φStar) (x n) - quadEval (φ n - φStar) (Nat.casesOn n (x 0) x))) + _
    ring
  rw [hrew, Finset.sum_range_succ P N, Finset.sum_range_succ' (fun n ↦ Q n + E n) N] at hsum
  have hΔ0 : Δ 0 = 0 := sub_self _
  have hcoup_top := quadEval_coupling_sharp_lower_bound hτ hσ φStar (φ (N + 1)) (x N) (x (N + 1))
  have hcoup_0 := quadEval_coupling_sharp_lower_bound hτ hσ (φ 0) (φ 1) (x 0) (x 0)
  have hcoup_mid : ∑ i ∈ Finset.range N,
      (dsq (i + 1) + (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ (i + 1) - φ (i + 2)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * ‖x i - x (i + 1)‖ ^ 2) ≤
      ∑ i ∈ Finset.range N, (Q (i + 1) + E (i + 1)) :=
    Finset.sum_le_sum fun i _ ↦ quadEval_coupling_sharp_lower_bound hτ hσ
      (φ (i + 1)) (φ (i + 2)) (x (i + 1)) (x i)
  have hmid_split : ∑ i ∈ Finset.range N,
      (dsq (i + 1) + (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φ (i + 1) - φ (i + 2)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * ‖x i - x (i + 1)‖ ^ 2) + ∑ i ∈ Finset.range N, P i =
      ∑ i ∈ Finset.range N, dx i + ∑ i ∈ Finset.range N, dsq (i + 1) +
        (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ∑ i ∈ Finset.range N, ‖φ (i + 1) - φ (i + 2)‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [P, dx]; field_simp [hσ.ne']; ring
  have hP_top : P N - Real.sqrt (σ * τ) / (2 * σ) * (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ‖x (N + 1) - x N‖ ^ 2 = dx N := by
    dsimp only [P, dx]; rw [norm_sub_rev (x (N + 1)) (x N)]; field_simp [hσ.ne']; ring
  have hdx_split : ∑ i ∈ Finset.range (N + 1), dx i = ∑ i ∈ Finset.range N, dx i + dx N :=
    Finset.sum_range_succ dx N
  have hdsq_split : ∑ i ∈ Finset.range (N + 1), dsq i =
      ∑ i ∈ Finset.range N, dsq (i + 1) + dsq 0 := Finset.sum_range_succ' dsq N
  have hφ_split : ∑ i ∈ Finset.range (N + 1), ‖φ i - φ (i + 1)‖ ^ 2 =
      ∑ i ∈ Finset.range N, ‖φ (i + 1) - φ (i + 2)‖ ^ 2 + ‖φ 0 - φ 1‖ ^ 2 :=
    Finset.sum_range_succ' (fun i ↦ ‖φ i - φ (i + 1)‖ ^ 2) N
  have hFx_nn : 0 ≤ Fx (N + 1) :=
    mul_nonneg (inv_two_mul_add_nonneg hσ ((isAlg2OpSeq_iff.1 halg).2.1 (N + 1))) (sq_nonneg _)
  have hsq_top_nn : 0 ≤ Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
        (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 := by positivity
  have hφ_top_nn : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φStar - φ (N + 1)‖ ^ 2 :=
    mul_nonneg (div_pos (sub_pos.2 (sqrt_mul_lt_one hτ hσ hτσ)) (by positivity)).le (sq_nonneg _)
  have hdsq0 : dsq 0 = Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp (φ 0)).1 - (WithLp.ofLp (φ 1)).1) / Real.sqrt τ +
        (‖x 0‖ ^ 2 - ‖x 0‖ ^ 2) / Real.sqrt σ) ^ 2 := rfl
  have hzero0 : Real.sqrt (σ * τ) / (2 * σ) * (‖x 0‖ ^ 2 - ‖x 0‖ ^ 2) ^ 2 = 0 := by simp
  have hzero1 : Real.sqrt (σ * τ) / (2 * σ) * ‖x 0 - x 0‖ ^ 2 = 0 := by simp
  change ∑ i ∈ Finset.range (N + 1), dx i + ∑ i ∈ Finset.range (N + 1), dsq i +
      (1 - Real.sqrt (σ * τ)) / (2 * τ) * ∑ i ∈ Finset.range (N + 1), ‖φ i - φ (i + 1)‖ ^ 2 ≤
    Fx 0 + Fφ 0
  rw [hdx_split, hdsq_split, hφ_split]
  have hFφ_Δ : Fφ (N + 1) + Δ (N + 1) = (2 * τ)⁻¹ * ‖φStar - φ (N + 1)‖ ^ 2 +
      (quadEval (φ (N + 1) - φStar) (x (N + 1)) - quadEval (φ (N + 1) - φStar) (x N)) := rfl
  have hQ0_E0 : Q 0 + E 0 = (2 * τ)⁻¹ * ‖φ 0 - φ 1‖ ^ 2 +
      (quadEval (φ 1 - φ 0) (x 0) - quadEval (φ 1 - φ 0) (x 0)) := rfl
  linarith

omit [InnerProductSpace ℝ X] in
private lemma alg2Op_sharp_step_nonneg (hτ : 0 < τ) (hσ : 0 < σ)
    {u v : X} {a : ℝ}
    (ha : 1 + (‖u‖ + ‖v‖) ^ 2 ≤ (1 + 2 * σ * a) / Real.sqrt (σ * τ)) :
    0 ≤ ((1 - Real.sqrt (σ * τ)) / (2 * σ) + a) * ‖u - v‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 := by
  have hnorm_diff : (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 * ‖u - v‖ ^ 2 := by
    have hsq : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [← sq_abs (‖u‖ - ‖v‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le u v) 2
    calc (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 = (‖u‖ + ‖v‖) ^ 2 * (‖u‖ - ‖v‖) ^ 2 := by ring
      _ ≤ (‖u‖ + ‖v‖) ^ 2 * ‖u - v‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hnorm_diff
    (show 0 ≤ Real.sqrt (σ * τ) / (2 * σ) by positivity)
  have h2 : 0 ≤ (1 - Real.sqrt (σ * τ) + 2 * σ * a - Real.sqrt (σ * τ) * (‖u‖ + ‖v‖) ^ 2) *
      (‖u - v‖ ^ 2 / (2 * σ)) :=
    mul_nonneg (step_coeff_nonneg_of_cond hτ hσ ha) (by positivity)
  have hid : ((1 - Real.sqrt (σ * τ)) / (2 * σ) + a) * ‖u - v‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * ((‖u‖ + ‖v‖) ^ 2 * ‖u - v‖ ^ 2) =
      (1 - Real.sqrt (σ * τ) + 2 * σ * a - Real.sqrt (σ * τ) * (‖u‖ + ‖v‖) ^ 2) *
        (‖u - v‖ ^ 2 / (2 * σ)) := by
    field_simp [hσ.ne']
  linarith

private lemma alg2Op_step_diffs_and_dx_summable {xStar : X} {φStar : WithLp 2 (ℝ × X)}
    (hg : TauCeti.IsProper g) (hsad : IsFullQuadSaddle f g xStar φStar)
    (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1)
    (ha_cond : ∀ n : ℕ,
      1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤ (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ))
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) :
    Tendsto (fun n ↦ φ (n + 1) - φ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Nat.casesOn n (x 0) x - x n) atTop (𝓝 0) ∧
      Summable (fun i ↦ ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
        Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) := by
  have halg' := isAlg2OpSeq_iff.1 halg
  have hcφ_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) :=
    div_pos (sub_pos.2 (sqrt_mul_lt_one hτ hσ hτσ)) (by positivity)
  set C₀ : ℝ := ((2 * σ)⁻¹ + aBar 0) * ‖xStar - x 0‖ ^ 2 + (2 * τ)⁻¹ * ‖φStar - φ 0‖ ^ 2
  have hC₀ : 0 ≤ C₀ := add_nonneg
    (mul_nonneg (inv_two_mul_add_nonneg hσ (halg'.2.1 0)) (sq_nonneg _))
    (mul_nonneg (by positivity) (sq_nonneg _))
  have hsharp := alg2Op_sharp_dissipation_sum_bound hg hsad hτ hσ hτσ halg
  let dx : ℕ → ℝ := fun i ↦
    ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
      Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2
  let dsq : ℕ → ℝ := fun i ↦
    Real.sqrt (σ * τ) / 2 *
      (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
        (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2
  have hdx_nn : ∀ i : ℕ, 0 ≤ dx i := fun i ↦ alg2Op_sharp_step_nonneg hτ hσ (ha_cond i)
  have hdsq_nn : ∀ i : ℕ, 0 ≤ dsq i := fun _ ↦ by positivity
  have hφ_diff : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop (𝓝 0) :=
    tendsto_sub_zero_of_sum_norm_sq_le hcφ_pos hC₀ fun N ↦ by
      have h1 : 0 ≤ ∑ i ∈ Finset.range (N + 1), dx i := Finset.sum_nonneg fun i _ ↦ hdx_nn i
      have h2 : 0 ≤ ∑ i ∈ Finset.range (N + 1), dsq i := Finset.sum_nonneg fun i _ ↦ hdsq_nn i
      linarith [hsharp N]
  have haφ_diff : Tendsto (fun i ↦ (WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1)
      atTop (𝓝 0) := by
    have hcont : Continuous (fun z : WithLp 2 (ℝ × X) ↦ -(WithLp.ofLp z).1) :=
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (α := ℝ) (β := X))).neg
    simpa only [Function.comp_def, WithLp.ofLp_sub, Prod.fst_sub, neg_sub, WithLp.ofLp_zero,
      Prod.fst_zero, neg_zero] using (hcont.tendsto 0).comp hφ_diff
  have hsq_zero : Tendsto (fun i ↦
      (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
        (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2)
      atTop (𝓝 0) := by
    have hlim : Tendsto dsq atTop (𝓝 0) :=
      (summable_of_sum_range_le (c := C₀) hdsq_nn fun N ↦ by
        cases N with
        | zero => simp [hC₀]
        | succ M =>
          have h1 : 0 ≤ ∑ i ∈ Finset.range (M + 1), dx i := Finset.sum_nonneg fun i _ ↦ hdx_nn i
          have h3 : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
              ∑ i ∈ Finset.range (M + 1), ‖φ i - φ (i + 1)‖ ^ 2 :=
            mul_nonneg hcφ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          linarith [hsharp M]).tendsto_atTop_zero
    have hc2 : 0 < Real.sqrt (σ * τ) / 2 := by positivity
    have hmul := hlim.const_mul ((Real.sqrt (σ * τ) / 2)⁻¹)
    rw [mul_zero] at hmul
    exact hmul.congr fun i ↦ by dsimp only [dsq]; rw [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul]
  have hnsq_step_zero : Tendsto (fun i ↦ (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) atTop (𝓝 0) := by
    have habs_zero : Tendsto (fun i ↦
        |((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
          (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ|)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    have hsub_zero := ((tendsto_zero_iff_abs_tendsto_zero _).2 habs_zero).sub
      (haφ_diff.div_const (Real.sqrt τ))
    have hσ_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
    have hprev_zero : Tendsto (fun i ↦
        ‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) atTop (𝓝 0) := by
      simpa only [add_sub_cancel_left, div_mul_cancel₀ _ hσ_ne, zero_div, sub_self, zero_mul] using
        hsub_zero.mul_const (Real.sqrt σ)
    have hstep_zero : Tendsto (fun i ↦ ‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 hprev_zero
    simpa only [zero_pow two_ne_zero] using hstep_zero.pow 2
  have hdx_sum : Summable dx :=
    summable_of_sum_range_le (c := C₀) hdx_nn fun N ↦ by
      cases N with
      | zero => simp [hC₀]
      | succ M =>
        have h2 : 0 ≤ ∑ i ∈ Finset.range (M + 1), dsq i := Finset.sum_nonneg fun i _ ↦ hdsq_nn i
        have h3 : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
            ∑ i ∈ Finset.range (M + 1), ‖φ i - φ (i + 1)‖ ^ 2 :=
          mul_nonneg hcφ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith [hsharp M]
  have hx_weighted_zero : Tendsto (fun i ↦
      ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [dx, sub_add_cancel, add_zero, mul_zero] using
      hdx_sum.tendsto_atTop_zero.add (hnsq_step_zero.const_mul (Real.sqrt (σ * τ) / (2 * σ)))
  have hx_pow4_zero : Tendsto (fun i ↦ (‖x i - x (i + 1)‖ ^ 2) ^ 2) atTop (𝓝 0) := by
    have hcx_pos : 0 < Real.sqrt (σ * τ) / (2 * σ) := by positivity
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
      (by simpa only [mul_zero] using hx_weighted_zero.const_mul ((Real.sqrt (σ * τ) / (2 * σ))⁻¹))
    have htri : ‖x i - x (i + 1)‖ ^ 2 ≤ (‖x i‖ + ‖x (i + 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    have hci : Real.sqrt (σ * τ) / (2 * σ) * ‖x i - x (i + 1)‖ ^ 2 ≤
        (1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i := by
      have hcond := step_coeff_nonneg_of_cond hτ hσ (ha_cond i)
      have h1 : Real.sqrt (σ * τ) * ‖x i - x (i + 1)‖ ^ 2 ≤
          1 - Real.sqrt (σ * τ) + 2 * σ * aBar i := by
        nlinarith [Real.sqrt_nonneg (σ * τ)]
      rw [show (1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i =
          (1 - Real.sqrt (σ * τ) + 2 * σ * aBar i) / (2 * σ) by field_simp [hσ.ne']]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hmul : Real.sqrt (σ * τ) / (2 * σ) * (‖x i - x (i + 1)‖ ^ 2) ^ 2 ≤
        ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 := by
      calc Real.sqrt (σ * τ) / (2 * σ) * (‖x i - x (i + 1)‖ ^ 2) ^ 2
          = (Real.sqrt (σ * τ) / (2 * σ) * ‖x i - x (i + 1)‖ ^ 2) * ‖x i - x (i + 1)‖ ^ 2 := by ring
        _ ≤ ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hci (sq_nonneg _)
    calc (‖x i - x (i + 1)‖ ^ 2) ^ 2
        = (Real.sqrt (σ * τ) / (2 * σ))⁻¹ *
            (Real.sqrt (σ * τ) / (2 * σ) * (‖x i - x (i + 1)‖ ^ 2) ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcx_pos.ne', one_mul]
      _ ≤ (Real.sqrt (σ * τ) / (2 * σ))⁻¹ *
            (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have hx_norm_sq_zero : Tendsto (fun i ↦ ‖x i - x (i + 1)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (sq_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hx_pow4_zero
  have hx_diff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using
      (Real.continuous_sqrt.tendsto 0).comp hx_norm_sq_zero
  have hx_prev : Tendsto (fun n ↦ Nat.casesOn n (x 0) x - x n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, show (fun n ↦ Nat.casesOn (n + 1) (x 0) x - x (n + 1)) =
      fun n ↦ -(x (n + 1) - x n) from funext fun n ↦ by change x n - x (n + 1) = _; abel]
    simpa only [neg_zero] using hx_diff.neg
  exact ⟨hφ_diff, hx_diff, hx_prev, hdx_sum⟩

private lemma alg2Op_dual_subseq_lift_tendsto {κ : ℕ → ℕ} (hκ_mono : StrictMono κ) {xHat : X}
    (hx_sub : Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xHat))
    (hφ_diff : Tendsto (fun n ↦ φ (n + 1) - φ n) atTop (𝓝 0))
    (hx_prev : Tendsto (fun n ↦ Nat.casesOn n (x 0) x - x n) atTop (𝓝 0)) :
    Tendsto (fun k ↦ τ⁻¹ • (φ (κ k) - φ (κ k + 1)) +
      ((2 : ℝ) • quadLift (x (κ k)) - quadLift (Nat.casesOn (κ k) (x 0) x))) atTop
      (𝓝 (quadLift xHat)) := by
  have hx_prev_sub : Tendsto (fun k ↦ Nat.casesOn (κ k) (x 0) x) atTop (𝓝 xHat) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hx_prev.comp hκ_mono.tendsto_atTop).add hx_sub
  have h1 : Tendsto (fun k ↦ τ⁻¹ • (φ (κ k) - φ (κ k + 1))) atTop
      (𝓝 (0 : WithLp 2 (ℝ × X))) := by
    rw [show (fun k ↦ τ⁻¹ • (φ (κ k) - φ (κ k + 1))) =
      fun k ↦ -(τ⁻¹ • (φ (κ k + 1) - φ (κ k))) from funext fun k ↦ by rw [← smul_neg, neg_sub]]
    simpa only [Function.comp_def, smul_zero, neg_zero] using
      ((hφ_diff.comp hκ_mono.tendsto_atTop).const_smul τ⁻¹).neg
  have h2 : Tendsto (fun k ↦ (2 : ℝ) • quadLift (x (κ k)) -
      quadLift (Nat.casesOn (κ k) (x 0) x)) atTop (𝓝 (quadLift xHat)) := by
    have h2a : Tendsto (fun k ↦ (2 : ℝ) • quadLift (x (κ k))) atTop
        (𝓝 ((2 : ℝ) • quadLift xHat)) :=
      (continuous_quadLift.continuousAt.tendsto.comp hx_sub).const_smul (2 : ℝ)
    have h2b : Tendsto (fun k ↦ quadLift (Nat.casesOn (κ k) (x 0) x)) atTop
        (𝓝 (quadLift xHat)) :=
      continuous_quadLift.continuousAt.tendsto.comp hx_prev_sub
    simpa only [two_smul, add_sub_cancel_right] using h2a.sub h2b
  simpa only [Function.comp_def, zero_add] using h1.add h2

end ClusterHelpers

/-- **Theorem 4.1(iii)**: finite-dimensional convergence
of `IsAlg2OpSeq` iterates `(x_n, φ_n)` to a KKT / saddle point `(xHat, φHat)` under
`LowerSemicontinuous f`, `TauCeti.IsProper g`, existence of a saddle point `(xStar, φStar)`,
`0 < τ`, `0 < σ`, `τ * σ < 1`, `¬ Tendsto aBar atTop atTop` (equivalently `liminf aBar < +∞`,
strictly weaker than global boundedness), `aBar n - aBar (n + 1) → 0`, and the step-size bound
`1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤ (1 + 2 * σ * aBar n) / √(σ * τ)`. -/
theorem alg2Op_tendsto_saddle
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {f g : X → EReal} {τ σ : ℝ} {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {xStar : X} {φStar : WithLp 2 (ℝ × X)}
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hsad : IsFullQuadSaddle f g xStar φStar) (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1)
    (ha_not_top : ¬ Tendsto aBar atTop atTop)
    (ha_diff : Tendsto (fun n ↦ aBar n - aBar (n + 1)) atTop (𝓝 0))
    (ha_cond : ∀ n : ℕ,
      1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤ (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ))
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) :
    ∃ xHat : X, ∃ φHat : WithLp 2 (ℝ × X),
      IsFullQuadSaddle f g xHat φHat ∧ Tendsto x atTop (𝓝 xHat) ∧ Tendsto φ atTop (𝓝 φHat) := by
  have hsad' := isFullQuadSaddle_iff.1 hsad
  have halg' := isAlg2OpSeq_iff.1 halg
  have hf := halg.isProper_primal; have hgStar := isProper_quadConjugate_of_ne_top hg hsad'.2.1
  obtain ⟨R, hR⟩ := alg2Op_bounded hg hsad hτ hσ hτσ ha_cond halg
  obtain ⟨hφ_diff, hx_diff, hx_prev, _⟩ :=
    alg2Op_step_diffs_and_dx_summable hg hsad hτ hσ hτσ ha_cond halg
  rw [tendsto_atTop] at ha_not_top; push Not at ha_not_top
  obtain ⟨B, hB_freq⟩ := ha_not_top
  obtain ⟨m, hm_mono, hm_lt⟩ := exists_strictMono_of_forall_exists (P := fun _ n ↦ aBar n < B)
    fun _ N ↦ Filter.frequently_atTop.1 hB_freq N
  have hfd_dual : FiniteDimensional ℝ (WithLp 2 (ℝ × X)) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × X)).symm.finiteDimensional
  have hps : ProperSpace (X × WithLp 2 (ℝ × X)) := FiniteDimensional.proper ℝ _
  obtain ⟨pHat, _, r, hr_mono, hr_lim⟩ :=
    (isCompact_closedBall (0 : X × WithLp 2 (ℝ × X)) R).tendsto_subseq
      (x := fun j ↦ (x (m j), φ (m j))) fun j ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (hR (m j)).1 (hR (m j)).2
  let κ : ℕ → ℕ := m ∘ r
  have hκ_mono : StrictMono κ := hm_mono.comp hr_mono
  have hκ_le : ∀ k : ℕ, aBar (κ k) ≤ B := fun k ↦ (hm_lt (r k)).le
  set xHat := pHat.1; set φHat := pHat.2
  have hx_sub : Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xHat) :=
    continuous_fst.continuousAt.tendsto.comp hr_lim
  have hφ_sub : Tendsto (fun k ↦ φ (κ k)) atTop (𝓝 φHat) :=
    continuous_snd.continuousAt.tendsto.comp hr_lim
  have hv_zero : Tendsto (fun k ↦ (σ⁻¹ + 2 * aBar (κ k)) • (x (κ k) - x (κ k + 1))) atTop
      (𝓝 (0 : X)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa only [Function.comp_def, mul_zero, norm_sub_rev] using
        (tendsto_norm_zero.comp (hx_diff.comp hκ_mono.tendsto_atTop)).const_mul (σ⁻¹ + 2 * B))
    have hnn : 0 ≤ σ⁻¹ + 2 * aBar (κ k) := by
      have := inv_two_mul_add_nonneg hσ (halg'.2.1 (κ k))
      have h2 : σ⁻¹ + 2 * aBar (κ k) = 2 * ((2 * σ)⁻¹ + aBar (κ k)) := by field_simp [hσ.ne']
      linarith
    rw [norm_smul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (by linarith [hκ_le k]) (norm_nonneg _)
  have hw_sub := alg2Op_dual_subseq_lift_tendsto (τ := τ) hκ_mono hx_sub hφ_diff hx_prev
  have hsad_hat : IsFullQuadSaddle f g xHat φHat :=
    (isFullQuadSaddle_iff_quadLift_mem_subdifferential hf hg).2
      ⟨alg2Op_cluster_dual_subdiff hgStar hτ hsad'.2.1 halg (by
        simpa only [Function.comp_def, add_sub_cancel, add_zero] using
          hφ_sub.add (hφ_diff.comp hκ_mono.tendsto_atTop)) hw_sub,
        alg2Op_cluster_primal_quadSubdiff hf_lsc hsad'.1 ha_diff halg hκ_mono hv_zero
          (by simpa only [Function.comp_def, add_sub_cancel, add_zero] using
            hx_sub.add (hx_diff.comp hκ_mono.tendsto_atTop))
          (by simpa only [Function.comp_def, add_sub_cancel, add_zero] using
            hφ_sub.add (hφ_diff.comp hκ_mono.tendsto_atTop))⟩
  exact ⟨xHat, φHat, hsad_hat, alg2Op_tendsto_of_cluster_saddle hg hτ hσ hτσ hκ_mono hκ_le ha_cond
    halg hsad_hat hx_sub hφ_sub hφ_diff hx_prev⟩

/-- Unconditional primal convergence and saddle-point cluster existence for Algorithm 2 under the
exact hypotheses of Theorem 4.1(iii) (`\label{thm: full lsc convergence-3}`, zero boundedness or
uniform-gap assumptions on `aBar`): the primal sequence `(x_n)` converges to `xHat` (with
`xHat = xStar` whenever `aBar n → +∞`), `(x_n, φ_n)` has a saddle-point cluster point
`(xHat, φHat)`, and the full dual sequence `(φ_n)` also converges to `φHat` whenever
`¬ Tendsto aBar atTop atTop`. -/
theorem alg2Op_tendsto_primal_and_exists_saddle_cluster
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {f g : X → EReal} {τ σ : ℝ} {x : ℕ → X} {φ : ℕ → WithLp 2 (ℝ × X)} {aBar : ℕ → ℝ}
    {xStar : X} {φStar : WithLp 2 (ℝ × X)}
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g)
    (hsad : IsFullQuadSaddle f g xStar φStar) (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1)
    (ha_diff : Tendsto (fun n ↦ aBar n - aBar (n + 1)) atTop (𝓝 0))
    (ha_cond : ∀ n : ℕ,
      1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤ (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ))
    (halg : IsAlg2OpSeq f g τ σ x φ aBar) :
    ∃ xHat : X, ∃ φHat : WithLp 2 (ℝ × X),
      IsFullQuadSaddle f g xHat φHat ∧
      Tendsto x atTop (𝓝 xHat) ∧
      (Tendsto aBar atTop atTop → xHat = xStar) ∧
      (∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xHat) ∧
        Tendsto (fun k ↦ φ (κ k)) atTop (𝓝 φHat)) ∧
      (¬ Tendsto aBar atTop atTop → Tendsto φ atTop (𝓝 φHat)) := by
  by_cases ha_top : Tendsto aBar atTop atTop
  · have hsad' := isFullQuadSaddle_iff.1 hsad
    have halg' := isAlg2OpSeq_iff.1 halg
    have hf := halg.isProper_primal; have hgStar := isProper_quadConjugate_of_ne_top hg hsad'.2.1
    obtain ⟨R, hR⟩ := alg2Op_bounded hg hsad hτ hσ hτσ ha_cond halg
    obtain ⟨hφ_diff, hx_diff, hx_prev, hdx_sum⟩ :=
      alg2Op_step_diffs_and_dx_summable hg hsad hτ hσ hτσ ha_cond halg
    have hcφ_pos : 0 < (1 - Real.sqrt (σ * τ)) / (2 * τ) :=
      div_pos (sub_pos.2 (sqrt_mul_lt_one hτ hσ hτσ)) (by positivity)
    set C₀ : ℝ := ((2 * σ)⁻¹ + aBar 0) * ‖xStar - x 0‖ ^ 2 + (2 * τ)⁻¹ * ‖φStar - φ 0‖ ^ 2
    have hC₀ : 0 ≤ C₀ := add_nonneg
      (mul_nonneg (inv_two_mul_add_nonneg hσ (halg'.2.1 0)) (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
    have hx_lyap (N : ℕ) : ((2 * σ)⁻¹ + aBar (N + 1)) * ‖xStar - x (N + 1)‖ ^ 2 ≤ C₀ := by
      have hsum := alg2Op_range_lagrangian_sum_toReal_le hf hgStar hτ hσ N
        (fun i _ ↦ halg'.1 i) (fun i _ ↦ halg'.2.2 i) hsad'.1 hsad'.2.1
      have hgap : ∑ i ∈ Finset.range (N + 1),
          ((fullQuadLagrangian f g xStar (φ (i + 1))).toReal -
            (fullQuadLagrangian f g (x (i + 1)) φStar).toReal) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ fullQuadLagrangian_saddle_gap_toReal_nonpos hg hτ halg hsad i
      have hsx := alg2Op_step_dissipation_sum_nonneg hτ hσ ha_cond (Finset.range (N + 1))
      have hsq_top : 0 ≤ Real.sqrt (σ * τ) / 2 *
          (((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (N + 1))).1) / Real.sqrt τ +
            (‖x (N + 1)‖ ^ 2 - ‖x N‖ ^ 2) / Real.sqrt σ) ^ 2 := by positivity
      have hφ_top : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) * ‖φStar - φ (N + 1)‖ ^ 2 :=
        mul_nonneg hcφ_pos.le (sq_nonneg _)
      have hsq_sum : 0 ≤ Real.sqrt (σ * τ) / 2 * ∑ i ∈ Finset.range (N + 1),
          (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt τ +
            (‖Nat.casesOn (motive := fun _ ↦ X) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) / Real.sqrt σ) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsφ : 0 ≤ (1 - Real.sqrt (σ * τ)) / (2 * τ) *
          ∑ i ∈ Finset.range (N + 1), ‖φ i - φ (i + 1)‖ ^ 2 :=
        mul_nonneg hcφ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        at hsum
      linarith
    have hx_lim : Tendsto x atTop (𝓝 xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
      have hsq_lim : Tendsto (fun N ↦ ‖x (N + 1) - xStar‖ ^ 2) atTop (𝓝 0) := by
        have hden : Tendsto (fun N ↦ (2 * σ)⁻¹ + aBar (N + 1)) atTop atTop :=
          tendsto_atTop_add_const_left _ _ ((tendsto_add_atTop_iff_nat 1).2 ha_top)
        have hrhs : Tendsto (fun N ↦ C₀ / ((2 * σ)⁻¹ + aBar (N + 1))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hden
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hrhs
        filter_upwards [hden.eventually_gt_atTop 0] with N hN
        rw [norm_sub_rev]
        exact (le_div_iff₀' hN).2 (hx_lyap N)
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    let M : ℝ := max (max 1 σ⁻¹)
      (2 * (Real.sqrt (σ * τ) / (2 * σ) * (2 * R) ^ 2 + |(1 - Real.sqrt (σ * τ)) / (2 * σ)| + 1))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      ((ha_top.eventually_ge_atTop M).and
        (ha_diff.eventually (Metric.ball_mem_nhds 0 zero_lt_one)))
    have hlin : ∀ k : ℕ, aBar (N₁ + k) ≤ aBar N₁ + (k : ℝ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hd := (hN₁ (N₁ + k) (Nat.le_add_right _ _)).2
        rw [Real.dist_eq, sub_zero] at hd
        have hle := (abs_lt.1 hd).1
        rw [← Nat.add_assoc]; push_cast; linarith
    have haBar_pos (i : ℕ) (hi : N₁ ≤ i) : 0 < aBar i :=
      lt_of_lt_of_le (by positivity)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hN₁ i hi).1)
    have hstep_dx (i : ℕ) (hi : N₁ ≤ i) :
        ‖(σ⁻¹ + 2 * aBar i) • (x i - x (i + 1))‖ ^ 2 / aBar i ≤
          18 * (((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
            Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2) := by
      have ha_ge := (hN₁ i hi).1
      have ha_pos := haBar_pos i hi
      have ha_ge_inv : σ⁻¹ ≤ aBar i :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha_ge
      have ha_ge_c : 2 * (Real.sqrt (σ * τ) / (2 * σ) * (2 * R) ^ 2 +
          |(1 - Real.sqrt (σ * τ)) / (2 * σ)| + 1) ≤ aBar i :=
        le_trans (le_max_right _ _) ha_ge
      have hnorm_diff : (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 ≤
          (2 * R) ^ 2 * ‖x i - x (i + 1)‖ ^ 2 := by
        have hsq : (‖x i‖ - ‖x (i + 1)‖) ^ 2 ≤ ‖x i - x (i + 1)‖ ^ 2 := by
          rw [← sq_abs (‖x i‖ - ‖x (i + 1)‖)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
        have hsumR : (‖x i‖ + ‖x (i + 1)‖) ^ 2 ≤ (2 * R) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [(hR i).1, (hR (i + 1)).1]) 2
        calc (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2
            = (‖x i‖ + ‖x (i + 1)‖) ^ 2 * (‖x i‖ - ‖x (i + 1)‖) ^ 2 := by ring
          _ ≤ (2 * R) ^ 2 * ‖x i - x (i + 1)‖ ^ 2 :=
              mul_le_mul hsumR hsq (sq_nonneg _) (sq_nonneg _)
      have hdx_ge : (1 / 2 : ℝ) * aBar i * ‖x i - x (i + 1)‖ ^ 2 ≤
          ((1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i) * ‖x i - x (i + 1)‖ ^ 2 -
            Real.sqrt (σ * τ) / (2 * σ) * (‖x i‖ ^ 2 - ‖x (i + 1)‖ ^ 2) ^ 2 := by
        have hcoef : (1 / 2 : ℝ) * aBar i ≤ (1 - Real.sqrt (σ * τ)) / (2 * σ) + aBar i -
            Real.sqrt (σ * τ) / (2 * σ) * (2 * R) ^ 2 := by
          linarith [neg_abs_le ((1 - Real.sqrt (σ * τ)) / (2 * σ))]
        have hmul1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x i - x (i + 1)‖)
        have hmul2 := mul_le_mul_of_nonneg_left hnorm_diff
          (show 0 ≤ Real.sqrt (σ * τ) / (2 * σ) by positivity)
        linarith
      have hnorm_v : ‖(σ⁻¹ + 2 * aBar i) • (x i - x (i + 1))‖ ^ 2 ≤
          9 * aBar i ^ 2 * ‖x i - x (i + 1)‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        have h3 : (σ⁻¹ + 2 * aBar i) ^ 2 ≤ (3 * aBar i) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith [sq_nonneg ‖x i - x (i + 1)‖]
      have hdiv : ‖(σ⁻¹ + 2 * aBar i) • (x i - x (i + 1))‖ ^ 2 / aBar i ≤
          9 * aBar i * ‖x i - x (i + 1)‖ ^ 2 := by
        rw [div_le_iff₀ ha_pos]; linarith
      linarith
    have hfreq_v : ∀ j N : ℕ, ∃ n ≥ N,
        ‖(σ⁻¹ + 2 * aBar n) • (x n - x (n + 1))‖ < 1 / ((j : ℝ) + 1) := by
      intro j N
      by_contra hno; push Not at hno
      set N₂ : ℕ := max N N₁
      have ha1_pos : 0 < aBar N₁ + 1 := by linarith [haBar_pos N₁ le_rfl]
      have hε_pos : 0 < 1 / ((j : ℝ) + 1) := by positivity
      have hcomp : Summable (fun k : ℕ ↦
          (1 / ((j : ℝ) + 1)) ^ 2 / ((aBar N₁ + 1) * ((k + N₂ : ℕ) : ℝ) + (aBar N₁ + 1))) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (((summable_nat_add_iff N₂).2 hdx_sum).mul_left 18)
        have hi_N : N ≤ k + N₂ := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
        have hi_N1 : N₁ ≤ k + N₂ := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
        have ha_le : aBar (k + N₂) ≤ (aBar N₁ + 1) * ((k + N₂ : ℕ) : ℝ) + (aBar N₁ + 1) := by
          have h1 := hlin (k + N₂ - N₁)
          rw [Nat.add_sub_cancel' hi_N1] at h1
          have h2 : ((k + N₂ - N₁ : ℕ) : ℝ) ≤ ((k + N₂ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
          have ha_ge1 : 1 ≤ aBar N₁ :=
            le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hN₁ N₁ le_rfl).1
          nlinarith [show (0 : ℝ) ≤ ((k + N₂ : ℕ) : ℝ) by positivity]
        have hstep := hstep_dx (k + N₂) hi_N1
        have hv_ge : (1 / ((j : ℝ) + 1)) ^ 2 ≤
            ‖(σ⁻¹ + 2 * aBar (k + N₂)) • (x (k + N₂) - x (k + N₂ + 1))‖ ^ 2 :=
          pow_le_pow_left₀ hε_pos.le (hno (k + N₂) hi_N) 2
        have h1 : (1 / ((j : ℝ) + 1)) ^ 2 / ((aBar N₁ + 1) * ((k + N₂ : ℕ) : ℝ) + (aBar N₁ + 1)) ≤
            (1 / ((j : ℝ) + 1)) ^ 2 / aBar (k + N₂) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (haBar_pos (k + N₂) hi_N1) ha_le
        have h2 : (1 / ((j : ℝ) + 1)) ^ 2 / aBar (k + N₂) ≤
            ‖(σ⁻¹ + 2 * aBar (k + N₂)) • (x (k + N₂) - x (k + N₂ + 1))‖ ^ 2 / aBar (k + N₂) :=
          div_le_div_of_nonneg_right hv_ge (haBar_pos (k + N₂) hi_N1).le
        exact (h1.trans h2).trans hstep
      have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + N₂ : ℕ) : ℝ) + 1)) := by
        have hscale := hcomp.mul_left ((aBar N₁ + 1) / (1 / ((j : ℝ) + 1)) ^ 2)
        refine hscale.congr fun k ↦ ?_
        have hden_ne : ((k + N₂ : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have h1 : (aBar N₁ + 1) * ((k + N₂ : ℕ) : ℝ) + (aBar N₁ + 1) =
            (aBar N₁ + 1) * (((k + N₂ : ℕ) : ℝ) + 1) := by ring
        rw [h1]; field_simp [ha1_pos.ne', hε_pos.ne', hden_ne]
      exact not_summable_one_div_succ ((summable_nat_add_iff N₂).1 hshift)
    obtain ⟨m, hm_mono, hm_lt⟩ := exists_strictMono_of_forall_exists hfreq_v
    have hfd_dual : FiniteDimensional ℝ (WithLp 2 (ℝ × X)) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × X)).symm.finiteDimensional
    have hps_dual : ProperSpace (WithLp 2 (ℝ × X)) := FiniteDimensional.proper ℝ _
    obtain ⟨φHat, _, r, hr_mono, hr_lim⟩ :=
      (isCompact_closedBall (0 : WithLp 2 (ℝ × X)) R).tendsto_subseq
        (x := fun j ↦ φ (m j)) fun j ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hR (m j)).2
    let κ : ℕ → ℕ := m ∘ r
    have hκ_mono : StrictMono κ := hm_mono.comp hr_mono
    have hx_sub : Tendsto (fun k ↦ x (κ k)) atTop (𝓝 xStar) := hx_lim.comp hκ_mono.tendsto_atTop
    have hφ_sub : Tendsto (fun k ↦ φ (κ k)) atTop (𝓝 φHat) := hr_lim
    have hv_zero : Tendsto (fun k ↦ (σ⁻¹ + 2 * aBar (κ k)) • (x (κ k) - x (κ k + 1))) atTop
        (𝓝 (0 : X)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((r k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hr_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hm_lt (r k)).le) hinv
    have hw_sub := alg2Op_dual_subseq_lift_tendsto (τ := τ) hκ_mono hx_sub hφ_diff hx_prev
    have hsad_hat : IsFullQuadSaddle f g xStar φHat :=
      (isFullQuadSaddle_iff_quadLift_mem_subdifferential hf hg).2
        ⟨alg2Op_cluster_dual_subdiff hgStar hτ hsad'.2.1 halg (by
          simpa only [Function.comp_def, add_sub_cancel, add_zero] using
            hφ_sub.add (hφ_diff.comp hκ_mono.tendsto_atTop)) hw_sub,
          alg2Op_cluster_primal_quadSubdiff hf_lsc hsad'.1 ha_diff halg hκ_mono hv_zero
            (by simpa only [Function.comp_def, add_sub_cancel, add_zero] using
              hx_sub.add (hx_diff.comp hκ_mono.tendsto_atTop))
            (by simpa only [Function.comp_def, add_sub_cancel, add_zero] using
              hφ_sub.add (hφ_diff.comp hκ_mono.tendsto_atTop))⟩
    exact ⟨xStar, φHat, hsad_hat, hx_lim, fun _ ↦ rfl, ⟨κ, hκ_mono, hx_sub, hφ_sub⟩,
      fun h ↦ absurd ha_top h⟩
  · obtain ⟨xHat, φHat, hsad_hat, hx_lim, hφ_lim⟩ :=
      alg2Op_tendsto_saddle hf_lsc hg hsad hτ hσ hτσ ha_top ha_diff ha_cond halg
    exact ⟨xHat, φHat, hsad_hat, hx_lim, fun h ↦ absurd h ha_top,
      ⟨id, strictMono_id, hx_lim, hφ_lim⟩, fun _ ↦ hφ_lim⟩

/-! ### Non-vacuity witness for Theorem 4.1 -/

section FullQuadWitnesses

private def witnessQuad : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)

private lemma witnessQuad_eq : witnessQuad = fun x : ℝ ↦ ((1 * ‖x‖ ^ 2 : ℝ) : EReal) :=
  funext fun x ↦ by simp [witnessQuad]

private lemma witnessQuad_saddle :
    IsFullQuadSaddle witnessQuad witnessQuad 0 (WithLp.toLp 2 (-1, 0)) := by
  have hconj : quadConjugate witnessQuad (WithLp.toLp 2 (-1, 0)) = 0 := by
    rw [witnessQuad_eq, quadConjugate_mul_norm_sq_of_eq_zero rfl rfl]
  have hz : fullQuadLagrangian witnessQuad witnessQuad 0 (WithLp.toLp 2 (-1, 0)) = 0 := by
    simp only [fullQuadLagrangian_apply, witnessQuad, quadEval_apply, inner_zero_right]
    rw [hconj, sub_zero]
    norm_num
  refine isFullQuadSaddle_iff.2 ⟨EReal.coe_ne_top _, by rw [hconj]; exact EReal.zero_ne_top,
      fun x φ ↦ ⟨?_, ?_⟩⟩
  · have h0 : 0 ≤ quadConjugate witnessQuad φ := by
      simpa [witnessQuad] using sub_le_quadConjugate witnessQuad 0 φ
    have hl : fullQuadLagrangian witnessQuad witnessQuad 0 φ = -quadConjugate witnessQuad φ := by
      simp only [fullQuadLagrangian_apply, witnessQuad, quadEval_apply, inner_zero_right]
      have hzero : ((0 ^ 2 : ℝ) : EReal) + ((-(WithLp.ofLp φ).1 * ‖(0 : ℝ)‖ ^ 2 + 0 : ℝ) :
          EReal) = 0 := by norm_num
      rw [hzero, zero_sub]
    rw [hz, hl, ← neg_zero]
    exact EReal.neg_le_neg_iff.2 h0
  · rw [hz, fullQuadLagrangian_apply, hconj, sub_zero]
    simp only [witnessQuad, quadEval_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
      sq_abs]
    change 0 ≤ ((x ^ 2 : ℝ) : EReal) + (((-(-1 : ℝ) * x ^ 2 + x * 0 : ℝ)) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg x]

private lemma witnessProxStep_exists (c : WithLp 2 (ℝ × ℝ)) :
    ∃ φ₁ : WithLp 2 (ℝ × ℝ), IsMinOn (fun z : WithLp 2 (ℝ × ℝ) ↦
      quadConjugate witnessQuad z + ((2 * ‖z - c‖ ^ 2 : ℝ) : EReal)) Set.univ φ₁ := by
  let h : WithLp 2 (ℝ × ℝ) → EReal := fun z ↦
    quadConjugate witnessQuad z + ((2 * ‖z - c‖ ^ 2 : ℝ) : EReal)
  have hlsc : LowerSemicontinuous h :=
    (lowerSemicontinuous_quadConjugate witnessQuad).add'
      (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-1, 0)
  let R : ℝ := ‖c‖ + ‖z₀ - c‖ + 1
  have hz₀_mem : z₀ ∈ Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z₀‖ = ‖(z₀ - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z₀ - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ R := by dsimp only [R]; linarith
  have hfd : FiniteDimensional ℝ (WithLp 2 (ℝ × ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.finiteDimensional
  have hps : ProperSpace (WithLp 2 (ℝ × ℝ)) := FiniteDimensional.proper ℝ _
  obtain ⟨φ₁, _, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨z₀, hz₀_mem⟩ (isCompact_closedBall (0 : WithLp 2 (ℝ × ℝ)) R)
  refine ⟨φ₁, isMinOn_univ_iff.2 fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R
  · exact hmin hz
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hle_norm : ‖z₀ - c‖ ≤ ‖z - c‖ := by
      have h1 : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
      dsimp only [R] at hz; linarith
    have hz₀_le : h z₀ ≤ h z := by
      dsimp only [h]
      have hg0 : quadConjugate witnessQuad z₀ = 0 := by
        rw [witnessQuad_eq]; exact quadConjugate_mul_norm_sq_of_eq_zero rfl rfl
      have hgz : 0 ≤ quadConjugate witnessQuad z := by
        simpa [witnessQuad] using sub_le_quadConjugate witnessQuad 0 z
      have hsq : ((2 * ‖z₀ - c‖ ^ 2 : ℝ) : EReal) ≤ ((2 * ‖z - c‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 (by nlinarith [norm_nonneg (z₀ - c), norm_nonneg (z - c)])
      rw [hg0, zero_add]; exact le_trans hsq (by simpa using add_le_add hgz le_rfl)
    exact (hmin hz₀_mem).trans hz₀_le

private noncomputable def witnessProxStep (c : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  (witnessProxStep_exists c).choose

private noncomputable def witnessState : ℕ → ℝ × ℝ × WithLp 2 (ℝ × ℝ)
  | 0 => (1 / 16, 1 / 16, WithLp.toLp 2 (-1, 0))
  | n + 1 =>
      let (xPrev, x₀, φ₀) := witnessState n
      let φ₁ := witnessProxStep (φ₀ + (1 / 4 : ℝ) • ((2 : ℝ) • quadLift x₀ - quadLift xPrev))
      (x₀, (8 * x₀ - (WithLp.ofLp φ₁).2) / (10 - 2 * (WithLp.ofLp φ₁).1), φ₁)

private noncomputable def witnessSeq (n : ℕ) : ℝ × WithLp 2 (ℝ × ℝ) :=
  ((witnessState n).2.1, (witnessState n).2.2)

private lemma witnessState_fst_eq (n : ℕ) :
    (witnessState n).1 =
      Nat.casesOn (motive := fun _ ↦ ℝ) n (witnessSeq 0).1 (fun k ↦ (witnessSeq k).1) := by
  cases n <;> rfl

private lemma witnessSeq_dual_min (n : ℕ) :
    IsMinOn (fun z : WithLp 2 (ℝ × ℝ) ↦ quadConjugate witnessQuad z +
      ((((2 * (1 / 4 : ℝ))⁻¹ * ‖z - (witnessSeq n).2 -
        (1 / 4 : ℝ) • ((2 : ℝ) • quadLift (witnessSeq n).1 -
          quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (witnessSeq 0).1
            (fun k ↦ (witnessSeq k).1)))‖ ^ 2 : ℝ) : EReal)))
      Set.univ (witnessSeq (n + 1)).2 := by
  have h2 : (2 * (1 / 4 : ℝ))⁻¹ = 2 := by norm_num
  have hsucc : (witnessSeq (n + 1)).2 = witnessProxStep ((witnessSeq n).2 +
      (1 / 4 : ℝ) • ((2 : ℝ) • quadLift (witnessSeq n).1 - quadLift (witnessState n).1)) := rfl
  rw [hsucc, witnessState_fst_eq n]
  dsimp only [witnessProxStep]
  simpa only [h2, sub_sub] using (witnessProxStep_exists _).choose_spec

private lemma witnessSeq_a_ge_neg_one (n : ℕ) :
    -1 ≤ (WithLp.ofLp (witnessSeq (n + 1)).2).1 := by
  by_contra hlt; push Not at hlt
  have htop : quadConjugate witnessQuad (witnessSeq (n + 1)).2 = ⊤ := by
    rw [witnessQuad_eq]; exact quadConjugate_mul_norm_sq_of_gt (c := 1) hlt
  have hle := isMinOn_univ_iff.1 (witnessSeq_dual_min n) (WithLp.toLp 2 (-1, 0))
  rw [htop, EReal.top_add_coe, witnessQuad_eq,
    quadConjugate_mul_norm_sq_of_eq_zero (φ := WithLp.toLp 2 (-1, 0)) rfl rfl, zero_add] at hle
  exact EReal.coe_ne_top _ (top_le_iff.1 hle)

private lemma witnessSeq_primal_of_a_le_one {n : ℕ}
    (ha : (WithLp.ofLp (witnessSeq (n + 1)).2).1 ≤ 1) :
    WithLp.toLp 2 (2, ((1 / 4 : ℝ)⁻¹ + 2 * 2) • (witnessSeq n).1) -
      WithLp.toLp 2 (2, ((1 / 4 : ℝ)⁻¹ + 2 * 2) • (witnessSeq (n + 1)).1) -
      (witnessSeq (n + 1)).2 ∈ quadSubdifferential witnessQuad (witnessSeq (n + 1)).1 := by
  set a₁ := (WithLp.ofLp (witnessSeq (n + 1)).2).1
  set u₁ := (WithLp.ofLp (witnessSeq (n + 1)).2).2
  set x₀ := (witnessSeq n).1
  set x₁ := (witnessSeq (n + 1)).1
  have hden : 10 - 2 * a₁ ≠ 0 := by linarith [witnessSeq_a_ge_neg_one n]
  have hx₁ : x₁ = (8 * x₀ - u₁) / (10 - 2 * a₁) := rfl
  have hrel : ((1 / 4 : ℝ)⁻¹ + 2 * 2) * x₀ - ((1 / 4 : ℝ)⁻¹ + 2 * 2) * x₁ - u₁ =
      (2 - 2 * a₁) * x₁ := by
    rw [hx₁]; field_simp [hden]; ring
  refine mem_quadSubdifferential_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
  simp only [witnessQuad, quadEval_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  change x₁ ^ 2 + (-(2 - 2 - a₁) * z ^ 2 +
    z * (((1 / 4 : ℝ)⁻¹ + 2 * 2) * x₀ - ((1 / 4 : ℝ)⁻¹ + 2 * 2) * x₁ - u₁) -
    (-(2 - 2 - a₁) * x₁ ^ 2 +
      x₁ * (((1 / 4 : ℝ)⁻¹ + 2 * 2) * x₀ - ((1 / 4 : ℝ)⁻¹ + 2 * 2) * x₁ - u₁))) ≤ z ^ 2
  rw [hrel, show (2 : ℝ) - 2 - a₁ = -a₁ by ring]
  nlinarith [sq_nonneg (z - x₁)]

/-- Concrete non-vacuity witness on `X = ℝ` with `f(x) = x^2` and `g(x) = x^2`: all hypotheses
of Theorem 4.1 hold jointly on a non-stationary sequence converging to a saddle point
`(0, (aHat, 0))` with `aHat ≥ -1`. -/
theorem exists_alg2OpSeq_nontrivial_witness :
    let f : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    let g : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    ∃ (τ σ : ℝ) (x : ℕ → ℝ) (φ : ℕ → WithLp 2 (ℝ × ℝ)) (aBar : ℕ → ℝ)
      (xStar : ℝ) (φStar : WithLp 2 (ℝ × ℝ)) (aHat : ℝ),
      LowerSemicontinuous f ∧ TauCeti.IsProper f ∧ TauCeti.IsProper g ∧
      IsFullQuadSaddle f g xStar φStar ∧
      0 < τ ∧ 0 < σ ∧ τ * σ < 1 ∧
      ¬ Tendsto aBar atTop atTop ∧
      Tendsto (fun n ↦ aBar n - aBar (n + 1)) atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤ (1 + 2 * σ * aBar n) / Real.sqrt (σ * τ)) ∧
      IsAlg2OpSeq f g τ σ x φ aBar ∧
      (x 1 ≠ x 0 ∨ φ 1 ≠ φ 0) ∧
      -1 ≤ aHat ∧ IsFullQuadSaddle f g 0 (WithLp.toLp 2 (aHat, 0)) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto φ atTop (𝓝 (WithLp.toLp 2 (aHat, 0))) := by
  let x : ℕ → ℝ := fun n ↦ (witnessSeq n).1
  let φ : ℕ → WithLp 2 (ℝ × ℝ) := fun n ↦ (witnessSeq n).2
  let φStar : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-1, 0)
  have hf_prop : TauCeti.IsProper witnessQuad :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hwit_sad' := isFullQuadSaddle_iff.1 witnessQuad_saddle
  have hgStar : TauCeti.IsProper (quadConjugate witnessQuad) :=
    isProper_quadConjugate_of_ne_top hf_prop hwit_sad'.2.1
  have hnonexp (n : ℕ) :
      ‖φ (n + 1) - φStar‖ ≤ ‖φ n - φStar‖ +
        (1 / 4 : ℝ) * (2 * ‖quadLift (x n)‖ +
          ‖quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x)‖) := by
    let c := φ n + (1 / 4 : ℝ) • ((2 : ℝ) • quadLift (x n) -
      quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x))
    have hsub1 := quadConjugate_isMinOn_mem_subdifferential hgStar (by norm_num : (0 : ℝ) < 1 / 4)
      (witnessSeq_dual_min n)
    have hq0 : quadLift (0 : ℝ) = 0 := by
      apply WithLp.ofLp_injective; ext <;> simp [quadLift_apply]
    have hsub0 : (0 : WithLp 2 (ℝ × ℝ)) ∈
        TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × ℝ))) (quadConjugate witnessQuad) φStar := by
      have h0 := ((isFullQuadSaddle_iff_quadLift_mem_subdifferential hf_prop hf_prop).1
        witnessQuad_saddle).1
      rwa [hq0] at h0
    have hmono := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (WithLp 2 (ℝ × ℝ))) hsub1
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hsub0)
    have hmono0 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (WithLp 2 (ℝ × ℝ))) hsub0
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hsub1)
    simp only [innerₗ_apply_apply] at hmono hmono0
    rw [inner_zero_right, add_zero] at hmono0
    have hinv4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
    rw [hinv4, inner_add_right, real_inner_smul_right] at hmono
    change (quadConjugate witnessQuad (φ (n + 1))).toReal +
        (4 * ⟪φStar - φ (n + 1), φ n - φ (n + 1)⟫_ℝ +
          ⟪φStar - φ (n + 1), (2 : ℝ) • quadLift (x n) -
            quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x)⟫_ℝ) ≤
      (quadConjugate witnessQuad φStar).toReal at hmono
    change (quadConjugate witnessQuad φStar).toReal ≤
      (quadConjugate witnessQuad (φ (n + 1))).toReal at hmono0
    have hinner_le : ⟪φ (n + 1) - φStar, φ (n + 1) - c⟫_ℝ ≤ 0 := by
      have h1 : ⟪c - φ (n + 1), φStar - φ (n + 1)⟫_ℝ ≤ 0 := by
        rw [real_inner_comm]
        dsimp only [c]
        rw [show φ n + (1 / 4 : ℝ) • ((2 : ℝ) • quadLift (x n) -
            quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x)) - φ (n + 1) =
          (φ n - φ (n + 1)) + (1 / 4 : ℝ) • ((2 : ℝ) • quadLift (x n) -
            quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x)) by abel,
          inner_add_right, real_inner_smul_right]
        linarith
      rw [show φ (n + 1) - c = -(c - φ (n + 1)) by abel,
        show φ (n + 1) - φStar = -(φStar - φ (n + 1)) by abel,
        inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
      exact h1
    have hsq : ‖φ (n + 1) - φStar‖ ^ 2 ≤ ‖φ (n + 1) - φStar‖ * ‖c - φStar‖ := by
      calc ‖φ (n + 1) - φStar‖ ^ 2 = ⟪φ (n + 1) - φStar, φ (n + 1) - φStar⟫_ℝ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪φ (n + 1) - φStar, φ (n + 1) - c⟫_ℝ + ⟪φ (n + 1) - φStar, c - φStar⟫_ℝ := by
            rw [← inner_add_right, sub_add_sub_cancel]
        _ ≤ 0 + ‖φ (n + 1) - φStar‖ * ‖c - φStar‖ :=
            add_le_add hinner_le (real_inner_le_norm _ _)
        _ = ‖φ (n + 1) - φStar‖ * ‖c - φStar‖ := zero_add _
    have hle_c : ‖φ (n + 1) - φStar‖ ≤ ‖c - φStar‖ := by
      rcases eq_or_ne ‖φ (n + 1) - φStar‖ 0 with hz | hnz
      · rw [hz]; exact norm_nonneg _
      · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq)
          (lt_of_le_of_ne (norm_nonneg _) hnz.symm)
    have htri : ‖c - φStar‖ ≤ ‖φ n - φStar‖ +
        (1 / 4 : ℝ) * (2 * ‖quadLift (x n)‖ +
          ‖quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x)‖) := by
      have hc_eq : c - φStar = (φ n - φStar) + (1 / 4 : ℝ) • ((2 : ℝ) • quadLift (x n) -
          quadLift (Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x)) := by dsimp only [c]; abel
      rw [hc_eq]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl))
        (by norm_num)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact hle_c.trans htri
  have hlift_bd {y : ℝ} (hy : |y| ≤ 1 / 4) : ‖quadLift y‖ ≤ 1 := by
    have hsq : ‖quadLift y‖ ^ 2 ≤ 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [quadLift_apply, Real.norm_eq_abs, sq_abs]
      change (-y ^ 2) ^ 2 + y ^ 2 ≤ 1
      have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.1 hy]
      nlinarith [sq_nonneg y]
    nlinarith [norm_nonneg (quadLift y)]
  have hstep_a_le_one (n : ℕ) (hx : |x n| ≤ 1 / 4)
      (hxPrev : |Nat.casesOn (motive := fun _ ↦ ℝ) n (x 0) x| ≤ 1 / 4)
      (hφ : ‖φ n - φStar‖ ≤ 1 / 4) :
      ‖φ (n + 1) - φStar‖ ≤ 1 ∧ (WithLp.ofLp (φ (n + 1))).1 ≤ 1 := by
    have hbd : ‖φ (n + 1) - φStar‖ ≤ 1 := by
      linarith [hnonexp n, hlift_bd hx, hlift_bd hxPrev]
    have hcomp : |(WithLp.ofLp (φ (n + 1))).1 - (-1)| ≤ ‖φ (n + 1) - φStar‖ := by
      have h1 : ((WithLp.ofLp (φ (n + 1))).1 - (-1)) ^ 2 ≤ ‖φ (n + 1) - φStar‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((WithLp.ofLp (φ (n + 1))).1 - (-1)) ^ 2 ≤
          ((WithLp.ofLp (φ (n + 1))).1 - (-1)) ^ 2 + ((WithLp.ofLp (φ (n + 1))).2 - 0) ^ 2
        linarith [sq_nonneg ((WithLp.ofLp (φ (n + 1))).2 - 0)]
      rw [← sq_abs ((WithLp.ofLp (φ (n + 1))).1 - (-1))] at h1
      nlinarith [abs_nonneg ((WithLp.ofLp (φ (n + 1))).1 - (-1)), norm_nonneg (φ (n + 1) - φStar)]
    exact ⟨hbd, by linarith [(abs_le.1 (hcomp.trans hbd)).2]⟩
  have hind' : ∀ N : ℕ, ∀ k ≤ N,
      4 * (x k) ^ 2 + (1 / 4 : ℝ) * ‖φStar - φ k‖ ^ 2 ≤ 1 / 64 ∧
        (WithLp.ofLp (φ (k + 1))).1 ≤ 1 := by
    intro N; induction N with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      have hlyap0 : 4 * (x 0) ^ 2 + (1 / 4 : ℝ) * ‖φStar - φ 0‖ ^ 2 ≤ 1 / 64 := by
        have hx0 : x 0 = 1 / 16 := rfl
        have hφ0 : φStar - φ 0 = 0 := sub_self _
        rw [hx0, hφ0, norm_zero]; norm_num
      have hx0_abs : |x 0| ≤ 1 / 4 := by change |(1 / 16 : ℝ)| ≤ 1 / 4; norm_num
      exact ⟨hlyap0, (hstep_a_le_one 0 hx0_abs (by simpa using hx0_abs)
        (by rw [show φ 0 - φStar = 0 from sub_self _, norm_zero]; norm_num)).2⟩
    | succ m ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hk) with hlt | rfl
      · exact ih k (Nat.lt_succ_iff.1 hlt)
      · have hx_le (i : ℕ) (hi : i ≤ m) : |x i| ≤ 1 / 16 := by
          have h1 := (ih i hi).1
          have h2 : (x i) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by linarith [sq_nonneg ‖φStar - φ i‖]
          rw [← sq_abs (x i)] at h2
          nlinarith [abs_nonneg (x i)]
        have hφ_le (i : ℕ) (hi : i ≤ m) : ‖φ i - φStar‖ ≤ 1 / 4 := by
          have h1 := (ih i hi).1
          have h2 : ‖φStar - φ i‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith [sq_nonneg (x i)]
          rw [norm_sub_rev] at h2
          nlinarith [norm_nonneg (φ i - φStar)]
        have hxPrev_m : |Nat.casesOn (motive := fun _ ↦ ℝ) m (x 0) x| ≤ 1 / 4 := by
          cases m with
          | zero => exact (hx_le 0 le_rfl).trans (by norm_num)
          | succ p => exact (hx_le p (Nat.le_succ p)).trans (by norm_num)
        have hφm1_bd : ‖φ (m + 1) - φStar‖ ≤ 1 :=
          (hstep_a_le_one m ((hx_le m le_rfl).trans (by norm_num)) hxPrev_m
            (hφ_le m le_rfl)).1
        have hu_bd : |(WithLp.ofLp (φ (m + 1))).2| ≤ 1 := by
          have hcomp : ((WithLp.ofLp (φ (m + 1))).2 - 0) ^ 2 ≤ ‖φ (m + 1) - φStar‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            simp only [Real.norm_eq_abs, sq_abs]
            change ((WithLp.ofLp (φ (m + 1))).2 - 0) ^ 2 ≤
              ((WithLp.ofLp (φ (m + 1))).1 - (-1)) ^ 2 + ((WithLp.ofLp (φ (m + 1))).2 - 0) ^ 2
            linarith [sq_nonneg ((WithLp.ofLp (φ (m + 1))).1 - (-1))]
          rw [sub_zero, ← sq_abs (WithLp.ofLp (φ (m + 1))).2] at hcomp
          nlinarith [abs_nonneg (WithLp.ofLp (φ (m + 1))).2, norm_nonneg (φ (m + 1) - φStar)]
        have hxm1_abs : |x (m + 1)| ≤ 3 / 16 := by
          have hden : 8 ≤ 10 - 2 * (WithLp.ofLp (φ (m + 1))).1 := by linarith [(ih m le_rfl).2]
          have hnum : |8 * x m - (WithLp.ofLp (φ (m + 1))).2| ≤ 3 / 2 := by
            calc |8 * x m - (WithLp.ofLp (φ (m + 1))).2|
                ≤ |8 * x m| + |(WithLp.ofLp (φ (m + 1))).2| := abs_sub _ _
              _ = 8 * |x m| + |(WithLp.ofLp (φ (m + 1))).2| := by
                  rw [abs_mul, abs_of_pos (by norm_num)]
              _ ≤ 8 * (1 / 16) + 1 := add_le_add (by linarith [hx_le m le_rfl]) hu_bd
              _ = 3 / 2 := by norm_num
          have hxeq : x (m + 1) = (8 * x m - (WithLp.ofLp (φ (m + 1))).2) /
              (10 - 2 * (WithLp.ofLp (φ (m + 1))).1) := rfl
          rw [hxeq, abs_div, abs_of_pos (by linarith : 0 < 10 - 2 * (WithLp.ofLp (φ (m + 1))).1)]
          calc |8 * x m - (WithLp.ofLp (φ (m + 1))).2| / (10 - 2 * (WithLp.ofLp (φ (m + 1))).1)
              ≤ (3 / 2 : ℝ) / (10 - 2 * (WithLp.ofLp (φ (m + 1))).1) :=
                div_le_div_of_nonneg_right hnum (by linarith)
            _ ≤ (3 / 2 : ℝ) / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
            _ = 3 / 16 := by norm_num
        have hsum := alg2Op_range_lagrangian_sum_toReal_le (f := witnessQuad) (g := witnessQuad)
          (τ := 1 / 4) (σ := 1 / 4) (x := x) (φ := φ) (aBar := fun _ ↦ 2)
          hf_prop hgStar (by norm_num) (by norm_num) m (fun i _ ↦ witnessSeq_dual_min i)
          (fun i hi ↦ witnessSeq_primal_of_a_le_one (ih i hi).2)
          (u := 0) (ψ := φStar) (EReal.coe_ne_top _) hwit_sad'.2.1
        have hgap : ∑ i ∈ Finset.range (m + 1),
            ((fullQuadLagrangian witnessQuad witnessQuad 0 (φ (i + 1))).toReal -
              (fullQuadLagrangian witnessQuad witnessQuad (x (i + 1)) φStar).toReal) ≤ 0 := by
          refine Finset.sum_nonpos fun i _ ↦ ?_
          have hφ1_top : quadConjugate witnessQuad (φ (i + 1)) ≠ ⊤ :=
            TauCeti.ne_top_of_mem_subdifferential (innerₗ (WithLp 2 (ℝ × ℝ)))
              (quadConjugate_isMinOn_mem_subdifferential hgStar (by norm_num : (0 : ℝ) < 1 / 4)
                (witnessSeq_dual_min i))
          have hle : fullQuadLagrangian witnessQuad witnessQuad 0 (φ (i + 1)) ≤
              fullQuadLagrangian witnessQuad witnessQuad (x (i + 1)) φStar :=
            (hwit_sad'.2.2 (x (i + 1)) (φ (i + 1))).1.trans
              (hwit_sad'.2.2 (x (i + 1)) (φ (i + 1))).2
          have h1 : fullQuadLagrangian witnessQuad witnessQuad 0 (φ (i + 1)) =
              ((quadEval (φ (i + 1)) 0 - (quadConjugate witnessQuad (φ (i + 1))).toReal : ℝ) :
                EReal) := by
            simp only [fullQuadLagrangian_apply, witnessQuad]
            conv_lhs => rhs; rw [← EReal.coe_toReal hφ1_top (hgStar.ne_bot _)]
            rw [show ((0 ^ 2 : ℝ) : EReal) = 0 by norm_num, zero_add, ← EReal.coe_sub]
          have h2 : fullQuadLagrangian witnessQuad witnessQuad (x (i + 1)) φStar =
              (((x (i + 1)) ^ 2 + quadEval φStar (x (i + 1)) -
                (quadConjugate witnessQuad φStar).toReal : ℝ) : EReal) := by
            simp only [fullQuadLagrangian_apply, witnessQuad]
            conv_lhs => rhs; rw [← EReal.coe_toReal hwit_sad'.2.1 (hgStar.ne_bot _)]
            rw [← EReal.coe_add, ← EReal.coe_sub]
          rw [h1, h2, EReal.coe_le_coe_iff] at hle
          rw [h1, h2, EReal.toReal_coe, EReal.toReal_coe]; linarith
        have hsqrt : Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) = 1 / 4 := by
          rw [show (1 / 4 : ℝ) * (1 / 4) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hs_all : 0 ≤ ∑ i ∈ Finset.range (m + 1),
            ((1 - Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) + 2 * (1 / 4) * 2 -
                Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) * (‖x i‖ + ‖x (i + 1)‖) ^ 2) *
                (‖x i - x (i + 1)‖ ^ 2 / (2 * (1 / 4))) +
              Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) / 2 *
                (((WithLp.ofLp (φ i)).1 - (WithLp.ofLp (φ (i + 1))).1) / Real.sqrt (1 / 4) +
                  (‖Nat.casesOn (motive := fun _ ↦ ℝ) i (x 0) x‖ ^ 2 - ‖x i‖ ^ 2) /
                    Real.sqrt (1 / 4)) ^ 2 +
              (1 - Real.sqrt ((1 / 4 : ℝ) * (1 / 4))) / (2 * (1 / 4)) *
                ‖φ i - φ (i + 1)‖ ^ 2) := by
          refine Finset.sum_nonneg fun i hi ↦ add_nonneg (add_nonneg (mul_nonneg ?_ (by positivity))
            (by positivity)) (by rw [hsqrt]; positivity)
          have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hxi : ‖x i‖ ≤ 1 / 16 := by rw [Real.norm_eq_abs]; exact hx_le i him
          have hxi1 : ‖x (i + 1)‖ ≤ 3 / 16 := by
            rw [Real.norm_eq_abs]
            rcases Nat.lt_or_eq_of_le him with hlt | rfl
            · exact (hx_le (i + 1) hlt).trans (by norm_num)
            · exact hxm1_abs
          have hsq_le : (‖x i‖ + ‖x (i + 1)‖) ^ 2 ≤ 1 / 16 := by
            nlinarith [norm_nonneg (x i), norm_nonneg (x (i + 1))]
          rw [hsqrt]; linarith
        have hsq_top : 0 ≤ Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) / 2 *
            (((WithLp.ofLp φStar).1 - (WithLp.ofLp (φ (m + 1))).1) / Real.sqrt (1 / 4) +
              (‖x (m + 1)‖ ^ 2 - ‖x m‖ ^ 2) / Real.sqrt (1 / 4)) ^ 2 := by positivity
        have hlyap : 4 * (x (m + 1)) ^ 2 + (1 / 4 : ℝ) * ‖φStar - φ (m + 1)‖ ^ 2 ≤ 1 / 64 := by
          have hx0_sq : ‖0 - x 0‖ ^ 2 = (1 / 16 : ℝ) ^ 2 := by
            rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]; change (1 / 16 : ℝ) ^ 2 = _; rfl
          have hφ0_sq : ‖φStar - φ 0‖ ^ 2 = 0 := by
            change ‖φStar - φStar‖ ^ 2 = 0; rw [sub_self, norm_zero]; norm_num
          have hxm1_sq : ‖0 - x (m + 1)‖ ^ 2 = (x (m + 1)) ^ 2 := by
            rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
          rw [hsqrt] at hsum hs_all hsq_top
          have hc1 : (2 * (1 / 4 : ℝ))⁻¹ + 2 = 4 := by norm_num
          have hc2 : (1 - (1 / 4 : ℝ)) / (2 * (1 / 4)) = 3 / 2 := by norm_num
          have hge : (1 / 4 : ℝ) * ‖φStar - φ (m + 1)‖ ^ 2 ≤
              (3 / 2 : ℝ) * ‖φStar - φ (m + 1)‖ ^ 2 := by
            nlinarith [sq_nonneg ‖φStar - φ (m + 1)‖]
          rw [hc1, hc2, hxm1_sq, hx0_sq, hφ0_sq] at hsum
          rw [hc2] at hs_all
          linarith [hsum, hgap, hs_all, hsq_top, hge]
        have hxm1_quarter : |x (m + 1)| ≤ 1 / 4 := hxm1_abs.trans (by norm_num)
        have hφm1_quarter : ‖φ (m + 1) - φStar‖ ≤ 1 / 4 := by
          have h2 : ‖φStar - φ (m + 1)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith [sq_nonneg (x (m + 1))]
          rw [norm_sub_rev] at h2
          nlinarith [norm_nonneg (φ (m + 1) - φStar)]
        exact ⟨hlyap, (hstep_a_le_one (m + 1) hxm1_quarter ((hx_le m le_rfl).trans (by norm_num))
          hφm1_quarter).2⟩
  have hind (n : ℕ) :
      4 * (x n) ^ 2 + (1 / 4 : ℝ) * ‖φStar - φ n‖ ^ 2 ≤ 1 / 64 ∧
        (WithLp.ofLp (φ (n + 1))).1 ≤ 1 := hind' n n le_rfl
  have hx_bound (n : ℕ) : |x n| ≤ 1 / 16 := by
    have h1 := (hind n).1
    have h2 : (x n) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by linarith [sq_nonneg ‖φStar - φ n‖]
    rw [← sq_abs (x n)] at h2
    nlinarith [abs_nonneg (x n)]
  have halg : IsAlg2OpSeq witnessQuad witnessQuad (1 / 4) (1 / 4) x φ (fun _ ↦ 2) :=
    isAlg2OpSeq_iff.2
      ⟨witnessSeq_dual_min, fun _ ↦ by norm_num, fun n ↦ witnessSeq_primal_of_a_le_one (hind n).2⟩
  have ha_cond : ∀ n : ℕ, 1 + (‖x n‖ + ‖x (n + 1)‖) ^ 2 ≤
      (1 + 2 * (1 / 4 : ℝ) * 2) / Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) := fun n ↦ by
    have hsqrt : Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) = 1 / 4 := by
      rw [show (1 / 4 : ℝ) * (1 / 4) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : ‖x n‖ ≤ 1 / 16 := by rw [Real.norm_eq_abs]; exact hx_bound n
    have h2 : ‖x (n + 1)‖ ≤ 1 / 16 := by rw [Real.norm_eq_abs]; exact hx_bound (n + 1)
    rw [hsqrt]
    nlinarith [norm_nonneg (x n), norm_nonneg (x (n + 1))]
  have ha_not_top : ¬ Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop atTop := fun h ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h 3)
    linarith [hN N le_rfl]
  have hf_lsc : LowerSemicontinuous witnessQuad :=
    (EReal.continuous_coe_iff.2 (by fun_prop)).lowerSemicontinuous
  obtain ⟨xHat, φHat, hsad_hat, hx_lim, hφ_lim⟩ :=
    alg2Op_tendsto_saddle hf_lsc hf_prop witnessQuad_saddle (by norm_num) (by norm_num)
      (by norm_num) ha_not_top (by simp) ha_cond halg
  have hsad_hat' := isFullQuadSaddle_iff.1 hsad_hat
  have h0_conj : 0 ≤ quadConjugate witnessQuad φHat := by
    simpa [witnessQuad] using sub_le_quadConjugate witnessQuad 0 φHat
  have hxHat_eq : xHat = 0 := by
    have h1 := (hsad_hat'.2.2 0 φStar).1.trans (hsad_hat'.2.2 0 φStar).2
    have hlhs : fullQuadLagrangian witnessQuad witnessQuad xHat φStar =
        ((2 * xHat ^ 2 : ℝ) : EReal) := by
      simp only [fullQuadLagrangian_apply, witnessQuad, quadEval_apply, φStar,
        RCLike.inner_apply, conj_trivial]
      rw [witnessQuad_eq, quadConjugate_mul_norm_sq_of_eq_zero rfl rfl]
      change ((xHat ^ 2 : ℝ) : EReal) + (((-(-1) * ‖xHat‖ ^ 2 + xHat * 0 : ℝ)) : EReal) - 0 = _
      rw [Real.norm_eq_abs, sq_abs, sub_zero, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    have hrhs : fullQuadLagrangian witnessQuad witnessQuad 0 φHat ≤ 0 := by
      simp only [fullQuadLagrangian_apply, witnessQuad, quadEval_apply, inner_zero_right]
      have hz : ((0 ^ 2 : ℝ) : EReal) + ((-(WithLp.ofLp φHat).1 * ‖(0 : ℝ)‖ ^ 2 + 0 : ℝ) : EReal) =
          0 := by norm_num
      rw [hz]; exact EReal.sub_le_sub le_rfl h0_conj |>.trans_eq (by norm_num)
    have hle := hlhs.symm.trans_le (h1.trans hrhs)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle; nlinarith [sq_nonneg xHat]
  subst hxHat_eq
  set aHat := (WithLp.ofLp φHat).1; set uHat := (WithLp.ofLp φHat).2
  have haHat_ge : -1 ≤ aHat := by
    by_contra hlt; push Not at hlt
    exact hsad_hat'.2.1 (by
      rw [witnessQuad_eq]
      exact quadConjugate_mul_norm_sq_of_gt (c := 1) (show (WithLp.ofLp φHat).1 < -1 from hlt))
  have huHat_eq : uHat = 0 := by
    have h0_le := (hsad_hat'.2.2 0 φStar).1
    have hlhs : fullQuadLagrangian witnessQuad witnessQuad 0 φStar = 0 := by
      simp only [fullQuadLagrangian_apply, witnessQuad, quadEval_apply, φStar, inner_zero_right]
      rw [witnessQuad_eq, quadConjugate_mul_norm_sq_of_eq_zero rfl rfl]; norm_num
    have hle0 : quadConjugate witnessQuad φHat ≤ 0 := by
      rw [hlhs] at h0_le
      simp only [fullQuadLagrangian_apply, witnessQuad, quadEval_apply, inner_zero_right] at h0_le
      have hz : ((0 ^ 2 : ℝ) : EReal) + ((-(WithLp.ofLp φHat).1 * ‖(0 : ℝ)‖ ^ 2 + 0 : ℝ) : EReal) =
          0 := by norm_num
      rw [hz, zero_sub] at h0_le
      exact EReal.neg_le_neg_iff.1 (by rwa [neg_zero])
    have hzero : quadConjugate witnessQuad φHat = 0 := le_antisymm hle0 h0_conj
    rcases lt_or_eq_of_le haHat_ge with hlt | heq
    · rw [witnessQuad_eq,
        quadConjugate_mul_norm_sq_of_lt (c := 1) (by linarith : -(1 : ℝ) < (WithLp.ofLp φHat).1)]
        at hzero
      rw [← EReal.coe_zero, EReal.coe_eq_coe_iff, Real.norm_eq_abs, sq_abs,
        div_eq_zero_iff] at hzero
      exact hzero.elim (fun hsq ↦ sq_eq_zero_iff.1 hsq) (fun hden ↦ by linarith)
    · by_contra hne
      have htop : quadConjugate witnessQuad φHat = ⊤ := by
        rw [witnessQuad_eq]; exact quadConjugate_mul_norm_sq_of_eq_ne (c := 1) heq.symm hne
      rw [htop] at hzero; exact EReal.top_ne_zero hzero
  have hφHat_eq : φHat = WithLp.toLp 2 (aHat, 0) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl huHat_eq)
  rw [hφHat_eq] at hsad_hat hφ_lim
  have hnonstat : x 1 ≠ x 0 ∨ φ 1 ≠ φ 0 := by
    by_contra hst; push Not at hst
    have hφ1_fst : (WithLp.ofLp (φ 1)).1 = -1 := by rw [hst.2]; rfl
    have hφ1_snd : (WithLp.ofLp (φ 1)).2 = 0 := by rw [hst.2]; rfl
    have hx1 : x 1 = (8 * x 0 - (WithLp.ofLp (φ 1)).2) / (10 - 2 * (WithLp.ofLp (φ 1)).1) := rfl
    have hx0 : x 0 = 1 / 16 := rfl
    rw [hφ1_fst, hφ1_snd, hx0] at hx1
    have hxeq := hst.1; rw [hx1, hx0] at hxeq; norm_num at hxeq
  exact ⟨1 / 4, 1 / 4, x, φ, fun _ ↦ 2, 0, φStar, aHat, hf_lsc, hf_prop, hf_prop,
    witnessQuad_saddle, by norm_num, by norm_num, by norm_num, ha_not_top,
    by simp, ha_cond, halg, hnonstat, haHat_ge, hsad_hat, hx_lim, hφ_lim⟩

end FullQuadWitnesses

end Papers.arxiv_2601_07076

end
