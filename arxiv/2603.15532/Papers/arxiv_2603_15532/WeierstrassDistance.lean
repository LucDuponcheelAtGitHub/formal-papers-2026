module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.WeierstrassPrep
public import Papers.arxiv_2603_15532.ConvergentPuiseux
public import Papers.arxiv_2603_15532.EffectiveSeparation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Weierstrass Box Extraction, Arc Distance Lemma 2.4, and Sector Separation Bounds

Formalizes the convergent Weierstrass root-branch bridge, Lemma 2.4 (`\label{distance}`), and the
two-sector geometric characterization of the separation Łojasiewicz inequality for mini-regular
real analytic germs in Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz
exponents of real analytic sets in the real plane* (`arXiv:2603.15532v2`), proved entirely under
standard Lean axioms:

1. **Master Weierstrass box and convergent real root extraction**:
   `exists_miniRegular_weierstrass_box` and `exists_joint_miniRegular_weierstrass_box`, combining
   real Weierstrass preparation (`exists_weierstrass_factorization_of_isMiniRegularInX`) with the
   real-closed convergent Puiseux root theorem (`exists_convergent_real_roots_monicOfCoeff`).
2. **Lemma 2.4 (`\label{distance}`) and intersection companion**:
   `lemma_distance_miniRegular` ($d((\phi(y), y), V_f) \asymp y^{\mathrm{ord}\,d(\phi, V_f)}$ as
   $y \to 0^+$) and `lemma_distance_inter_miniRegular` for $V_f \cap V_g$.
3. **Reflection symmetry and arc lower bounds**:
   `hasSeparationLojasiewiczBound_comp_neg_snd_iff` under $(x, y) \mapsto (x, -y)$, together with
   `puiseux_ratio_le_of_min_orderDist` and `puiseux_ratio_le_of_hasSeparationLojasiewiczBound`
   bounding $\ell(\phi)$ above by any valid separation Łojasiewicz exponent $\beta$.
4. **Pointwise separation bound from real root branch ratios**:
   `hasSeparationLojasiewiczBound_of_root_ratios`, establishing `HasSeparationLojasiewiczBound`
   on a neighborhood of $(0, 0)$ by decomposing the ball into the exterior cone
   $|x| \ge 2M|y|$ and the upper and lower Weierstrass sectors $|x| \le 2M|y|$.

## Main declarations

* `Papers.«arxiv-2603.15532».exists_miniRegular_weierstrass_box`
* `Papers.«arxiv-2603.15532».exists_joint_miniRegular_weierstrass_box`
* `Papers.«arxiv-2603.15532».lemma_distance_miniRegular`
* `Papers.«arxiv-2603.15532».lemma_distance_inter_miniRegular`
* `Papers.«arxiv-2603.15532».hasSeparationLojasiewiczBound_comp_neg_snd_iff`
* `Papers.«arxiv-2603.15532».puiseux_ratio_le_of_min_orderDist`
* `Papers.«arxiv-2603.15532».puiseux_ratio_le_of_hasSeparationLojasiewiczBound`
* `Papers.«arxiv-2603.15532».hasSeparationLojasiewiczBound_of_root_ratios`

## Source correspondence

* `Separation_Loj_8.tex`:
  - Lemma 2.4 (`\label{distance}`, lines 209–235): `lemma_distance_miniRegular`,
    `lemma_distance_inter_miniRegular`.
  - Section 3 (`\label{Section3}`, Equations `\label{separation}`, `\label{Eqn10}`,
    `\label{lphi-separation}`, lines 271–300): `hasSeparationLojasiewiczBound_comp_neg_snd_iff`,
    `puiseux_ratio_le_of_hasSeparationLojasiewiczBound`,
    `hasSeparationLojasiewiczBound_of_root_ratios`.

## Formalization notes

None in this module.
-/

public section

open Filter HahnSeries Metric Set Topology
open TauCeti.Polynomial (monicOfCoeff eval_monicOfCoeff)
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Master Weierstrass Box and Convergent Real Root Extraction -/

private theorem exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ y : ℝ in 𝓝[>] 0, P y) :
    ∃ δ > 0, ∀ y ∈ Ioo 0 δ, P y := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun y hy ↦ hb ?_ hy.1⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2

private theorem one_eq_single_zero :
    (1 : PuiseuxSeries) = TauCeti.puiseuxField.single ℂ 0 1 := by
  ext r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]

private theorem taylorCoeff2D_snd_of_ne_zero (c : ℝ → ℝ) {i : ℕ} (hi : i ≠ 0) (j : ℕ) :
    taylorCoeff2D (fun _ y ↦ c y) i j = 0 := by
  simp [taylorCoeff2D_def, iteratedDeriv_const, hi]

private theorem puiseuxY_pow_eq_single (j : ℕ) :
    puiseuxY ^ j = TauCeti.puiseuxField.single ℂ (j : ℚ) 1 := by
  induction j with
  | zero => simpa using one_eq_single_zero
  | succ j ih =>
    rw [pow_succ, ih, show puiseuxY = TauCeti.puiseuxField.single ℂ 1 1 from rfl]; ext q
    rw [puiseuxCoeff_def, Subalgebra.coe_mul, TauCeti.puiseuxField.coe_single,
      TauCeti.puiseuxField.coe_single, HahnSeries.coeff_mul_single, HahnSeries.coeff_single,
      puiseuxCoeff_single]
    push_cast; split_ifs with h1 h2 h2
    · simp
    · exact absurd (by linarith) h2
    · exact absurd (by linarith) h1
    · simp

private theorem puiseuxCoeff_substPuiseux_snd_nat (c : ℝ → ℝ) (j : ℕ) :
    puiseuxCoeff (substPuiseux (fun _ y ↦ c y) puiseuxY) (j : ℚ) =
      ((iteratedDeriv j c 0 / (j.factorial : ℝ) : ℝ) : ℂ) := by
  rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]; dsimp only
  have hj_le_B : j ≤ substTruncationBound puiseuxY (j : ℚ) := by
    rw [substTruncationBound_def, show (j : ℚ) * ((puiseuxCommonDen puiseuxY : ℕ) : ℚ) =
      (((j * (puiseuxCommonDen puiseuxY : ℕ) : ℕ) : ℤ) : ℚ) by push_cast; ring,
      Int.ceil_intCast, Int.toNat_natCast]
    exact Nat.le_mul_of_pos_right j (puiseuxCommonDen puiseuxY).pos
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single j]
    · rw [Nat.sub_zero, pow_zero, one_mul, puiseuxY_pow_eq_single, puiseuxCoeff_single]
      simp [taylorCoeff2D_def]
    · intro k _ hkj; rw [Nat.sub_zero, pow_zero, one_mul, puiseuxY_pow_eq_single,
        puiseuxCoeff_single, ite_eq_right_iff.mpr (fun (hk : (k : ℚ) = (j : ℚ)) ↦
          absurd (Nat.cast_injective hk) hkj), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_B)) hnot
  · intro i _ hi0; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [taylorCoeff2D_snd_of_ne_zero c hi0 k]; simp
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) hnot

private theorem puiseuxCoeff_substPuiseux_snd_of_forall_ne (c : ℝ → ℝ) {q : ℚ}
    (hq : ∀ j : ℕ, q ≠ (j : ℚ)) :
    puiseuxCoeff (substPuiseux (fun _ y ↦ c y) puiseuxY) q = 0 := by
  rw [substPuiseux_def, puiseuxCoeff_shiftSeries, shiftCoeffAt_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0; rw [Nat.sub_zero, pow_zero, one_mul, puiseuxY_pow_eq_single, puiseuxCoeff_single,
      ite_eq_right_iff.mpr (fun hj ↦ absurd hj.symm (hq j)), mul_zero]
  · rw [taylorCoeff2D_snd_of_ne_zero c hi0 j]; simp

private theorem substPuiseux_fst_pow {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (k : ℕ) :
    substPuiseux (fun x _ ↦ x ^ k) ϕ = ϕ ^ k := by
  induction k with
  | zero => simpa [one_eq_single_zero.symm] using substPuiseux_const 1 ϕ
  | succ k ih =>
    rw [show (fun (x : ℝ) (_ : ℝ) ↦ x ^ (k + 1)) = fun x _ ↦ x ^ k * x from
      funext fun x ↦ funext fun _ ↦ pow_succ x k,
      substPuiseux_mul _ _ (analyticAt_fst.pow k) analyticAt_fst hϕ,
      ih, substPuiseux_fst hϕ, pow_succ]

private theorem substPuiseux_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ)
    (hF : ∀ i ∈ s, AnalyticAt ℝ (Function.uncurry (F i)) (0, 0)) (ϕ : PuiseuxSeries) :
    substPuiseux (fun x y ↦ ∑ i ∈ s, F i x y) ϕ = ∑ i ∈ s, substPuiseux (F i) ϕ := by
  classical
  induction s using Finset.induction_on with
  | empty => ext q; simp [substPuiseux_const]
  | @insert a s ha ih =>
    have hs_an : AnalyticAt ℝ (Function.uncurry (fun x y ↦ ∑ i ∈ s, F i x y)) (0, 0) :=
      (show Function.uncurry (fun x y ↦ ∑ i ∈ s, F i x y) = ∑ i ∈ s, Function.uncurry (F i) by
        ext ⟨x, y⟩; simp) ▸ Finset.analyticAt_sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x y ↦ ∑ i ∈ insert a s, F i x y) =
        fun x y ↦ F a x y + ∑ i ∈ s, F i x y := by ext x y; exact Finset.sum_insert ha
    rw [hfun, substPuiseux_add (hF a (Finset.mem_insert_self a s)) hs_an, Finset.sum_insert ha,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

private theorem lt_puiseuxOrder_finset_sum {ι : Type*} (s : Finset ι) (g : ι → PuiseuxSeries)
    {q : ℚ} (hq : ∀ i ∈ s, (q : WithTop ℚ) < puiseuxOrder (g i)) :
    (q : WithTop ℚ) < puiseuxOrder (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (hq a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)))) (min_le_puiseuxOrder_add _ _)

/-- **Master Weierstrass Box and Convergent Real Root Extraction**:
for a mini-regular real analytic germ `f` of order `m` with `f 0 0 = 0`, every formal real
Newton–Puiseux root `β ∈ realPuiseuxRoots f` is realized by a convergent Lipschitz real Puiseux
branch `β_eval β` on `(0, δ₀)` such that the branches are pairwise distinct, satisfy
`HasPuiseuxOrderAsymptotic`, cut out `f x y = 0` inside `{|x| < δ₀, 0 < y < δ₀}`, and `f x 0 = 0`
has `(0, 0)` as an isolated zero on `|x| < δ₀`. -/
theorem exists_miniRegular_weierstrass_box {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) :
    ∃ (β_eval : PuiseuxSeries → ℝ → ℝ) (δ₀ L : ℝ), 0 < δ₀ ∧ 0 ≤ L ∧
      (∀ β ∈ realPuiseuxRoots f,
        ∃ hg : Real.IsPuiseuxAtZero (β_eval β), toPuiseuxOfConv (β_eval β) hg = β) ∧
      (∀ (g : ℝ → ℝ) (hg : Real.IsPuiseuxAtZero g) (β : PuiseuxSeries),
        β ∈ realPuiseuxRoots f →
        HasPuiseuxOrderAsymptotic (toPuiseuxOfConv g hg - β) (fun y ↦ g y - β_eval β y)) ∧
      (∀ β ∈ realPuiseuxRoots f, ∀ y₁ ∈ Ioo 0 δ₀, ∀ y₂ ∈ Ioo 0 δ₀,
        |β_eval β y₁ - β_eval β y₂| ≤ L * |y₁ - y₂|) ∧
      (∀ β₁ ∈ realPuiseuxRoots f, ∀ β₂ ∈ realPuiseuxRoots f, β₁ ≠ β₂ →
        ∀ y ∈ Ioo 0 δ₀, β_eval β₁ y ≠ β_eval β₂ y) ∧
      (∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
        (f x y = 0 ↔ ∃ β ∈ realPuiseuxRoots f, x = β_eval β y)) ∧
      (∀ x : ℝ, |x| < δ₀ → (f x 0 = 0 ↔ x = 0)) := by
  have hm : 1 ≤ m := hf.one_le_order hf0
  obtain ⟨c, u, δ_w, hδ_w, hc, hc_vanish, ⟨hu_an, hu_0⟩, hbox⟩ :=
    exists_weierstrass_factorization_of_isMiniRegularInX hf
  let C_ser : Fin m → PuiseuxSeries := fun i ↦ substPuiseux (fun _ y ↦ c i y) puiseuxY
  let W : PuiseuxSeries[X] := monicOfCoeff C_ser
  have hC_coeff : ∀ (i : Fin m) (j : ℕ),
      puiseuxCoeff (C_ser i) (j : ℚ) = ((iteratedDeriv j (c i) 0 / j.factorial : ℝ) : ℂ) :=
    fun i j ↦ puiseuxCoeff_substPuiseux_snd_nat (c i) j
  have hC_supp : ∀ (i : Fin m) (q : ℚ), (∀ j : ℕ, q ≠ (j : ℚ)) → puiseuxCoeff (C_ser i) q = 0 :=
    fun i _ hq ↦ puiseuxCoeff_substPuiseux_snd_of_forall_ne (c i) hq
  have hC_ord : ∀ i : Fin m, (((m - (i : ℕ) : ℕ) : ℚ) : WithTop ℚ) ≤ puiseuxOrder (C_ser i) := by
    intro i; rw [coe_le_puiseuxOrder_iff]; intro q hq
    by_cases hex : ∃ j : ℕ, q = (j : ℚ)
    · obtain ⟨j, rfl⟩ := hex; have := Nat.cast_lt.mp hq
      simp [C_ser, hC_coeff, hc_vanish i j (by omega)]
    · push Not at hex; exact hC_supp i q hex
  have hW_ord : ∀ γ : PuiseuxSeries, W.eval γ = 0 → (1 : WithTop ℚ) ≤ puiseuxOrder γ := by
    intro γ hγ; by_cases hγ0 : γ = 0
    · simp [hγ0]
    · obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe hγ0
      change ((1 : ℚ) : WithTop ℚ) ≤ puiseuxOrder γ; rw [hq, WithTop.coe_le_coe]
      by_contra hlt1; push Not at hlt1
      have heval : γ ^ m = -∑ i : Fin m, C_ser i * γ ^ (i : ℕ) :=
        eq_neg_of_add_eq_zero_left ((eval_monicOfCoeff C_ser γ) ▸ hγ)
      have hord_lhs : puiseuxOrder (γ ^ m) = (((m : ℚ) * q : ℚ) : WithTop ℚ) := by
        rw [puiseuxOrder_pow, hq, ← WithTop.coe_nsmul, nsmul_eq_mul]
      have hord_rhs : (((m : ℚ) * q : ℚ) : WithTop ℚ) <
          puiseuxOrder (-∑ i : Fin m, C_ser i * γ ^ (i : ℕ)) := by
        rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]
        refine lt_puiseuxOrder_finset_sum Finset.univ (fun i ↦ C_ser i * γ ^ (i : ℕ)) fun i _ ↦ ?_
        rw [puiseuxOrder_mul, puiseuxOrder_pow, hq, ← WithTop.coe_nsmul, nsmul_eq_mul]
        refine lt_of_lt_of_le (b := ((((m - (i : ℕ) : ℕ) : ℚ) + (i : ℕ) * q : ℚ) : WithTop ℚ))
          ?_ (by rw [WithTop.coe_add]; exact add_le_add (hC_ord i) le_rfl)
        rw [WithTop.coe_lt_coe, Nat.cast_sub i.isLt.le]
        have : (0 : ℚ) < (m : ℚ) - (i : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr i.isLt)
        nlinarith
      exact lt_irrefl _ (hord_lhs ▸ heval ▸ hord_rhs)
  have hsubst : ∀ ϕ : PuiseuxSeries, (0 : WithTop ℚ) < puiseuxOrder ϕ →
      substPuiseux f ϕ = W.eval ϕ * substPuiseux u ϕ := by
    intro ϕ hϕ
    let P : ℝ → ℝ → ℝ := fun x y ↦ (monicOfCoeff (fun i ↦ c i y)).eval x
    have hterm_an : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        AnalyticAt ℝ (Function.uncurry fun x y ↦ c i y * x ^ (i : ℕ)) (0, 0) :=
      fun i _ ↦ ((hc i).1.comp_of_eq analyticAt_snd rfl).mul (analyticAt_fst.pow (i : ℕ))
    have hsum_an : AnalyticAt ℝ
        (Function.uncurry (fun x y ↦ ∑ i : Fin m, c i y * x ^ (i : ℕ))) (0, 0) :=
      (show Function.uncurry (fun x y ↦ ∑ i : Fin m, c i y * x ^ (i : ℕ)) =
        ∑ i : Fin m, Function.uncurry fun x y ↦ c i y * x ^ (i : ℕ) by ext ⟨x, y⟩; simp) ▸
        Finset.analyticAt_sum Finset.univ hterm_an
    have hP_eq : P = fun x y ↦ x ^ m + ∑ i : Fin m, c i y * x ^ (i : ℕ) :=
      funext fun x ↦ funext fun y ↦ eval_monicOfCoeff (fun i ↦ c i y) x
    have hP_an : AnalyticAt ℝ (Function.uncurry P) (0, 0) := by
      rw [hP_eq]; exact (analyticAt_fst.pow m).add hsum_an
    have hfac_ev : Function.uncurry f =ᶠ[𝓝 (0, 0)]
        Function.uncurry (fun x y ↦ P x y * u x y) := by
      rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
      refine ⟨δ_w, hδ_w, fun ⟨x, y⟩ hd ↦ ?_⟩
      rw [Prod.dist_eq] at hd; simp only [Real.dist_eq, sub_zero] at hd
      exact (hbox x y ((le_max_left _ _).trans_lt hd) ((le_max_right _ _).trans_lt hd)).2
    rw [substPuiseux_congr hfac_ev ϕ, substPuiseux_mul P u hP_an hu_an hϕ]
    congr 1
    rw [hP_eq, substPuiseux_add (analyticAt_fst.pow m) hsum_an ϕ, substPuiseux_fst_pow hϕ m,
      substPuiseux_finset_sum Finset.univ _ hterm_an ϕ, eval_monicOfCoeff]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [substPuiseux_mul (fun _ y ↦ c i y) (fun x _ ↦ x ^ (i : ℕ))
      ((hc i).1.comp_of_eq analyticAt_snd rfl) (analyticAt_fst.pow (i : ℕ)) hϕ,
      substPuiseux_snd_indep (c i) ϕ, substPuiseux_fst_pow hϕ (i : ℕ)]
  have hR : ∀ β, β ∈ realPuiseuxRoots f ↔ IsRealPuiseux β ∧ W.eval β = 0 := by
    intro β; rw [mem_realPuiseuxRoots_iff hf]
    refine ⟨fun ⟨⟨hpos, hsub0⟩, hreal⟩ ↦ ⟨hreal, ?_⟩, fun ⟨hreal, hW0⟩ ↦ ?_⟩
    · rw [hsubst β hpos, mul_eq_zero] at hsub0
      exact hsub0.resolve_right (substPuiseux_ne_zero_of_ne_zero hu_0 β)
    · have hpos : (0 : WithTop ℚ) < puiseuxOrder β :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) (hW_ord β hW0)
      exact ⟨⟨hpos, by rw [hsubst β hpos, hW0, zero_mul]⟩, hreal⟩
  obtain ⟨β_eval, δ_r, L, hδ_r, hL, hβ_conv, hβ_asymp, hβ_lip, hβ_sep, hβ_poly⟩ :=
    exists_convergent_real_roots_monicOfCoeff hm (fun i ↦ (hc i).1) hC_coeff hC_supp rfl hR
      (fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hβ)
  let δ₀ : ℝ := min δ_w δ_r
  refine ⟨β_eval, δ₀, L, lt_min hδ_w hδ_r, hL, hβ_conv, hβ_asymp,
    fun β hβ y₁ hy₁ y₂ hy₂ ↦ hβ_lip β hβ y₁ ⟨hy₁.1, hy₁.2.trans_le (min_le_right _ _)⟩
      y₂ ⟨hy₂.1, hy₂.2.trans_le (min_le_right _ _)⟩,
    fun β₁ hβ₁ β₂ hβ₂ hne y hy ↦
      hβ_sep β₁ hβ₁ β₂ hβ₂ hne y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩,
    fun x y hx hy0 hy_lt ↦ ?_, fun x hx ↦ ?_⟩
  · have hxw : |x| < δ_w := hx.trans_le (min_le_left _ _)
    have hyw : |y| < δ_w := by rw [abs_of_pos hy0]; exact hy_lt.trans_le (min_le_left _ _)
    obtain ⟨hu_ne, hfac⟩ := hbox x y hxw hyw
    rw [hfac, mul_eq_zero_iff_right hu_ne]
    exact hβ_poly x y hy0 (hy_lt.trans_le (min_le_right _ _))
  · have hxw : |x| < δ_w := hx.trans_le (min_le_left _ _)
    have h0w : |(0 : ℝ)| < δ_w := by simpa using hδ_w
    obtain ⟨hu_ne, hfac⟩ := hbox x 0 hxw h0w
    have hc0 : (monicOfCoeff (fun i ↦ c i 0)).eval x = x ^ m := by
      rw [eval_monicOfCoeff]
      simp [fun i ↦ (hc i).2]
    rw [hfac, hc0, mul_eq_zero_iff_right hu_ne, pow_eq_zero_iff (by omega : m ≠ 0)]

/-! ### 2. Distance Asymptotic Along a Convergent Puiseux Arc -/

/-- Any finite rational value of `orderDist ϕ R` is at least `1` when `1 ≤ puiseuxOrder ϕ` and
every series in `R` has order at least `1`. -/
theorem one_le_of_orderDist_eq_coe {ϕ : PuiseuxSeries} {R : Finset PuiseuxSeries} {q : ℚ}
    (hϕ : (1 : WithTop ℚ) ≤ puiseuxOrder ϕ)
    (hR : ∀ β ∈ R, (1 : WithTop ℚ) ≤ puiseuxOrder β)
    (hord : orderDist ϕ R = (q : WithTop ℚ)) : (1 : ℚ) ≤ q := by
  by_cases hne : R.Nonempty
  · obtain ⟨β, hβ⟩ := hne
    have hneg : (1 : WithTop ℚ) ≤ puiseuxOrder (-β) := by
      rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]; exact hR β hβ
    have hsub : ((1 : ℚ) : WithTop ℚ) ≤ puiseuxOrder (ϕ - β) := by
      rw [sub_eq_add_neg]; exact le_trans (le_min hϕ hneg) (min_le_puiseuxOrder_add ϕ (-β))
    have hsup : puiseuxOrder (ϕ - β) ≤ (q : WithTop ℚ) := by
      rw [← hord, orderDist_of_nonempty ⟨β, hβ⟩]
      exact Finset.le_sup' (fun γ ↦ puiseuxOrder (ϕ - γ)) hβ
    exact WithTop.coe_le_coe.mp (hsub.trans hsup)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    rw [orderDist_empty] at hord
    exact (WithTop.coe_inj.mp hord).le

/-- For a mini-regular real analytic germ `f` with `f 0 0 = 0` and a convergent real Puiseux arc
`φ` of order at least `1`, if `orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) = q`, then
`setDist (φ y, y) (zeroLocus2D f) ≍ y ^ q` as `y → 0⁺`. -/
theorem lemma_distance_miniRegular {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    {q : ℚ} (hord : orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) = (q : WithTop ℚ)) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
      ∀ y ∈ Ioo 0 δ,
        C₁ * y ^ (q : ℝ) ≤ setDist (φ y, y) (zeroLocus2D f) ∧
          setDist (φ y, y) (zeroLocus2D f) ≤ C₂ * y ^ (q : ℝ) := by
  obtain ⟨β_eval, δ₀, L, hδ₀, hL, _, hβ_asymp, hβ_lip, _, hf_box, _⟩ :=
    exists_miniRegular_weierstrass_box hf hf0
  have hβ_ord : ∀ β ∈ realPuiseuxRoots f, (1 : WithTop ℚ) ≤ puiseuxOrder β :=
    fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf hβ
  exact lemma_distance hord1 hord (one_le_of_orderDist_eq_coe hord1 hβ_ord hord)
    (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv φ hφ) hβ_ord
    (fun β hβ ↦ hβ_asymp φ hφ β hβ) hδ₀ hL hβ_lip hf_box hf0

/-! ### 3. Joint Weierstrass Box and Intersection Distance Companion -/

/-- **Joint Weierstrass Box for Two Mini-Regular Germs**:
for mini-regular real analytic germs `f` and `g` vanishing at `(0, 0)`, there exists a single
family `β_eval` of pairwise distinct Lipschitz convergent real root branches on `(0, δ₀)` cutting
out `zeroLocus2D f`, `zeroLocus2D g`, and `zeroLocus2D f ∩ zeroLocus2D g` simultaneously in
`{|x| < δ₀, 0 < y < δ₀}` via `realPuiseuxRoots f`, `realPuiseuxRoots g`, and
`realPuiseuxRoots f ∩ realPuiseuxRoots g`. -/
theorem exists_joint_miniRegular_weierstrass_box {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) :
    ∃ (β_eval : PuiseuxSeries → ℝ → ℝ) (δ₀ L : ℝ), 0 < δ₀ ∧ 0 ≤ L ∧
      (∀ β, (β ∈ realPuiseuxRoots f ∨ β ∈ realPuiseuxRoots g) →
        ∃ hβ : Real.IsPuiseuxAtZero (β_eval β), toPuiseuxOfConv (β_eval β) hβ = β) ∧
      (∀ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ) (β : PuiseuxSeries),
        (β ∈ realPuiseuxRoots f ∨ β ∈ realPuiseuxRoots g) →
        HasPuiseuxOrderAsymptotic (toPuiseuxOfConv φ hφ - β) (fun y ↦ φ y - β_eval β y)) ∧
      (∀ β, (β ∈ realPuiseuxRoots f ∨ β ∈ realPuiseuxRoots g) →
        ∀ y₁ ∈ Ioo 0 δ₀, ∀ y₂ ∈ Ioo 0 δ₀,
        |β_eval β y₁ - β_eval β y₂| ≤ L * |y₁ - y₂|) ∧
      (∀ β₁, (β₁ ∈ realPuiseuxRoots f ∨ β₁ ∈ realPuiseuxRoots g) →
        ∀ β₂, (β₂ ∈ realPuiseuxRoots f ∨ β₂ ∈ realPuiseuxRoots g) → β₁ ≠ β₂ →
        ∀ y ∈ Ioo 0 δ₀, β_eval β₁ y ≠ β_eval β₂ y) ∧
      (∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
        (f x y = 0 ↔ ∃ β ∈ realPuiseuxRoots f, x = β_eval β y)) ∧
      (∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
        (g x y = 0 ↔ ∃ β ∈ realPuiseuxRoots g, x = β_eval β y)) ∧
      (∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
        ((f x y = 0 ∧ g x y = 0) ↔
          ∃ β, β ∈ realPuiseuxRoots f ∧ β ∈ realPuiseuxRoots g ∧ x = β_eval β y)) ∧
      (∀ x : ℝ, |x| < δ₀ → (f x 0 = 0 ↔ x = 0) ∧ (g x 0 = 0 ↔ x = 0)) := by
  classical
  let fg : ℝ → ℝ → ℝ := fun x y ↦ f x y * g x y
  have hfg : IsMiniRegularInX fg (m_f + m_g) := hf.mul hg
  have hfg0 : fg 0 0 = 0 := by simp [fg, hf0]
  have hR_eq : realPuiseuxRoots fg = realPuiseuxRoots f ∪ realPuiseuxRoots g :=
    realPuiseuxRoots_mul hf hg
  obtain ⟨β_eval, δ_fg, L, hδ_fg, hL, hconv, hasymp, hlip, hsep, _, _⟩ :=
    exists_miniRegular_weierstrass_box hfg hfg0
  obtain ⟨β_f, δ_f, _, hδ_f, _, hconv_f, _, _, _, hbox_f, hslice_f⟩ :=
    exists_miniRegular_weierstrass_box hf hf0
  obtain ⟨β_g, δ_g, _, hδ_g, _, hconv_g, _, _, _, hbox_g, hslice_g⟩ :=
    exists_miniRegular_weierstrass_box hg hg0
  rw [hR_eq] at hconv hasymp hlip hsep
  have hev_f : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ β ∈ realPuiseuxRoots f, β_eval β y = β_f β y := by
    rw [Finset.eventually_all]; intro β hβ
    obtain ⟨h1, heq1⟩ := hconv β (Finset.mem_union_left _ hβ)
    obtain ⟨h2, heq2⟩ := hconv_f β hβ
    exact (toPuiseuxOfConv_eq_iff h1 h2).mp (heq1.trans heq2.symm)
  have hev_g : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ β ∈ realPuiseuxRoots g, β_eval β y = β_g β y := by
    rw [Finset.eventually_all]; intro β hβ
    obtain ⟨h1, heq1⟩ := hconv β (Finset.mem_union_right _ hβ)
    obtain ⟨h2, heq2⟩ := hconv_g β hβ
    exact (toPuiseuxOfConv_eq_iff h1 h2).mp (heq1.trans heq2.symm)
  obtain ⟨δ_eq, hδ_eq, heq_on⟩ := exists_Ioo_of_eventually_nhdsGT (hev_f.and hev_g)
  let δ₀ : ℝ := min (min δ_fg δ_eq) (min δ_f δ_g)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ_fg hδ_eq) (lt_min hδ_f hδ_g)
  have hδ_le_fg : δ₀ ≤ δ_fg := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_eq : δ₀ ≤ δ_eq := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_f : δ₀ ≤ δ_f := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_g : δ₀ ≤ δ_g := (min_le_right _ _).trans (min_le_right _ _)
  have hf_iff : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      (f x y = 0 ↔ ∃ β ∈ realPuiseuxRoots f, x = β_eval β y) := by
    intro x y hx hy0 hy
    rw [hbox_f x y (hx.trans_le hδ_le_f) hy0 (hy.trans_le hδ_le_f)]
    refine exists_congr fun β ↦ and_congr_right fun hβ ↦ ?_
    rw [(heq_on y ⟨hy0, hy.trans_le hδ_le_eq⟩).1 β hβ]
  have hg_iff : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      (g x y = 0 ↔ ∃ β ∈ realPuiseuxRoots g, x = β_eval β y) := by
    intro x y hx hy0 hy
    rw [hbox_g x y (hx.trans_le hδ_le_g) hy0 (hy.trans_le hδ_le_g)]
    refine exists_congr fun β ↦ and_congr_right fun hβ ↦ ?_
    rw [(heq_on y ⟨hy0, hy.trans_le hδ_le_eq⟩).2 β hβ]
  refine ⟨β_eval, δ₀, L, hδ₀, hL,
    fun β hβ ↦ hconv β (Finset.mem_union.mpr hβ),
    fun φ hφ β hβ ↦ hasymp φ hφ β (Finset.mem_union.mpr hβ),
    fun β hβ y₁ hy₁ y₂ hy₂ ↦ hlip β (Finset.mem_union.mpr hβ) y₁
      ⟨hy₁.1, hy₁.2.trans_le hδ_le_fg⟩ y₂ ⟨hy₂.1, hy₂.2.trans_le hδ_le_fg⟩,
    fun β₁ hβ₁ β₂ hβ₂ hne y hy ↦
      hsep β₁ (Finset.mem_union.mpr hβ₁) β₂ (Finset.mem_union.mpr hβ₂) hne y
        ⟨hy.1, hy.2.trans_le hδ_le_fg⟩,
    hf_iff, hg_iff, fun x y hx hy0 hy ↦ ?_,
    fun x hx ↦ ⟨hslice_f x (hx.trans_le hδ_le_f), hslice_g x (hx.trans_le hδ_le_g)⟩⟩
  rw [hf_iff x y hx hy0 hy, hg_iff x y hx hy0 hy]
  refine ⟨fun ⟨⟨β₁, hβ₁, hx₁⟩, ⟨β₂, hβ₂, hx₂⟩⟩ ↦ ?_,
    fun ⟨β, hβ₁, hβ₂, hxβ⟩ ↦ ⟨⟨β, hβ₁, hxβ⟩, ⟨β, hβ₂, hxβ⟩⟩⟩
  have heq_β : β₁ = β₂ := by
    by_contra hne
    exact hsep β₁ (Finset.mem_union_left _ hβ₁) β₂ (Finset.mem_union_right _ hβ₂) hne
      y ⟨hy0, hy.trans_le hδ_le_fg⟩ (hx₁.symm.trans hx₂)
  subst heq_β
  exact ⟨β₁, hβ₁, hβ₂, hx₁⟩

/-- **Intersection Distance Asymptotic**:
for mini-regular real analytic germs `f` and `g` vanishing at `(0, 0)` and a convergent real
Puiseux arc `φ` of order at least `1`, if
`orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f ∩ realPuiseuxRoots g) = q`, then
`setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ≍ y ^ q` as `y → 0⁺`. -/
theorem lemma_distance_inter_miniRegular {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    {q : ℚ} (hord : orderDist (toPuiseuxOfConv φ hφ)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) = (q : WithTop ℚ)) :
    ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
      ∀ y ∈ Ioo 0 δ,
        C₁ * y ^ (q : ℝ) ≤ setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ∧
          setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ≤ C₂ * y ^ (q : ℝ) := by
  classical
  obtain ⟨β_eval, δ₀, L, hδ₀, hL, _, hasymp, hlip, _, _, _, hinter, _⟩ :=
    exists_joint_miniRegular_weierstrass_box hf hg hf0 hg0
  let F : ℝ → ℝ → ℝ := fun x y ↦ f x y ^ 2 + g x y ^ 2
  have hF0 : F 0 0 = 0 := by simp [F, hf0, hg0]
  have hβ_ord : ∀ β ∈ realPuiseuxRoots f ∩ realPuiseuxRoots g,
      (1 : WithTop ℚ) ≤ puiseuxOrder β :=
    fun _ hβ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf (Finset.mem_inter.mp hβ).1
  have hF_box : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      (F x y = 0 ↔ ∃ β ∈ realPuiseuxRoots f ∩ realPuiseuxRoots g, x = β_eval β y) := by
    intro x y hx hy0 hy
    have hsq : F x y = 0 ↔ (f x y = 0 ∧ g x y = 0) := by
      simp only [F]; constructor
      · intro h
        have h1 : f x y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (g x y)]) (sq_nonneg _)
        have h2 : g x y ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (f x y)]) (sq_nonneg _)
        exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
      · rintro ⟨h1, h2⟩; simp [h1, h2]
    rw [hsq, hinter x y hx hy0 hy]
    exact ⟨fun ⟨β, hβ₁, hβ₂, hxβ⟩ ↦ ⟨β, Finset.mem_inter.mpr ⟨hβ₁, hβ₂⟩, hxβ⟩,
      fun ⟨β, hβ, hxβ⟩ ↦ ⟨β, (Finset.mem_inter.mp hβ).1, (Finset.mem_inter.mp hβ).2, hxβ⟩⟩
  simpa only [F, zeroLocus2D_sum_sq_eq_inter] using
    lemma_distance (f := F) hord1 hord (one_le_of_orderDist_eq_coe hord1 hβ_ord hord)
      (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv φ hφ) hβ_ord
      (fun β hβ ↦ hasymp φ hφ β (Or.inl (Finset.mem_inter.mp hβ).1)) hδ₀ hL
      (fun β hβ ↦ hlip β (Or.inl (Finset.mem_inter.mp hβ).1)) hF_box hF0

/-! ### 4. Reflection Symmetry of `HasSeparationLojasiewiczBound` -/

private def reflY (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private theorem reflY_involutive (p : ℝ × ℝ) : reflY (reflY p) = p := by
  simp [reflY]

private theorem norm_euclidPt_reflY (p : ℝ × ℝ) : ‖euclidPt (reflY p)‖ = ‖euclidPt p‖ := by
  have hsq : ‖euclidPt (reflY p)‖ ^ 2 = ‖euclidPt p‖ ^ 2 := by
    rw [euclidPt_norm_sq, euclidPt_norm_sq]; simp [reflY]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem dist_euclidPt_reflY (p q : ℝ × ℝ) :
    dist (euclidPt (reflY p)) (euclidPt (reflY q)) = dist (euclidPt p) (euclidPt q) := by
  rw [euclidPt_dist, euclidPt_dist]; dsimp only [reflY]; congr 1; ring

private theorem setDist_preimage_reflY (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) :
    setDist p (reflY ⁻¹' X) = setDist (reflY p) X := by
  by_cases hX : X.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hX
    have hpre : (reflY ⁻¹' X).Nonempty := ⟨reflY q₀, by simpa [reflY_involutive] using hq₀⟩
    apply le_antisymm
    · refine le_setDist_of_forall_mem ⟨q₀, hq₀⟩ fun q hq ↦ ?_
      have hmem : reflY q ∈ reflY ⁻¹' X := by simpa [reflY_involutive] using hq
      calc setDist p (reflY ⁻¹' X) ≤ dist (euclidPt p) (euclidPt (reflY q)) :=
            setDist_le_dist_of_mem hmem
        _ = dist (euclidPt (reflY p)) (euclidPt (reflY (reflY q))) :=
            (dist_euclidPt_reflY _ _).symm
        _ = dist (euclidPt (reflY p)) (euclidPt q) := by rw [reflY_involutive]
    · refine le_setDist_of_forall_mem hpre fun q hq ↦ ?_
      have hmem : reflY q ∈ X := hq
      calc setDist (reflY p) X ≤ dist (euclidPt (reflY p)) (euclidPt (reflY q)) :=
            setDist_le_dist_of_mem hmem
        _ = dist (euclidPt p) (euclidPt q) := dist_euclidPt_reflY p q
  · rw [Set.not_nonempty_iff_eq_empty] at hX; subst hX
    simp

/-- Reflection `(x, y) ↦ (x, -y)` preserves `HasSeparationLojasiewiczBound`. -/
theorem hasSeparationLojasiewiczBound_comp_neg_snd_iff (A B : Set (ℝ × ℝ)) (β : ℝ) :
    HasSeparationLojasiewiczBound ((fun p ↦ (p.1, -p.2)) ⁻¹' A)
      ((fun p ↦ (p.1, -p.2)) ⁻¹' B) β ↔ HasSeparationLojasiewiczBound A B β := by
  have hfwd : ∀ X Y : Set (ℝ × ℝ), HasSeparationLojasiewiczBound X Y β →
      HasSeparationLojasiewiczBound (reflY ⁻¹' X) (reflY ⁻¹' Y) β := by
    rintro X Y ⟨h1, C, hC, r, hr, hb⟩
    refine ⟨h1, C, hC, r, hr, fun p hp ↦ ?_⟩
    have hp' : ‖euclidPt (reflY p)‖ ≤ r := (norm_euclidPt_reflY p).trans_le hp
    have h_inter : (reflY ⁻¹' X) ∩ (reflY ⁻¹' Y) = reflY ⁻¹' (X ∩ Y) := rfl
    rw [h_inter, setDist_preimage_reflY, setDist_preimage_reflY, setDist_preimage_reflY]
    exact hb (reflY p) hp'
  refine ⟨fun h ↦ ?_, hfwd A B⟩
  have h' := hfwd (reflY ⁻¹' A) (reflY ⁻¹' B) h
  have hpreA : reflY ⁻¹' (reflY ⁻¹' A) = A := by ext p; simp [reflY_involutive]
  have hpreB : reflY ⁻¹' (reflY ⁻¹' B) = B := by ext p; simp [reflY_involutive]
  rwa [hpreA, hpreB] at h'

/-! ### 5. Lower Bound Along Convergent Real Puiseux Arcs -/

private theorem exists_setDist_le_of_le_orderDist {k : ℝ → ℝ → ℝ} {m_k : ℕ}
    (hk : IsMiniRegularInX k m_k) (hk0 : k 0 0 = 0)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ)) {q_num : ℚ}
    (hle : (q_num : WithTop ℚ) ≤ orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots k)) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      ∀ y ∈ Ioo 0 δ, setDist (φ y, y) (zeroLocus2D k) ≤ B * y ^ (q_num : ℝ) := by
  let ϕ := toPuiseuxOfConv φ hφ
  by_cases htop : orderDist ϕ (realPuiseuxRoots k) = ⊤
  · have hne : (realPuiseuxRoots k).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, orderDist_empty] at htop
      exact WithTop.coe_ne_top htop
    rw [orderDist_of_nonempty hne] at htop
    obtain ⟨γ, hγ_mem, hγ_eq⟩ :=
      Finset.exists_mem_eq_sup' hne (fun β ↦ puiseuxOrder (ϕ - β))
    have hsub_top : puiseuxOrder (ϕ - γ) = ⊤ := hγ_eq.symm.trans htop
    have hϕ_eq : ϕ = γ := sub_eq_zero.mp (puiseuxOrder_eq_top_iff.mp hsub_top)
    obtain ⟨β_eval, δ₀, _, hδ₀, _, hconv, _, _, _, hbox, _⟩ :=
      exists_miniRegular_weierstrass_box hk hk0
    obtain ⟨hγ_puis, hγ_conv⟩ := hconv γ hγ_mem
    have hev_eq : φ =ᶠ[𝓝[>] 0] β_eval γ :=
      (toPuiseuxOfConv_eq_iff hφ hγ_puis).mp (hϕ_eq.trans hγ_conv.symm)
    obtain ⟨δ_eq, hδ_eq, heq_on⟩ := exists_Ioo_of_eventually_nhdsGT hev_eq
    obtain ⟨M, δ_lin, hM, hδ_lin, hlin⟩ :=
      (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv φ hφ).exists_abs_le_linear hord1
    let δ : ℝ := min (min δ₀ δ_eq) (min δ_lin (δ₀ / (M + 1)))
    have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ_eq) (lt_min hδ_lin (div_pos hδ₀ (by linarith)))
    refine ⟨1, δ, zero_lt_one, hδ, fun y hy ↦ ?_⟩
    have hy_δ₀ : y < δ₀ := hy.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hy_eq : y < δ_eq := hy.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hy_lin : y < δ_lin := hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hy_div : y < δ₀ / (M + 1) := hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hM_lt : (M + 1) * y < δ₀ := (lt_div_iff₀' (by linarith : (0 : ℝ) < M + 1)).mp hy_div
    have hφ_abs : |φ y| < δ₀ := by
      have := hlin y ⟨hy.1, hy_lin⟩; nlinarith [hy.1]
    have hmem : (φ y, y) ∈ zeroLocus2D k :=
      (hbox (φ y) y hφ_abs hy.1 hy_δ₀).mpr ⟨γ, hγ_mem, heq_on y ⟨hy.1, hy_eq⟩⟩
    rw [setDist_eq_zero_of_mem hmem, one_mul]
    exact (Real.rpow_pos_of_pos hy.1 _).le
  · obtain ⟨qk, hqk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hqk_eq : orderDist ϕ (realPuiseuxRoots k) = (qk : WithTop ℚ) := hqk.symm
    have hle_q : q_num ≤ qk := WithTop.coe_le_coe.mp (hqk_eq ▸ hle)
    obtain ⟨C₁, C₂, δ_k, hC₁, hC₁₂, hδ_k, hb⟩ :=
      lemma_distance_miniRegular hk hk0 hφ hord1 hqk_eq
    refine ⟨C₂, min δ_k 1, hC₁.trans_le hC₁₂, lt_min hδ_k zero_lt_one, fun y hy ↦ ?_⟩
    have hy_k : y ∈ Ioo 0 δ_k := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
    have hy1 : y ≤ 1 := (hy.2.trans_le (min_le_right _ _)).le
    have hrpow : y ^ (qk : ℝ) ≤ y ^ (q_num : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hy.1 hy1 (by exact_mod_cast hle_q)
    exact ((hb y hy_k).2).trans (mul_le_mul_of_nonneg_left hrpow (hC₁.trans_le hC₁₂).le)

/-- **Arc Separation Ratio Bound (Unified `min` Form)**:
if `HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) β`, then along every convergent
real Puiseux arc `φ` of order at least `1` with finite `orderDist` to
`realPuiseuxRoots f ∩ realPuiseuxRoots g` equal to `dh` and finite minimum `orderDist` to
`realPuiseuxRoots f` and `realPuiseuxRoots g` equal to `q_num`, we have `q_num / dh ≤ β`. -/
theorem puiseux_ratio_le_of_min_orderDist {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) {β : ℝ}
    (hsep : HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) β)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    {dh q_num : ℚ}
    (hdh : orderDist (toPuiseuxOfConv φ hφ)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) = (dh : WithTop ℚ))
    (hmin : min (orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f))
      (orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots g)) = (q_num : WithTop ℚ)) :
    ((q_num / dh : ℚ) : ℝ) ≤ β := by
  classical
  obtain ⟨h1β, C, hC, r, hr, hbound⟩ := hsep
  have hβ_ord_h : ∀ γ ∈ realPuiseuxRoots f ∩ realPuiseuxRoots g,
      (1 : WithTop ℚ) ≤ puiseuxOrder γ :=
    fun _ hγ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf (Finset.mem_inter.mp hγ).1
  have hdh1 : (1 : ℚ) ≤ dh := one_le_of_orderDist_eq_coe hord1 hβ_ord_h hdh
  have hdh_pos : (0 : ℝ) < (dh : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hdh1)
  obtain ⟨c₁, _, δ_h, hc₁, _, hδ_h, hb_h⟩ :=
    lemma_distance_inter_miniRegular hf hg hf0 hg0 hφ hord1 hdh
  obtain ⟨Bf, δ_f, hBf, hδ_f, hb_f⟩ := exists_setDist_le_of_le_orderDist hf hf0 hφ hord1
    (hmin ▸ min_le_left _ _)
  obtain ⟨Bg, δ_g, hBg, hδ_g, hb_g⟩ := exists_setDist_le_of_le_orderDist hg hg0 hφ hord1
    (hmin ▸ min_le_right _ _)
  obtain ⟨M, δ_lin, hM, hδ_lin, hlin⟩ :=
    (hasPuiseuxOrderAsymptotic_toPuiseuxOfConv φ hφ).exists_abs_le_linear hord1
  let δ_all : ℝ := min (min δ_h (min δ_f δ_g)) (min δ_lin (r / (M + 1)))
  have hδ_all : 0 < δ_all := lt_min (lt_min hδ_h (lt_min hδ_f hδ_g))
    (lt_min hδ_lin (div_pos hr (by linarith)))
  by_contra hlt; push Not at hlt
  rw [Rat.cast_div] at hlt
  have hm_lt : (dh : ℝ) * β < (q_num : ℝ) := by
    have := (lt_div_iff₀ hdh_pos).mp hlt; linarith
  let ε : ℝ := (q_num : ℝ) - (dh : ℝ) * β
  have hε : 0 < ε := sub_pos.mpr hm_lt
  have hineq_y : ∀ y ∈ Ioo 0 δ_all, C * c₁ ^ β ≤ (Bf + Bg) * y ^ ε := by
    intro y hy
    have hy_h : y ∈ Ioo 0 δ_h :=
      ⟨hy.1, hy.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hy_f : y ∈ Ioo 0 δ_f := ⟨hy.1,
      hy.2.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))⟩
    have hy_g : y ∈ Ioo 0 δ_g := ⟨hy.1,
      hy.2.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))⟩
    have hy_lin : y ∈ Ioo 0 δ_lin :=
      ⟨hy.1, hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hy_r : y < r / (M + 1) :=
      hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hMr : (M + 1) * y ≤ r := ((lt_div_iff₀' (by linarith : (0 : ℝ) < M + 1)).mp hy_r).le
    have hnorm : ‖euclidPt (φ y, y)‖ ≤ r := by
      calc ‖euclidPt (φ y, y)‖ = dist (euclidPt (φ y, y)) (euclidPt (0, 0)) := by simp
        _ ≤ |φ y - 0| + |y - 0| := euclidPt_dist_le_abs_add_abs _ _
        _ = |φ y| + y := by rw [sub_zero, sub_zero, abs_of_pos hy.1]
        _ ≤ M * y + y := add_le_add (hlin y hy_lin) le_rfl
        _ = (M + 1) * y := by ring
        _ ≤ r := hMr
    have hlo_h : c₁ * y ^ (dh : ℝ) ≤ setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) :=
      (hb_h y hy_h).1
    have hc₁_y_pos : 0 < c₁ * y ^ (dh : ℝ) := mul_pos hc₁ (Real.rpow_pos_of_pos hy.1 _)
    have hrpow_lo : c₁ ^ β * y ^ ((dh : ℝ) * β) ≤
        setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ β := by
      calc c₁ ^ β * y ^ ((dh : ℝ) * β)
          = c₁ ^ β * (y ^ (dh : ℝ)) ^ β := by rw [Real.rpow_mul hy.1.le]
        _ = (c₁ * y ^ (dh : ℝ)) ^ β :=
          (Real.mul_rpow hc₁.le (Real.rpow_nonneg hy.1.le _)).symm
        _ ≤ setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ β :=
          Real.rpow_le_rpow hc₁_y_pos.le hlo_h (by linarith)
    have hmain : C * (c₁ ^ β * y ^ ((dh : ℝ) * β)) ≤ (Bf + Bg) * y ^ (q_num : ℝ) := by
      calc C * (c₁ ^ β * y ^ ((dh : ℝ) * β))
          ≤ C * setDist (φ y, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ β :=
            mul_le_mul_of_nonneg_left hrpow_lo hC.le
        _ ≤ setDist (φ y, y) (zeroLocus2D f) + setDist (φ y, y) (zeroLocus2D g) :=
            hbound (φ y, y) hnorm
        _ ≤ Bf * y ^ (q_num : ℝ) + Bg * y ^ (q_num : ℝ) :=
            add_le_add (hb_f y hy_f) (hb_g y hy_g)
        _ = (Bf + Bg) * y ^ (q_num : ℝ) := by ring
    have hy_split : y ^ (q_num : ℝ) = y ^ ε * y ^ ((dh : ℝ) * β) := by
      rw [← Real.rpow_add hy.1]; congr 1; dsimp only [ε]; ring
    have hy_pos : 0 < y ^ ((dh : ℝ) * β) := Real.rpow_pos_of_pos hy.1 _
    rw [hy_split, ← mul_assoc] at hmain
    exact le_of_mul_le_mul_right (by linarith) hy_pos
  have htend : Tendsto (fun y : ℝ ↦ (Bf + Bg) * y ^ ε) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (Bf + Bg) * y ^ ε) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hε.le))
    simpa [Real.zero_rpow hε.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpos_lhs : 0 < C * c₁ ^ β := mul_pos hC (Real.rpow_pos_of_pos hc₁ β)
  obtain ⟨y₀, hy₀_lt, hy₀_mem⟩ :=
    ((htend.eventually (Iio_mem_nhds hpos_lhs)).and (Ioo_mem_nhdsGT hδ_all)).exists
  exact not_lt_of_ge (hineq_y y₀ hy₀_mem) hy₀_lt

/-- **Lower Bound Along Convergent Real Puiseux Arcs**:
under `HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) β`, along any convergent real
Puiseux arc `φ` of order at least `1` with finite order of distance `dh` to
`realPuiseuxRoots f ∩ realPuiseuxRoots g`, the ratio of the minimum order of distance to
`realPuiseuxRoots f` and `realPuiseuxRoots g` over `dh` is at most `β` (covering both non-root
arcs and root branches of `f` or `g`). -/
theorem puiseux_ratio_le_of_hasSeparationLojasiewiczBound {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) {β : ℝ}
    (hsep : HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) β)
    {φ : ℝ → ℝ} (hφ : Real.IsPuiseuxAtZero φ)
    (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ))
    {dh : ℚ} (hdh : orderDist (toPuiseuxOfConv φ hφ)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) = (dh : WithTop ℚ)) :
    (∀ df dg : ℚ,
      orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) = (df : WithTop ℚ) →
      orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots g) = (dg : WithTop ℚ) →
      ((min df dg / dh : ℚ) : ℝ) ≤ β) ∧
    (∀ dg : ℚ,
      orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) = ⊤ →
      orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots g) = (dg : WithTop ℚ) →
      ((dg / dh : ℚ) : ℝ) ≤ β) ∧
    (∀ df : ℚ,
      orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots f) = (df : WithTop ℚ) →
      orderDist (toPuiseuxOfConv φ hφ) (realPuiseuxRoots g) = ⊤ →
      ((df / dh : ℚ) : ℝ) ≤ β) := by
  refine ⟨fun df dg hdf hdg ↦ puiseux_ratio_le_of_min_orderDist hf hg hf0 hg0 hsep hφ hord1 hdh
      (by rw [hdf, hdg, ← WithTop.coe_min]),
    fun dg hdf hdg ↦ puiseux_ratio_le_of_min_orderDist hf hg hf0 hg0 hsep hφ hord1 hdh
      (by simp [hdf, hdg]),
    fun df hdf hdg ↦ puiseux_ratio_le_of_min_orderDist hf hg hf0 hg0 hsep hφ hord1 hdh
      (by simp [hdf, hdg])⟩

/-! ### 6. Pointwise Separation Bound from Real Root Branch Ratios -/

private theorem exists_linear_bound_branches {R : Finset PuiseuxSeries}
    {β_eval : PuiseuxSeries → ℝ → ℝ}
    (hord : ∀ γ ∈ R, (1 : WithTop ℚ) ≤ puiseuxOrder γ)
    (hconv : ∀ γ ∈ R, ∃ hγ : Real.IsPuiseuxAtZero (β_eval γ), toPuiseuxOfConv (β_eval γ) hγ = γ) :
    ∃ M₀ δ_lin : ℝ, 0 ≤ M₀ ∧ 0 < δ_lin ∧
      ∀ γ ∈ R, ∀ y ∈ Ioo 0 δ_lin, |β_eval γ y| ≤ M₀ * y := by
  have heach : ∀ x : R, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ y ∈ Ioo 0 δ, |β_eval x.1 y| ≤ C * y := by
    rintro ⟨γ, hγ⟩
    obtain ⟨hγp, hγeq⟩ := hconv γ hγ
    have hasymp : HasPuiseuxOrderAsymptotic γ (β_eval γ) := by
      have h0 := hasPuiseuxOrderAsymptotic_toPuiseuxOfConv (β_eval γ) hγp
      rwa [hγeq] at h0
    exact hasymp.exists_abs_le_linear (hord γ hγ)
  choose C_br δ_br hC_br hδ_br hb_br using heach
  let M₀ : ℝ := R.attach.fold max 0 C_br
  have hM₀ : 0 ≤ M₀ := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  let δ_lin : ℝ := if h : R.Nonempty then R.attach.inf' h.attach δ_br else 1
  have hδ_lin : 0 < δ_lin := by
    dsimp only [δ_lin]; split_ifs with h
    · exact (Finset.lt_inf'_iff h.attach).mpr fun x _ ↦ hδ_br x
    · exact one_pos
  refine ⟨M₀, δ_lin, hM₀, hδ_lin, fun γ hγ y hy ↦ ?_⟩
  let x : R := ⟨γ, hγ⟩
  have hx_δ : δ_lin ≤ δ_br x := by
    dsimp only [δ_lin]; split_ifs with h
    · exact Finset.inf'_le δ_br (Finset.mem_attach _ x)
    · exact absurd ⟨γ, hγ⟩ h
  have hx_C : C_br x ≤ M₀ :=
    (Finset.le_fold_max (C_br x)).mpr (Or.inr ⟨x, Finset.mem_attach _ x, le_rfl⟩)
  exact (hb_br x y ⟨hy.1, hy.2.trans_le hx_δ⟩).trans (mul_le_mul_of_nonneg_right hx_C hy.1.le)

private theorem exists_uniform_pair_bounds {R : Finset PuiseuxSeries}
    {β_eval : PuiseuxSeries → ℝ → ℝ}
    (hconv : ∀ γ ∈ R, ∃ hγ : Real.IsPuiseuxAtZero (β_eval γ), toPuiseuxOfConv (β_eval γ) hγ = γ)
    (hasymp : ∀ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ) (γ : PuiseuxSeries), γ ∈ R →
      HasPuiseuxOrderAsymptotic (toPuiseuxOfConv φ hφ - γ) (fun y ↦ φ y - β_eval γ y)) :
    ∃ c_lo c_hi δ_p : ℝ, 0 < c_lo ∧ 1 ≤ c_hi ∧ 0 < δ_p ∧
      ∀ γ₁ ∈ R, ∀ γ₂ ∈ R, γ₁ ≠ γ₂ → ∀ q : ℚ, puiseuxOrder (γ₁ - γ₂) = (q : WithTop ℚ) →
        ∀ y ∈ Ioo 0 δ_p,
          c_lo * y ^ (q : ℝ) ≤ |β_eval γ₁ y - β_eval γ₂ y| ∧
            |β_eval γ₁ y - β_eval γ₂ y| ≤ c_hi * y ^ (q : ℝ) := by
  classical
  let P : Finset (PuiseuxSeries × PuiseuxSeries) := (R ×ˢ R).filter fun p ↦ p.1 ≠ p.2
  have heach : ∀ p : P, ∃ q : ℚ, ∃ c₁ c₂ δ : ℝ,
      puiseuxOrder (p.1.1 - p.1.2) = (q : WithTop ℚ) ∧
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < δ ∧
      ∀ y ∈ Ioo 0 δ,
        c₁ * y ^ (q : ℝ) ≤ |β_eval p.1.1 y - β_eval p.1.2 y| ∧
          |β_eval p.1.1 y - β_eval p.1.2 y| ≤ c₂ * y ^ (q : ℝ) := by
    rintro ⟨⟨γ₁, γ₂⟩, hp⟩
    have hmem := Finset.mem_filter.mp hp
    have hprod := Finset.mem_product.mp hmem.1
    obtain ⟨q, hq⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hmem.2)
    obtain ⟨h1, heq1⟩ := hconv γ₁ hprod.1
    have ha := hasymp (β_eval γ₁) h1 γ₂ hprod.2
    rw [heq1] at ha
    obtain ⟨c₁, c₂, δ, hc₁, hc₁₂, hδ, hb⟩ := ha.2 q hq
    exact ⟨q, c₁, c₂, δ, hq, hc₁, hc₁₂, hδ, hb⟩
  choose q_p c₁_p c₂_p δ_p hq_p hc₁_p _ hδ_p hb_p using heach
  let c_lo : ℝ := if h : P.Nonempty then P.attach.inf' h.attach c₁_p else 1
  let c_hi : ℝ := P.attach.fold max 1 c₂_p
  let δ_min : ℝ := if h : P.Nonempty then P.attach.inf' h.attach δ_p else 1
  have hc_lo : 0 < c_lo := by
    dsimp only [c_lo]; split_ifs with h
    · exact (Finset.lt_inf'_iff h.attach).mpr fun x _ ↦ hc₁_p x
    · exact one_pos
  have hc_hi : 1 ≤ c_hi := (Finset.le_fold_max 1).mpr (Or.inl le_rfl)
  have hδ_min : 0 < δ_min := by
    dsimp only [δ_min]; split_ifs with h
    · exact (Finset.lt_inf'_iff h.attach).mpr fun x _ ↦ hδ_p x
    · exact one_pos
  refine ⟨c_lo, c_hi, δ_min, hc_lo, hc_hi, hδ_min, fun γ₁ hγ₁ γ₂ hγ₂ hne q hq y hy ↦ ?_⟩
  have hp_mem : (γ₁, γ₂) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hγ₁, hγ₂⟩, hne⟩
  let x : P := ⟨(γ₁, γ₂), hp_mem⟩
  have hP_ne : P.Nonempty := ⟨(γ₁, γ₂), hp_mem⟩
  have hq_eq : q_p x = q := WithTop.coe_inj.mp ((hq_p x).symm.trans hq)
  have hx_δ : δ_min ≤ δ_p x := by
    dsimp only [δ_min]
    simp only [hP_ne, ↓reduceDIte]
    exact Finset.inf'_le δ_p (Finset.mem_attach _ x)
  have hx_lo : c_lo ≤ c₁_p x := by
    dsimp only [c_lo]
    simp only [hP_ne, ↓reduceDIte]
    exact Finset.inf'_le c₁_p (Finset.mem_attach _ x)
  have hx_hi : c₂_p x ≤ c_hi :=
    (Finset.le_fold_max (c₂_p x)).mpr (Or.inr ⟨x, Finset.mem_attach _ x, le_rfl⟩)
  obtain ⟨hlo, hhi⟩ := hb_p x y ⟨hy.1, hy.2.trans_le hx_δ⟩
  rw [hq_eq] at hlo hhi
  exact ⟨(mul_le_mul_of_nonneg_right hx_lo (Real.rpow_nonneg hy.1.le _)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hx_hi (Real.rpow_nonneg hy.1.le _))⟩

private noncomputable def branchDist (β_eval : PuiseuxSeries → ℝ → ℝ)
    (R : Finset PuiseuxSeries) (x y : ℝ) : ℝ :=
  if h : R.Nonempty then R.inf' h (fun γ ↦ |x - β_eval γ y|) else y

private theorem branchDist_of_nonempty {β_eval : PuiseuxSeries → ℝ → ℝ}
    {R : Finset PuiseuxSeries} (hR : R.Nonempty) (x y : ℝ) :
    branchDist β_eval R x y = R.inf' hR (fun γ ↦ |x - β_eval γ y|) := by
  dsimp only [branchDist]
  simp only [hR, ↓reduceDIte]

private theorem branchDist_of_not_nonempty {β_eval : PuiseuxSeries → ℝ → ℝ}
    {R : Finset PuiseuxSeries} (hR : ¬ R.Nonempty) (x y : ℝ) :
    branchDist β_eval R x y = y := by
  dsimp only [branchDist]
  simp only [hR, ↓reduceDIte]

private theorem branchDist_le_abs_sub {β_eval : PuiseuxSeries → ℝ → ℝ}
    {R : Finset PuiseuxSeries} {γ : PuiseuxSeries} (hγ : γ ∈ R) (x y : ℝ) :
    branchDist β_eval R x y ≤ |x - β_eval γ y| := by
  rw [branchDist_of_nonempty ⟨γ, hγ⟩]
  exact Finset.inf'_le _ hγ

private theorem branchDist_nonneg (β_eval : PuiseuxSeries → ℝ → ℝ)
    (R : Finset PuiseuxSeries) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ branchDist β_eval R x y := by
  by_cases hR : R.Nonempty
  · rw [branchDist_of_nonempty hR]
    exact (Finset.le_inf'_iff hR _).mpr fun _ _ ↦ abs_nonneg _
  · rw [branchDist_of_not_nonempty hR]
    exact hy

private theorem branchDist_le_three_mul {β_eval : PuiseuxSeries → ℝ → ℝ}
    {R : Finset PuiseuxSeries} {M x y : ℝ} (hM : 1 ≤ M) (hy : 0 < y)
    (hx : |x| ≤ 2 * M * y) (hβ : ∀ γ ∈ R, |β_eval γ y| ≤ M * y) :
    branchDist β_eval R x y ≤ 3 * M * y := by
  by_cases hR : R.Nonempty
  · obtain ⟨γ, hγ⟩ := hR
    calc branchDist β_eval R x y ≤ |x - β_eval γ y| := branchDist_le_abs_sub hγ x y
      _ ≤ |x| + |β_eval γ y| := abs_sub _ _
      _ ≤ 2 * M * y + M * y := add_le_add hx (hβ γ hγ)
      _ = 3 * M * y := by ring
  · rw [branchDist_of_not_nonempty hR]
    nlinarith

private theorem sector_setDist_equiv_branchDist {Z : Set (ℝ × ℝ)} {R : Finset PuiseuxSeries}
    {β_eval : PuiseuxSeries → ℝ → ℝ} {δ₀ L M x y : ℝ}
    (h0Z : (0, 0) ∈ Z) (hL : 0 ≤ L) (hM : 1 ≤ M)
    (hy0 : 0 < y) (hbound_y : (3 * M + 2) * y < δ₀) (hx : |x| ≤ 2 * M * y)
    (hβ_lin : ∀ γ ∈ R, |β_eval γ y| ≤ M * y)
    (hlip : ∀ γ ∈ R, ∀ y₁ ∈ Ioo 0 δ₀, ∀ y₂ ∈ Ioo 0 δ₀,
      |β_eval γ y₁ - β_eval γ y₂| ≤ L * |y₁ - y₂|)
    (hZ_box : ∀ x' y' : ℝ, |x'| < δ₀ → 0 < y' → y' < δ₀ →
      ((x', y') ∈ Z ↔ ∃ γ ∈ R, x' = β_eval γ y')) :
    min (1 / (3 * M)) (1 / (L + 1)) * branchDist β_eval R x y ≤ setDist (x, y) Z ∧
      setDist (x, y) Z ≤ (2 * M + 1) * branchDist β_eval R x y := by
  have hy_δ₀ : y < δ₀ := by nlinarith
  have hd_nonneg : 0 ≤ branchDist β_eval R x y := branchDist_nonneg β_eval R x hy0.le
  have hd_3M : branchDist β_eval R x y ≤ 3 * M * y :=
    branchDist_le_three_mul hM hy0 hx hβ_lin
  have h1_div_3M : (1 / (3 * M)) * branchDist β_eval R x y ≤ y := by
    have hpos : (0 : ℝ) < 3 * M := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hpos]; exact hd_3M
  refine ⟨le_setDist_of_forall_mem ⟨(0, 0), h0Z⟩ fun p hp ↦ ?_, ?_⟩
  · by_cases hp2_le : p.2 ≤ 0
    · calc min (1 / (3 * M)) (1 / (L + 1)) * branchDist β_eval R x y
          ≤ (1 / (3 * M)) * branchDist β_eval R x y :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hd_nonneg
        _ ≤ y := h1_div_3M
        _ ≤ y - p.2 := by linarith
        _ ≤ |y - p.2| := le_abs_self _
        _ ≤ dist (euclidPt (x, y)) (euclidPt p) := abs_sub_le_euclidPt_dist_snd (x, y) p
    · push Not at hp2_le
      by_cases hp2_ge : δ₀ ≤ p.2
      · calc min (1 / (3 * M)) (1 / (L + 1)) * branchDist β_eval R x y
            ≤ (1 / (3 * M)) * branchDist β_eval R x y :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hd_nonneg
          _ ≤ y := h1_div_3M
          _ ≤ δ₀ - y := by nlinarith
          _ ≤ p.2 - y := by linarith
          _ ≤ |y - p.2| := abs_sub_comm y p.2 ▸ le_abs_self _
          _ ≤ dist (euclidPt (x, y)) (euclidPt p) := abs_sub_le_euclidPt_dist_snd (x, y) p
      · push Not at hp2_ge
        by_cases hp1_ge : δ₀ ≤ |p.1|
        · calc min (1 / (3 * M)) (1 / (L + 1)) * branchDist β_eval R x y
              ≤ (1 / (3 * M)) * branchDist β_eval R x y :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hd_nonneg
            _ ≤ y := h1_div_3M
            _ ≤ δ₀ - 2 * M * y := by nlinarith
            _ ≤ |p.1| - |x| := by linarith
            _ ≤ |x - p.1| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub p.1 x
            _ ≤ dist (euclidPt (x, y)) (euclidPt p) := abs_sub_le_euclidPt_dist_fst (x, y) p
        · push Not at hp1_ge
          obtain ⟨γ, hγ, hp1_eq⟩ := (hZ_box p.1 p.2 hp1_ge hp2_le hp2_ge).mp hp
          have hd_le : branchDist β_eval R x y ≤ |x - β_eval γ y| := branchDist_le_abs_sub hγ x y
          have hlip_γ : |β_eval γ y - β_eval γ p.2| ≤ L * |y - p.2| :=
            hlip γ hγ y ⟨hy0, hy_δ₀⟩ p.2 ⟨hp2_le, hp2_ge⟩
          have htri : branchDist β_eval R x y ≤
              (L + 1) * dist (euclidPt (x, y)) (euclidPt p) := by
            calc branchDist β_eval R x y ≤ |x - β_eval γ y| := hd_le
              _ ≤ |x - p.1| + |p.1 - β_eval γ y| := abs_sub_le x p.1 (β_eval γ y)
              _ = |x - p.1| + |β_eval γ y - β_eval γ p.2| := by
                  rw [hp1_eq, abs_sub_comm (β_eval γ p.2) (β_eval γ y)]
              _ ≤ dist (euclidPt (x, y)) (euclidPt p) + L * |y - p.2| :=
                  add_le_add (abs_sub_le_euclidPt_dist_fst (x, y) p) hlip_γ
              _ ≤ dist (euclidPt (x, y)) (euclidPt p) +
                    L * dist (euclidPt (x, y)) (euclidPt p) :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left
                    (abs_sub_le_euclidPt_dist_snd (x, y) p) hL)
              _ = (L + 1) * dist (euclidPt (x, y)) (euclidPt p) := by ring
          have hL1 : (0 : ℝ) < L + 1 := by linarith
          calc min (1 / (3 * M)) (1 / (L + 1)) * branchDist β_eval R x y
              ≤ (1 / (L + 1)) * branchDist β_eval R x y :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hd_nonneg
            _ = branchDist β_eval R x y / (L + 1) := by ring
            _ ≤ dist (euclidPt (x, y)) (euclidPt p) := (div_le_iff₀' hL1).mpr htri
  · by_cases hR_ne : R.Nonempty
    · obtain ⟨γ₀, hγ₀, hmin_eq⟩ :=
        Finset.exists_mem_eq_inf' hR_ne (fun γ ↦ |x - β_eval γ y|)
      have hβ₀_lt : |β_eval γ₀ y| < δ₀ := by have := hβ_lin γ₀ hγ₀; nlinarith
      have hmem_Z : (β_eval γ₀ y, y) ∈ Z :=
        (hZ_box (β_eval γ₀ y) y hβ₀_lt hy0 hy_δ₀).mpr ⟨γ₀, hγ₀, rfl⟩
      rw [branchDist_of_nonempty hR_ne]
      calc setDist (x, y) Z ≤ dist (euclidPt (x, y)) (euclidPt (β_eval γ₀ y, y)) :=
            setDist_le_dist_of_mem hmem_Z
        _ ≤ |x - β_eval γ₀ y| + |y - y| := euclidPt_dist_le_abs_add_abs _ _
        _ = R.inf' hR_ne (fun γ ↦ |x - β_eval γ y|) := by rw [sub_self, abs_zero, add_zero, hmin_eq]
        _ ≤ (2 * M + 1) * R.inf' hR_ne (fun γ ↦ |x - β_eval γ y|) := by
            have h0 : 0 ≤ R.inf' hR_ne (fun γ ↦ |x - β_eval γ y|) := by
              rw [hmin_eq]; exact abs_nonneg _
            nlinarith
    · rw [branchDist_of_not_nonempty hR_ne]
      calc setDist (x, y) Z ≤ dist (euclidPt (x, y)) (euclidPt (0, 0)) :=
            setDist_le_dist_of_mem h0Z
        _ ≤ |x - 0| + |y - 0| := euclidPt_dist_le_abs_add_abs _ _
        _ = |x| + y := by rw [sub_zero, sub_zero, abs_of_pos hy0]
        _ ≤ (2 * M + 1) * y := by linarith

private theorem add_rpow_le_two_rpow_mul {a b β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) :
    (a + b) ^ β ≤ 2 ^ β * (a ^ β + b ^ β) := by
  have hab : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (a + b) ^ β ≤ (2 * max a b) ^ β := Real.rpow_le_rpow (by positivity) hab hβ
    _ = 2 ^ β * (max a b) ^ β := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ 2 ^ β * (a ^ β + b ^ β) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two β)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha β)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb β)

private theorem rpow_le_self_of_nonneg_le_one {x β : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hβ : 1 ≤ β) : x ^ β ≤ x := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [Real.zero_rpow (by linarith)]
  · simpa using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hβ

private theorem orderDist_ne_top_of_notMem {ϕ : PuiseuxSeries} {R : Finset PuiseuxSeries}
    (hnot : ϕ ∉ R) : orderDist ϕ R ≠ ⊤ := by
  by_cases hne : R.Nonempty
  · rw [orderDist_of_nonempty hne]
    intro htop
    obtain ⟨γ, hγ, hγ_eq⟩ := Finset.exists_mem_eq_sup' hne (fun β ↦ puiseuxOrder (ϕ - β))
    have h0 : ϕ - γ = 0 := puiseuxOrder_eq_top_iff.mp (hγ_eq.symm.trans htop)
    exact hnot (sub_eq_zero.mp h0 ▸ hγ)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    rw [orderDist_empty]; exact WithTop.coe_ne_top

private theorem exists_upper_sector_separation_bound {f g : ℝ → ℝ → ℝ} {m_f : ℕ}
    (hf : IsMiniRegularInX f m_f)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) {β : ℝ} (hβ : 1 ≤ β)
    {R_f R_g R_h R_all : Finset PuiseuxSeries}
    (hRf : R_f = realPuiseuxRoots f)
    (hRh_mem : ∀ γ, γ ∈ R_h ↔ γ ∈ R_f ∧ γ ∈ R_g)
    (hRall_mem : ∀ γ, γ ∈ R_all ↔ γ ∈ R_f ∨ γ ∈ R_g)
    (h_pos_f : ∀ ϕ ∈ R_f, ϕ ∉ R_g → ∀ dg dh : ℚ,
      orderDist ϕ R_g = (dg : WithTop ℚ) →
      orderDist ϕ R_h = (dh : WithTop ℚ) →
      ((dg / dh : ℚ) : ℝ) ≤ β)
    {β_eval : PuiseuxSeries → ℝ → ℝ} {δ₀ L δ_lin M : ℝ}
    (hδ₀ : 0 < δ₀) (hL : 0 ≤ L) (hδ_lin : 0 < δ_lin) (hM : 1 ≤ M)
    (hconv : ∀ γ ∈ R_all,
      ∃ hγ : Real.IsPuiseuxAtZero (β_eval γ), toPuiseuxOfConv (β_eval γ) hγ = γ)
    (hasymp : ∀ (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ) (γ : PuiseuxSeries), γ ∈ R_all →
      HasPuiseuxOrderAsymptotic (toPuiseuxOfConv φ hφ - γ) (fun y ↦ φ y - β_eval γ y))
    (hlip : ∀ γ ∈ R_all,
      ∀ y₁ ∈ Ioo 0 δ₀, ∀ y₂ ∈ Ioo 0 δ₀, |β_eval γ y₁ - β_eval γ y₂| ≤ L * |y₁ - y₂|)
    (hf_box : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      (f x y = 0 ↔ ∃ γ ∈ R_f, x = β_eval γ y))
    (hg_box : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      (g x y = 0 ↔ ∃ γ ∈ R_g, x = β_eval γ y))
    (hinter_box : ∀ x y : ℝ, |x| < δ₀ → 0 < y → y < δ₀ →
      ((f x y = 0 ∧ g x y = 0) ↔ ∃ γ ∈ R_h, x = β_eval γ y))
    (hβ_lin : ∀ γ ∈ R_all, ∀ y ∈ Ioo 0 δ_lin, |β_eval γ y| ≤ M * y) :
    ∃ C_up r_up : ℝ, 0 < C_up ∧ 0 < r_up ∧
      ∀ x y : ℝ, 0 < y → y ≤ r_up → |x| ≤ 2 * M * y →
        C_up * setDist (x, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ β ≤
          setDist (x, y) (zeroLocus2D f) + setDist (x, y) (zeroLocus2D g) := by
  obtain ⟨c_lo, c_hi, δ_p, hc_lo, hc_hi, hδ_p, hpair⟩ :=
    exists_uniform_pair_bounds hconv hasymp
  let C_br : ℝ := 2 ^ β * (1 + c_hi ^ β / c_lo)
  have hC_br_pos : 0 < C_br := by positivity
  have h1_le_2β : (1 : ℝ) ≤ 2 ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (zero_le_one.trans hβ)
  have h1_le_chiβ : (1 : ℝ) ≤ c_hi ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_le hc_hi (zero_le_one.trans hβ)
  have h1_le_Cbr : 1 ≤ C_br := by
    have : (0 : ℝ) ≤ c_hi ^ β / c_lo := by positivity
    nlinarith
  have hinv_le_Cbr : 1 / c_lo ≤ C_br := by
    have hle : 1 / c_lo ≤ c_hi ^ β / c_lo :=
      div_le_div_of_nonneg_right h1_le_chiβ hc_lo.le
    nlinarith
  let c_sec : ℝ := min (1 / (3 * M)) (1 / (L + 1))
  have hc_sec_pos : 0 < c_sec := lt_min (by positivity) (by positivity)
  let C_up : ℝ := c_sec / ((2 * M + 1) ^ β * C_br)
  have hC_up_pos : 0 < C_up := by positivity
  let r_up : ℝ := min (min (δ₀ / (3 * M + 3)) (δ_lin / 2)) (min (δ_p / 2) (1 / (3 * M + 1)))
  have hr_up_pos : 0 < r_up := lt_min (lt_min (div_pos hδ₀ (by linarith)) (half_pos hδ_lin))
    (lt_min (half_pos hδ_p) (div_pos one_pos (by linarith)))
  refine ⟨C_up, r_up, hC_up_pos, hr_up_pos, fun x y hy0 hy_r hx ↦ ?_⟩
  have hy_div_δ₀ : y ≤ δ₀ / (3 * M + 3) :=
    hy_r.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy_3M2 : (3 * M + 2) * y < δ₀ := by
    have := (le_div_iff₀' (by linarith : (0 : ℝ) < 3 * M + 3)).mp hy_div_δ₀
    nlinarith
  have hy_lin : y ∈ Ioo 0 δ_lin := ⟨hy0, lt_of_le_of_lt
    (hy_r.trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hδ_lin)⟩
  have hy_p : y ∈ Ioo 0 δ_p := ⟨hy0, lt_of_le_of_lt
    (hy_r.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hδ_p)⟩
  have hy_3M1 : (3 * M + 1) * y ≤ 1 := (le_div_iff₀' (by linarith : (0 : ℝ) < 3 * M + 1)).mp
    (hy_r.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hy1 : y ≤ 1 := by nlinarith
  have hlin_y : ∀ γ ∈ R_all, |β_eval γ y| ≤ M * y := fun γ hγ ↦ hβ_lin γ hγ y hy_lin
  have hf_eq := sector_setDist_equiv_branchDist (Z := zeroLocus2D f) (R := R_f) hf0 hL hM
    hy0 hy_3M2 hx (fun γ hγ ↦ hlin_y γ ((hRall_mem γ).mpr (Or.inl hγ)))
    (fun γ hγ ↦ hlip γ ((hRall_mem γ).mpr (Or.inl hγ))) hf_box
  have hg_eq := sector_setDist_equiv_branchDist (Z := zeroLocus2D g) (R := R_g) hg0 hL hM
    hy0 hy_3M2 hx (fun γ hγ ↦ hlin_y γ ((hRall_mem γ).mpr (Or.inr hγ)))
    (fun γ hγ ↦ hlip γ ((hRall_mem γ).mpr (Or.inr hγ))) hg_box
  have hh_eq := sector_setDist_equiv_branchDist (Z := zeroLocus2D f ∩ zeroLocus2D g) (R := R_h)
    ⟨hf0, hg0⟩ hL hM hy0 hy_3M2 hx
    (fun γ hγ ↦ hlin_y γ ((hRall_mem γ).mpr (Or.inl ((hRh_mem γ).mp hγ).1)))
    (fun γ hγ ↦ hlip γ ((hRall_mem γ).mpr (Or.inl ((hRh_mem γ).mp hγ).1))) hinter_box
  set Df := branchDist β_eval R_f x y
  set Dg := branchDist β_eval R_g x y
  set Dh := branchDist β_eval R_h x y
  have hDf0 : 0 ≤ Df := branchDist_nonneg β_eval R_f x hy0.le
  have hDg0 : 0 ≤ Dg := branchDist_nonneg β_eval R_g x hy0.le
  have hDh0 : 0 ≤ Dh := branchDist_nonneg β_eval R_h x hy0.le
  have hDf1 : Df ≤ 1 := (branchDist_le_three_mul hM hy0 hx
    (fun γ hγ ↦ hlin_y γ ((hRall_mem γ).mpr (Or.inl hγ)))).trans (by nlinarith)
  have hDh1 : Dh ≤ 1 := (branchDist_le_three_mul hM hy0 hx
    (fun γ hγ ↦ hlin_y γ ((hRall_mem γ).mpr (Or.inl ((hRh_mem γ).mp hγ).1)))).trans
    (by nlinarith)
  have hbr_ineq : Dh ^ β ≤ C_br * (Df + Dg) := by
    by_cases hRf_ne : R_f.Nonempty
    · by_cases hRg_ne : R_g.Nonempty
      · obtain ⟨β_f, hβ_f, hDf_eq⟩ :=
          Finset.exists_mem_eq_inf' hRf_ne (fun γ ↦ |x - β_eval γ y|)
        obtain ⟨β_g, hβ_g, hDg_eq⟩ :=
          Finset.exists_mem_eq_inf' hRg_ne (fun γ ↦ |x - β_eval γ y|)
        have hDf_val : Df = |x - β_eval β_f y| := by
          dsimp only [Df]; rw [branchDist_of_nonempty hRf_ne, hDf_eq]
        have hDg_val : Dg = |x - β_eval β_g y| := by
          dsimp only [Dg]; rw [branchDist_of_nonempty hRg_ne, hDg_eq]
        by_cases hmem_g : β_f ∈ R_g
        · have hmem_h : β_f ∈ R_h := (hRh_mem β_f).mpr ⟨hβ_f, hmem_g⟩
          have hDh_le_Df : Dh ≤ Df := by
            rw [hDf_val]; exact branchDist_le_abs_sub hmem_h x y
          calc Dh ^ β ≤ Dh := rpow_le_self_of_nonneg_le_one hDh0 hDh1 hβ
            _ ≤ Df + Dg := by linarith
            _ ≤ C_br * (Df + Dg) := by nlinarith
        · have hnot_h : β_f ∉ R_h := fun hh ↦ hmem_g ((hRh_mem β_f).mp hh).2
          obtain ⟨dg, hdg⟩ := WithTop.ne_top_iff_exists.mp (orderDist_ne_top_of_notMem hmem_g)
          obtain ⟨dh, hdh⟩ := WithTop.ne_top_iff_exists.mp (orderDist_ne_top_of_notMem hnot_h)
          have hratio : ((dg / dh : ℚ) : ℝ) ≤ β := h_pos_f β_f hβ_f hmem_g dg dh hdg.symm hdh.symm
          have hdh1 : (1 : ℚ) ≤ dh := one_le_of_orderDist_eq_coe
            (one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf (hRf ▸ hβ_f))
            (fun γ hγ ↦ one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf
              (hRf ▸ ((hRh_mem γ).mp hγ).1)) hdh.symm
          have hdh_pos : (0 : ℝ) < (dh : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hdh1)
          have hdg_le : (dg : ℝ) ≤ (dh : ℝ) * β := by
            rw [Rat.cast_div] at hratio
            have := (div_le_iff₀ hdh_pos).mp hratio; linarith
          have hne_fg : β_f ≠ β_g := fun heq ↦ hmem_g (heq ▸ hβ_g)
          obtain ⟨q_fg, hq_fg⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hne_fg)
          have hq_le_dg : q_fg ≤ dg := WithTop.coe_le_coe.mp (by
            rw [← hq_fg, hdg, orderDist_of_nonempty hRg_ne]
            exact Finset.le_sup' (fun γ ↦ puiseuxOrder (β_f - γ)) hβ_g)
          have hq_le_dhβ : (q_fg : ℝ) ≤ (dh : ℝ) * β :=
            (by exact_mod_cast hq_le_dg : (q_fg : ℝ) ≤ dg).trans hdg_le
          have hpair_fg := (hpair β_f ((hRall_mem β_f).mpr (Or.inl hβ_f)) β_g
            ((hRall_mem β_g).mpr (Or.inr hβ_g)) hne_fg q_fg hq_fg y hy_p).1
          have htri_fg : |β_eval β_f y - β_eval β_g y| ≤ Df + Dg := by
            rw [hDf_val, hDg_val, abs_sub_comm x (β_eval β_f y)]
            exact abs_sub_le (β_eval β_f y) x (β_eval β_g y)
          have hy_dhβ_bound : y ^ ((dh : ℝ) * β) ≤ (1 / c_lo) * (Df + Dg) := by
            have hrpow_fg : y ^ ((dh : ℝ) * β) ≤ y ^ (q_fg : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hy0 hy1 hq_le_dhβ
            have h1 : c_lo * y ^ ((dh : ℝ) * β) ≤ Df + Dg :=
              (mul_le_mul_of_nonneg_left hrpow_fg hc_lo.le).trans (hpair_fg.trans htri_fg)
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc_lo]; linarith
          by_cases hRh_ne : R_h.Nonempty
          · obtain ⟨γ_h, hγ_h, hγ_sup⟩ :=
              Finset.exists_mem_eq_sup' hRh_ne (fun γ ↦ puiseuxOrder (β_f - γ))
            have hord_fh : puiseuxOrder (β_f - γ_h) = (dh : WithTop ℚ) :=
              hγ_sup.symm.trans ((orderDist_of_nonempty hRh_ne).symm.trans hdh.symm)
            have hne_fh : β_f ≠ γ_h := fun heq ↦ hnot_h (heq ▸ hγ_h)
            have hpair_fh := (hpair β_f ((hRall_mem β_f).mpr (Or.inl hβ_f)) γ_h
              ((hRall_mem γ_h).mpr (Or.inl ((hRh_mem γ_h).mp hγ_h).1)) hne_fh dh hord_fh y hy_p).2
            have hDh_le_sum : Dh ≤ Df + c_hi * y ^ (dh : ℝ) := by
              have hDh_γ : Dh ≤ |x - β_eval γ_h y| := branchDist_le_abs_sub hγ_h x y
              calc Dh ≤ |x - β_eval γ_h y| := hDh_γ
                _ ≤ |x - β_eval β_f y| + |β_eval β_f y - β_eval γ_h y| :=
                    abs_sub_le x (β_eval β_f y) (β_eval γ_h y)
                _ ≤ Df + c_hi * y ^ (dh : ℝ) := add_le_add (le_of_eq hDf_val.symm) hpair_fh
            have hb_nonneg : 0 ≤ c_hi * y ^ (dh : ℝ) := by positivity
            have hterm2 : (c_hi * y ^ (dh : ℝ)) ^ β = c_hi ^ β * y ^ ((dh : ℝ) * β) := by
              rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hy0.le _), Real.rpow_mul hy0.le]
            calc Dh ^ β ≤ (Df + c_hi * y ^ (dh : ℝ)) ^ β :=
                  Real.rpow_le_rpow hDh0 hDh_le_sum (zero_le_one.trans hβ)
              _ ≤ 2 ^ β * (Df ^ β + (c_hi * y ^ (dh : ℝ)) ^ β) :=
                  add_rpow_le_two_rpow_mul hDf0 hb_nonneg (zero_le_one.trans hβ)
              _ = 2 ^ β * (Df ^ β + c_hi ^ β * y ^ ((dh : ℝ) * β)) := by rw [hterm2]
              _ ≤ 2 ^ β * ((Df + Dg) + c_hi ^ β * ((1 / c_lo) * (Df + Dg))) := by
                  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
                  · exact (rpow_le_self_of_nonneg_le_one hDf0 hDf1 hβ).trans
                      (le_add_of_nonneg_right hDg0)
                  · exact mul_le_mul_of_nonneg_left hy_dhβ_bound (by positivity)
              _ = C_br * (Df + Dg) := by dsimp only [C_br]; ring
          · have hRh_empty : R_h = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRh_ne
            have hdh_one : dh = 1 :=
              WithTop.coe_inj.mp (hdh.trans (hRh_empty ▸ orderDist_empty β_f))
            have hDh_y : Dh = y := branchDist_of_not_nonempty hRh_ne x y
            rw [hDh_y]
            calc y ^ β = y ^ ((dh : ℝ) * β) := by rw [hdh_one, Rat.cast_one, one_mul]
              _ ≤ (1 / c_lo) * (Df + Dg) := hy_dhβ_bound
              _ ≤ C_br * (Df + Dg) := mul_le_mul_of_nonneg_right hinv_le_Cbr (by linarith)
      · have hRh_ne : ¬ R_h.Nonempty := fun ⟨γ, hγ⟩ ↦ hRg_ne ⟨γ, ((hRh_mem γ).mp hγ).2⟩
        have hDg_y : Dg = y := branchDist_of_not_nonempty hRg_ne x y
        have hDh_y : Dh = y := branchDist_of_not_nonempty hRh_ne x y
        rw [hDh_y]
        calc y ^ β ≤ y := rpow_le_self_of_nonneg_le_one hy0.le hy1 hβ
          _ = Dg := hDg_y.symm
          _ ≤ Df + Dg := le_add_of_nonneg_left hDf0
          _ ≤ C_br * (Df + Dg) := by nlinarith
    · have hRh_ne : ¬ R_h.Nonempty := fun ⟨γ, hγ⟩ ↦ hRf_ne ⟨γ, ((hRh_mem γ).mp hγ).1⟩
      have hDf_y : Df = y := branchDist_of_not_nonempty hRf_ne x y
      have hDh_y : Dh = y := branchDist_of_not_nonempty hRh_ne x y
      rw [hDh_y]
      calc y ^ β ≤ y := rpow_le_self_of_nonneg_le_one hy0.le hy1 hβ
        _ = Df := hDf_y.symm
        _ ≤ Df + Dg := le_add_of_nonneg_right hDg0
        _ ≤ C_br * (Df + Dg) := by nlinarith
  have hd_up : setDist (x, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ β ≤
      (2 * M + 1) ^ β * C_br * (Df + Dg) := by
    have h2M1 : (0 : ℝ) ≤ 2 * M + 1 := by linarith
    calc setDist (x, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ β
        ≤ ((2 * M + 1) * Dh) ^ β :=
          Real.rpow_le_rpow (setDist_nonneg _ _) hh_eq.2 (zero_le_one.trans hβ)
      _ = (2 * M + 1) ^ β * Dh ^ β := Real.mul_rpow h2M1 hDh0
      _ ≤ (2 * M + 1) ^ β * (C_br * (Df + Dg)) :=
          mul_le_mul_of_nonneg_left hbr_ineq (by positivity)
      _ = (2 * M + 1) ^ β * C_br * (Df + Dg) := by ring
  have hc_lo_sum : c_sec * (Df + Dg) ≤
      setDist (x, y) (zeroLocus2D f) + setDist (x, y) (zeroLocus2D g) := by
    calc c_sec * (Df + Dg) = c_sec * Df + c_sec * Dg := mul_add _ _ _
      _ ≤ setDist (x, y) (zeroLocus2D f) + setDist (x, y) (zeroLocus2D g) :=
          add_le_add hf_eq.1 hg_eq.1
  have hdenom_pos : 0 < (2 * M + 1) ^ β * C_br := by positivity
  calc C_up * setDist (x, y) (zeroLocus2D f ∩ zeroLocus2D g) ^ β
      ≤ C_up * ((2 * M + 1) ^ β * C_br * (Df + Dg)) :=
        mul_le_mul_of_nonneg_left hd_up hC_up_pos.le
    _ = c_sec * (Df + Dg) := by
        dsimp only [C_up]; rw [← mul_assoc, div_mul_cancel₀ _ hdenom_pos.ne']
    _ ≤ setDist (x, y) (zeroLocus2D f) + setDist (x, y) (zeroLocus2D g) := hc_lo_sum

private theorem exists_outside_cone_separation_bound {f g : ℝ → ℝ → ℝ}
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) {β M δ_box : ℝ}
    (hβ : 1 ≤ β) (hM : 1 ≤ M) (hδ_box : 0 < δ_box)
    (hcone_f : ∀ z ∈ zeroLocus2D f, |z.1| < δ_box → |z.2| < δ_box → |z.1| ≤ M * |z.2|) :
    ∃ C_cone r_cone : ℝ, 0 < C_cone ∧ 0 < r_cone ∧
      ∀ p : ℝ × ℝ, ‖euclidPt p‖ ≤ r_cone → 2 * M * |p.2| ≤ |p.1| →
        C_cone * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β ≤
          setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) := by
  let C_cone : ℝ := 1 / (3 * (1 + M))
  have hC_cone : 0 < C_cone := by positivity
  let r_cone : ℝ := min (1 / 2) (δ_box / 3)
  have hr_cone : 0 < r_cone := lt_min (by norm_num) (div_pos hδ_box (by norm_num))
  refine ⟨C_cone, r_cone, hC_cone, hr_cone, fun p hp hsec ↦ ?_⟩
  have hp_norm_le_1 : ‖euclidPt p‖ ≤ 1 :=
    hp.trans ((min_le_left _ _).trans (by norm_num))
  have hp_norm_le_box : ‖euclidPt p‖ ≤ δ_box / 3 := hp.trans (min_le_right _ _)
  have hp1_le_norm : |p.1| ≤ ‖euclidPt p‖ := by
    simpa using abs_sub_le_euclidPt_dist_fst p (0, 0)
  have hp2_le_norm : |p.2| ≤ ‖euclidPt p‖ := by
    simpa using abs_sub_le_euclidPt_dist_snd p (0, 0)
  have hnorm_le_32 : ‖euclidPt p‖ ≤ (3 / 2) * |p.1| := by
    have hp2_half : |p.2| ≤ (1 / 2) * |p.1| := by nlinarith [abs_nonneg p.2]
    calc ‖euclidPt p‖ = dist (euclidPt p) (euclidPt (0, 0)) := by simp
      _ ≤ |p.1 - 0| + |p.2 - 0| := euclidPt_dist_le_abs_add_abs _ _
      _ = |p.1| + |p.2| := by simp
      _ ≤ (3 / 2) * |p.1| := by linarith
  have hdist_f : C_cone * ‖euclidPt p‖ ≤ setDist p (zeroLocus2D f) := by
    refine le_setDist_of_forall_mem ⟨(0, 0), hf0⟩ fun z hz ↦ ?_
    have hc_le_1 : C_cone ≤ 1 := by
      dsimp only [C_cone]; rw [div_le_one (by linarith)]; linarith
    by_cases hz1 : δ_box ≤ |z.1|
    · calc C_cone * ‖euclidPt p‖ ≤ 1 * ‖euclidPt p‖ :=
            mul_le_mul_of_nonneg_right hc_le_1 (norm_nonneg _)
        _ ≤ δ_box - |p.1| := by linarith
        _ ≤ |z.1| - |p.1| := by linarith
        _ ≤ |p.1 - z.1| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub z.1 p.1
        _ ≤ dist (euclidPt p) (euclidPt z) := abs_sub_le_euclidPt_dist_fst p z
    · push Not at hz1
      by_cases hz2 : δ_box ≤ |z.2|
      · calc C_cone * ‖euclidPt p‖ ≤ 1 * ‖euclidPt p‖ :=
              mul_le_mul_of_nonneg_right hc_le_1 (norm_nonneg _)
          _ ≤ δ_box - |p.2| := by linarith
          _ ≤ |z.2| - |p.2| := by linarith
          _ ≤ |p.2 - z.2| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub z.2 p.2
          _ ≤ dist (euclidPt p) (euclidPt z) := abs_sub_le_euclidPt_dist_snd p z
      · push Not at hz2
        have hzc : |z.1| ≤ M * |z.2| := hcone_f z hz hz1 hz2
        have hd1 : |p.1| - |z.1| ≤ dist (euclidPt p) (euclidPt z) :=
          (abs_sub_abs_le_abs_sub p.1 z.1).trans (abs_sub_le_euclidPt_dist_fst p z)
        have hd2 : |z.2| - |p.2| ≤ dist (euclidPt p) (euclidPt z) :=
          (abs_sub_abs_le_abs_sub z.2 p.2).trans
            (abs_sub_comm p.2 z.2 ▸ abs_sub_le_euclidPt_dist_snd p z)
        have hcomb : (1 / 3) * ‖euclidPt p‖ ≤ (1 + M) * dist (euclidPt p) (euclidPt z) := by
          have hM0 : 0 ≤ M := zero_le_one.trans hM
          have hmul2 : M * (|z.2| - |p.2|) ≤ M * dist (euclidPt p) (euclidPt z) :=
            mul_le_mul_of_nonneg_left hd2 hM0
          nlinarith
        dsimp only [C_cone]
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (by linarith : (0 : ℝ) < 3 * (1 + M))]
        linarith
  have hd_inter_le_norm : setDist p (zeroLocus2D f ∩ zeroLocus2D g) ≤ ‖euclidPt p‖ := by
    simpa using setDist_le_dist_of_mem (p := p) (show (0, 0) ∈ zeroLocus2D f ∩ zeroLocus2D g from
      ⟨hf0, hg0⟩)
  have hd_inter_rpow : setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β ≤ ‖euclidPt p‖ :=
    (rpow_le_self_of_nonneg_le_one (setDist_nonneg _ _)
      (hd_inter_le_norm.trans hp_norm_le_1) hβ).trans hd_inter_le_norm
  calc C_cone * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β
      ≤ C_cone * ‖euclidPt p‖ := mul_le_mul_of_nonneg_left hd_inter_rpow hC_cone.le
    _ ≤ setDist p (zeroLocus2D f) := hdist_f
    _ ≤ setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) :=
        le_add_of_nonneg_right (setDist_nonneg _ _)

/-- **Pointwise Separation Bound from Real Root Branch Ratios**:
for mini-regular real analytic germs `f` and `g` vanishing at `(0, 0)` and `β ≥ 1`, if every
real Newton–Puiseux root of `f` not belonging to `realPuiseuxRoots g` (for both `(f, g)` and the
reflected pair `(f(x, -y), g(x, -y))`) has order-distance ratio `dg / dh ≤ β`, then
`HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) β` holds. -/
theorem hasSeparationLojasiewiczBound_of_root_ratios {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) {β : ℝ} (hβ : 1 ≤ β)
    (h_pos_f : ∀ ϕ ∈ realPuiseuxRoots f, ϕ ∉ realPuiseuxRoots g → ∀ dg dh : ℚ,
      orderDist ϕ (realPuiseuxRoots g) = (dg : WithTop ℚ) →
      orderDist ϕ (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) =
        (dh : WithTop ℚ) →
      ((dg / dh : ℚ) : ℝ) ≤ β)
    (h_neg_f : ∀ ϕ ∈ realPuiseuxRoots (fun x y ↦ f x (-y)),
      ϕ ∉ realPuiseuxRoots (fun x y ↦ g x (-y)) → ∀ dg dh : ℚ,
      orderDist ϕ (realPuiseuxRoots (fun x y ↦ g x (-y))) = (dg : WithTop ℚ) →
      orderDist ϕ (let R := realPuiseuxRoots (fun x y ↦ f x (-y));
        let S := realPuiseuxRoots (fun x y ↦ g x (-y));
        by classical exact R ∩ S) = (dh : WithTop ℚ) →
      ((dg / dh : ℚ) : ℝ) ≤ β) :
    HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) β := by
  classical
  let f_neg : ℝ → ℝ → ℝ := fun x y ↦ f x (-y)
  let g_neg : ℝ → ℝ → ℝ := fun x y ↦ g x (-y)
  have hf_neg : IsMiniRegularInX f_neg m_f := isMiniRegularInX_comp_neg_snd hf
  have hg_neg : IsMiniRegularInX g_neg m_g := isMiniRegularInX_comp_neg_snd hg
  have hf_neg0 : f_neg 0 0 = 0 := by simp [f_neg, hf0]
  have hg_neg0 : g_neg 0 0 = 0 := by simp [g_neg, hg0]
  obtain ⟨β_pos, δ_pos, L_pos, hδ_pos, hL_pos, hconv_pos, hasymp_pos, hlip_pos, _,
    hf_box_pos, hg_box_pos, hinter_pos, hslice_pos⟩ :=
    exists_joint_miniRegular_weierstrass_box hf hg hf0 hg0
  obtain ⟨β_neg, δ_neg, L_neg, hδ_neg, hL_neg, hconv_neg, hasymp_neg, hlip_neg, _,
    hf_box_neg, hg_box_neg, hinter_neg, _⟩ :=
    exists_joint_miniRegular_weierstrass_box hf_neg hg_neg hf_neg0 hg_neg0
  let R_h_pos : Finset PuiseuxSeries := by
    classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g
  let R_all_pos : Finset PuiseuxSeries := by
    classical exact realPuiseuxRoots f ∪ realPuiseuxRoots g
  let R_h_neg : Finset PuiseuxSeries := by
    classical exact realPuiseuxRoots f_neg ∩ realPuiseuxRoots g_neg
  let R_all_neg : Finset PuiseuxSeries := by
    classical exact realPuiseuxRoots f_neg ∪ realPuiseuxRoots g_neg
  have hord_pos : ∀ γ ∈ R_all_pos, (1 : WithTop ℚ) ≤ puiseuxOrder γ := fun γ hγ ↦ by
    rcases Finset.mem_union.mp hγ with h1 | h2
    · exact one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf h1
    · exact one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg h2
  have hord_neg : ∀ γ ∈ R_all_neg, (1 : WithTop ℚ) ≤ puiseuxOrder γ := fun γ hγ ↦ by
    rcases Finset.mem_union.mp hγ with h1 | h2
    · exact one_le_puiseuxOrder_of_mem_realPuiseuxRoots hf_neg h1
    · exact one_le_puiseuxOrder_of_mem_realPuiseuxRoots hg_neg h2
  obtain ⟨M_pos, δ_lin_pos, _, hδ_lin_pos, hlin_pos⟩ :=
    exists_linear_bound_branches hord_pos (fun γ hγ ↦ hconv_pos γ (Finset.mem_union.mp hγ))
  obtain ⟨M_neg, δ_lin_neg, _, hδ_lin_neg, hlin_neg⟩ :=
    exists_linear_bound_branches hord_neg (fun γ hγ ↦ hconv_neg γ (Finset.mem_union.mp hγ))
  let M : ℝ := max 1 (max M_pos M_neg)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos_le : M_pos ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_neg_le : M_neg ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C_up, r_up, hC_up, hr_up, hb_up⟩ :=
    exists_upper_sector_separation_bound hf hf0 hg0 hβ rfl
      (fun γ ↦ Finset.mem_inter)
      (fun γ ↦ Finset.mem_union)
      h_pos_f hδ_pos hL_pos hδ_lin_pos hM1
      (fun γ hγ ↦ hconv_pos γ (Finset.mem_union.mp hγ))
      (fun φ hφ γ hγ ↦ hasymp_pos φ hφ γ (Finset.mem_union.mp hγ))
      (fun γ hγ ↦ hlip_pos γ (Finset.mem_union.mp hγ))
      hf_box_pos hg_box_pos
      (fun x y hx hy0 hy ↦ (hinter_pos x y hx hy0 hy).trans
        ⟨fun ⟨γ, hγ₁, hγ₂, hxγ⟩ ↦ ⟨γ, Finset.mem_inter.mpr ⟨hγ₁, hγ₂⟩, hxγ⟩,
         fun ⟨γ, hγ, hxγ⟩ ↦ ⟨γ, (Finset.mem_inter.mp hγ).1, (Finset.mem_inter.mp hγ).2, hxγ⟩⟩)
      (fun γ hγ y hy ↦ (hlin_pos γ hγ y hy).trans (mul_le_mul_of_nonneg_right hM_pos_le hy.1.le))
  obtain ⟨C_low, r_low, hC_low, hr_low, hb_low⟩ :=
    exists_upper_sector_separation_bound hf_neg hf_neg0 hg_neg0 hβ rfl
      (fun γ ↦ Finset.mem_inter)
      (fun γ ↦ Finset.mem_union)
      h_neg_f hδ_neg hL_neg hδ_lin_neg hM1
      (fun γ hγ ↦ hconv_neg γ (Finset.mem_union.mp hγ))
      (fun φ hφ γ hγ ↦ hasymp_neg φ hφ γ (Finset.mem_union.mp hγ))
      (fun γ hγ ↦ hlip_neg γ (Finset.mem_union.mp hγ))
      hf_box_neg hg_box_neg
      (fun x y hx hy0 hy ↦ (hinter_neg x y hx hy0 hy).trans
        ⟨fun ⟨γ, hγ₁, hγ₂, hxγ⟩ ↦ ⟨γ, Finset.mem_inter.mpr ⟨hγ₁, hγ₂⟩, hxγ⟩,
         fun ⟨γ, hγ, hxγ⟩ ↦ ⟨γ, (Finset.mem_inter.mp hγ).1, (Finset.mem_inter.mp hγ).2, hxγ⟩⟩)
      (fun γ hγ y hy ↦ (hlin_neg γ hγ y hy).trans (mul_le_mul_of_nonneg_right hM_neg_le hy.1.le))
  let δ_box : ℝ := min (min δ_pos δ_lin_pos) (min δ_neg δ_lin_neg)
  have hδ_box : 0 < δ_box := lt_min (lt_min hδ_pos hδ_lin_pos) (lt_min hδ_neg hδ_lin_neg)
  have hcone_f : ∀ z ∈ zeroLocus2D f, |z.1| < δ_box → |z.2| < δ_box → |z.1| ≤ M * |z.2| := by
    intro z hz hz1 hz2
    rcases lt_trichotomy z.2 0 with hz_neg | hz0 | hz_pos
    · have hy_pos : 0 < -z.2 := neg_pos.mpr hz_neg
      have hy_δ : -z.2 < δ_neg := by
        have : |-z.2| < δ_box := by simpa using hz2
        rw [abs_of_pos hy_pos] at this
        exact this.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hy_lin : -z.2 < δ_lin_neg := by
        have : |-z.2| < δ_box := by simpa using hz2
        rw [abs_of_pos hy_pos] at this
        exact this.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hz1_δ : |z.1| < δ_neg :=
        hz1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hfn0 : f_neg z.1 (-z.2) = 0 := by
        dsimp only [f_neg]; rw [neg_neg]; exact hz
      obtain ⟨γ, hγ, hz1_eq⟩ := (hf_box_neg z.1 (-z.2) hz1_δ hy_pos hy_δ).mp hfn0
      rw [hz1_eq, abs_of_neg hz_neg]
      exact (hlin_neg γ (Finset.mem_union_left _ hγ) (-z.2) ⟨hy_pos, hy_lin⟩).trans
        (mul_le_mul_of_nonneg_right hM_neg_le hy_pos.le)
    · have hz1_δ : |z.1| < δ_pos :=
        hz1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hz0' : f z.1 0 = 0 := by
        have hz' : f z.1 z.2 = 0 := hz
        rwa [hz0] at hz'
      have hz1_0 : z.1 = 0 := (hslice_pos z.1 hz1_δ).1.mp hz0'
      simp [hz1_0, hz0]
    · have hy_δ : z.2 < δ_pos := by
        rw [abs_of_pos hz_pos] at hz2
        exact hz2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hy_lin : z.2 < δ_lin_pos := by
        rw [abs_of_pos hz_pos] at hz2
        exact hz2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hz1_δ : |z.1| < δ_pos :=
        hz1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      obtain ⟨γ, hγ, hz1_eq⟩ := (hf_box_pos z.1 z.2 hz1_δ hz_pos hy_δ).mp hz
      rw [hz1_eq, abs_of_pos hz_pos]
      exact (hlin_pos γ (Finset.mem_union_left _ hγ) z.2 ⟨hz_pos, hy_lin⟩).trans
        (mul_le_mul_of_nonneg_right hM_pos_le hz_pos.le)
  obtain ⟨C_cone, r_cone, hC_cone, hr_cone, hb_cone⟩ :=
    exists_outside_cone_separation_bound hf0 hg0 hβ hM1 hδ_box hcone_f
  let C : ℝ := min C_cone (min C_up C_low)
  have hC : 0 < C := lt_min hC_cone (lt_min hC_up hC_low)
  let r : ℝ := min r_cone (min r_up r_low)
  have hr : 0 < r := lt_min hr_cone (lt_min hr_up hr_low)
  refine ⟨hβ, C, hC, r, hr, fun p hp ↦ ?_⟩
  have hd_pos : 0 ≤ setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β :=
    Real.rpow_nonneg (setDist_nonneg _ _) β
  by_cases hsec : 2 * M * |p.2| ≤ |p.1|
  · calc C * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β
        ≤ C_cone * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hd_pos
      _ ≤ setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) :=
          hb_cone p (hp.trans (min_le_left _ _)) hsec
  · push Not at hsec
    have hp2_le_norm : |p.2| ≤ ‖euclidPt p‖ := by
      simpa using abs_sub_le_euclidPt_dist_snd p (0, 0)
    have hp2_ne : p.2 ≠ 0 := by
      intro h0; rw [h0, abs_zero, mul_zero] at hsec; linarith [abs_nonneg p.1]
    rcases lt_or_gt_of_ne hp2_ne with hy_neg | hy_pos
    · have hny_pos : 0 < -p.2 := neg_pos.mpr hy_neg
      have hny_r : -p.2 ≤ r_low := by
        have : |-p.2| ≤ r := by simpa using hp2_le_norm.trans hp
        rw [abs_of_pos hny_pos] at this
        exact this.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hx_sec : |p.1| ≤ 2 * M * (-p.2) := by
        rw [abs_of_neg hy_neg] at hsec; exact hsec.le
      have hlow := hb_low p.1 (-p.2) hny_pos hny_r hx_sec
      have hZf : zeroLocus2D f_neg = reflY ⁻¹' zeroLocus2D f := rfl
      have hZg : zeroLocus2D g_neg = reflY ⁻¹' zeroLocus2D g := rfl
      have hZh : zeroLocus2D f_neg ∩ zeroLocus2D g_neg =
          reflY ⁻¹' (zeroLocus2D f ∩ zeroLocus2D g) := rfl
      have hrefl_pt : reflY (p.1, -p.2) = p := by cases p; simp [reflY]
      rw [hZh, hZf, hZg, setDist_preimage_reflY, setDist_preimage_reflY,
        setDist_preimage_reflY, hrefl_pt] at hlow
      calc C * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β
          ≤ C_low * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hd_pos
        _ ≤ setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) := hlow
    · have hy_r : p.2 ≤ r_up := by
        have : |p.2| ≤ r := hp2_le_norm.trans hp
        rw [abs_of_pos hy_pos] at this
        exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hx_sec : |p.1| ≤ 2 * M * p.2 := by
        rw [abs_of_pos hy_pos] at hsec; exact hsec.le
      have hup := hb_up p.1 p.2 hy_pos hy_r hx_sec
      have hpt : (p.1, p.2) = p := Prod.mk.eta
      rw [hpt] at hup
      calc C * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β
          ≤ C_up * setDist p (zeroLocus2D f ∩ zeroLocus2D g) ^ β :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hd_pos
        _ ≤ setDist p (zeroLocus2D f) + setDist p (zeroLocus2D g) := hup

end Papers.arxiv_2603_15532
