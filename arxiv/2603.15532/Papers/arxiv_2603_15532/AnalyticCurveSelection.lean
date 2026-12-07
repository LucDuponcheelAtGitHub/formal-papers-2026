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

public import Papers.arxiv_2603_15532.AnalyticCurveAsymptotic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic Curve Selection Formula (Equation (10))

Formalizes Equation (10) (`\label{Eqn10}`, `analyticCurveExps`,
`separationLojasiewiczExp_eq_sSup_analytic_arcs`) of Section 3 (`\label{Section3}`, lines 282–286)
of Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz exponents of real analytic
sets in the real plane* (`arXiv:2603.15532v2`), proved entirely under standard Lean axioms:

* `analyticCurveExps` and `separationLojasiewiczExp_eq_sSup_analytic_arcs`:
  $\mathscr{L}(V_f, V_g) = \sup_\gamma \ell(\gamma)$ over all real analytic curves
  $\gamma : (\mathbb{R}, 0) \to (\mathbb{R}^2, 0)$ not eventually contained in $V_f \cap V_g$
  (attained along $(t, 0)$ when $\mathscr{L} = 1$ and along polynomial realizations of generic
  pair approximations when $\mathscr{L} > 1$).

## Main declarations

* `Papers.«arxiv-2603.15532».analyticCurveExps`
* `Papers.«arxiv-2603.15532».analyticCurveExps_def`
* `Papers.«arxiv-2603.15532».separationLojasiewiczExp_eq_sSup_analytic_arcs`

## Source correspondence

* `Separation_Loj_8.tex`, Section `\label{Section3}`
  (lines 282–286, Equation `\label{Eqn10}`).
-/

public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

private theorem exists_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in 𝓝[>] 0, P t) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, P t := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun t ht ↦ hb ?_ ht.1⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2

/-- The set of separation exponents $\ell(\gamma) \ge 1$ realized along real analytic curves
$\gamma : (\mathbb{R}, 0) \to (\mathbb{R}^2, 0)$ not eventually contained in $V_f \cap V_g$ on
$\mathcal{N}_>(0)$. -/
def analyticCurveExps (f g : ℝ → ℝ → ℝ) : Set ℝ :=
  {ℓ : ℝ | 1 ≤ ℓ ∧
    ∃ γ : ℝ → ℝ × ℝ, AnalyticAt ℝ γ 0 ∧ γ 0 = (0, 0) ∧
      (¬ ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ zeroLocus2D f ∩ zeroLocus2D g) ∧
      ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
        ∀ t ∈ Ioo 0 δ,
          C₁ * setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ ℓ ≤
            setDist (γ t) (zeroLocus2D f) + setDist (γ t) (zeroLocus2D g) ∧
          setDist (γ t) (zeroLocus2D f) + setDist (γ t) (zeroLocus2D g) ≤
            C₂ * setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ ℓ}

theorem analyticCurveExps_def (f g : ℝ → ℝ → ℝ) :
    analyticCurveExps f g =
      {ℓ : ℝ | 1 ≤ ℓ ∧
        ∃ γ : ℝ → ℝ × ℝ, AnalyticAt ℝ γ 0 ∧ γ 0 = (0, 0) ∧
          (¬ ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ zeroLocus2D f ∩ zeroLocus2D g) ∧
          ∃ C₁ C₂ δ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ 0 < δ ∧
            ∀ t ∈ Ioo 0 δ,
              C₁ * setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ ℓ ≤
                setDist (γ t) (zeroLocus2D f) + setDist (γ t) (zeroLocus2D g) ∧
              setDist (γ t) (zeroLocus2D f) + setDist (γ t) (zeroLocus2D g) ≤
                C₂ * setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ ℓ} := by rfl

private theorem fold_max_mem_of_one_lt {S : Finset ℚ} (h : 1 < S.fold max 1 id) :
    S.fold max 1 id ∈ S := by
  induction S using Finset.induction with
  | empty => simp at h
  | @insert x s hx ih =>
    rw [Finset.fold_insert hx] at h ⊢
    dsimp only [id_eq] at h ⊢
    rcases le_or_gt x (s.fold max 1 id) with hle | hgt
    · rw [max_eq_right hle] at h ⊢
      exact Finset.mem_insert_of_mem (ih h)
    · rw [max_eq_left hgt.le]
      exact Finset.mem_insert_self x s

private theorem exists_polynomial_realization_of_puiseux {ψ : PuiseuxSeries}
    (hψ_real : IsRealPuiseux ψ) (hord1 : (1 : WithTop ℚ) ≤ puiseuxOrder ψ)
    (hfin : (ψ : HahnSeries ℚ ℂ).support.Finite) :
    ∃ (N : ℕ) (P : ℝ → ℝ) (φ : ℝ → ℝ) (hφ : Real.IsPuiseuxAtZero φ),
      1 ≤ N ∧ AnalyticAt ℝ P 0 ∧ P 0 = 0 ∧ toPuiseuxOfConv φ hφ = ψ ∧
      ∀ t : ℝ, 0 < t → P t = φ (t ^ N) := by
  let s : Finset ℚ := hfin.toFinset
  have hs_ge1 : ∀ q ∈ s, 1 ≤ q := by
    intro q hq
    have hne : puiseuxCoeff ψ q ≠ 0 := by
      simpa [s, puiseuxCoeff_def, HahnSeries.mem_support] using hfin.mem_toFinset.mp hq
    by_contra hlt; push Not at hlt
    exact hne ((coe_le_puiseuxOrder_iff.mp hord1) q hlt)
  let N : ℕ := ∏ q ∈ s, q.den
  have hN1 : 1 ≤ N := Finset.one_le_prod fun q _ ↦ q.den_pos
  have hk_spec : ∀ q : ℚ, q ∈ s → ∃ k : ℕ, 1 ≤ k ∧ (k : ℚ) = q * (N : ℚ) := by
    intro q hq
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq
    have hm_pos : 0 < m := by
      by_contra hm0; push Not at hm0
      have h0 : m = 0 := Nat.eq_zero_of_le_zero hm0
      exact (Nat.pos_iff_ne_zero.mp hN1) (hm.trans (by rw [h0, mul_zero]))
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one (hs_ge1 q hq)
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    let k : ℕ := (q.num * (m : ℤ)).toNat
    have hk_int : (k : ℤ) = q.num * (m : ℤ) :=
      Int.toNat_of_nonneg (mul_nonneg hnum_pos.le (Nat.cast_nonneg m))
    have hk1 : 1 ≤ k := by have : 0 < q.num * (m : ℤ) := mul_pos hnum_pos (by omega); omega
    refine ⟨k, hk1, ?_⟩
    have hN_q : (N : ℚ) = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hk_q : (k : ℚ) = (q.num : ℚ) * (m : ℚ) := by exact_mod_cast hk_int
    have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := by
      calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by
            conv_lhs => arg 1; rw [← Rat.num_div_den q]
        _ = (q.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')
    rw [hk_q, hN_q, ← mul_assoc, hq_mul]
  choose k_of hk_1 hk_eq using fun q : s ↦ hk_spec q.1 q.2
  let k : ℚ → ℕ := fun q ↦ if h : q ∈ s then k_of ⟨q, h⟩ else 1
  have hk1 : ∀ q ∈ s, 1 ≤ k q := fun q hq ↦ by simp only [k, hq, ↓reduceDIte]; exact hk_1 ⟨q, hq⟩
  have hkq : ∀ q ∈ s, (k q : ℚ) = q * (N : ℚ) := fun q hq ↦ by
    simp only [k, hq, ↓reduceDIte]; exact hk_eq ⟨q, hq⟩
  let P : ℝ → ℝ := fun t ↦ ∑ q ∈ s, (puiseuxCoeff ψ q).re * t ^ k q
  let f_term : ℚ → ℝ → ℝ := fun q y ↦ (puiseuxCoeff ψ q).re * y ^ (q : ℝ)
  have hf_term : ∀ q : ℚ, Real.IsPuiseuxAtZero (f_term q) := fun q ↦
    (Real.isPuiseuxAtZero_const _).mul (isPuiseuxAtZero_rpow_rat q)
  let φ : ℝ → ℝ := fun y ↦ ∑ q ∈ s, f_term q y
  have hφ : Real.IsPuiseuxAtZero φ := Real.IsPuiseuxAtZero.sum s fun q _ ↦ hf_term q
  have hP_an : AnalyticAt ℝ P 0 := by
    have hP_eq : P = ∑ q ∈ s, fun t : ℝ ↦ (puiseuxCoeff ψ q).re * t ^ k q := by
      ext t; simp [P]
    rw [hP_eq]
    exact Finset.analyticAt_sum s fun q _ ↦ analyticAt_const.mul (analyticAt_id.pow (k q))
  have hP0 : P 0 = 0 := Finset.sum_eq_zero fun q hq ↦ by
    rw [zero_pow (Nat.pos_iff_ne_zero.mp (hk1 q hq)), mul_zero]
  have hconv_eq : toPuiseuxOfConv φ hφ = ψ := by
    rw [toPuiseuxOfConv_def, toRealPuiseuxOfConv_sum s hf_term hφ, map_sum]; ext r
    rw [puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, coeff_sum]
    have hterm : ∀ q ∈ s, ((realToComplexPuiseux
        (toRealPuiseuxOfConv (f_term q) (hf_term q)) : PuiseuxSeries) : HahnSeries ℚ ℂ).coeff r =
        if q = r then puiseuxCoeff ψ q else 0 := by
      intro q _; dsimp only [f_term]
      rw [toRealPuiseuxOfConv_mul (Real.isPuiseuxAtZero_const _) (isPuiseuxAtZero_rpow_rat q),
        toRealPuiseuxOfConv_const, toRealPuiseuxOfConv_rpow_rat,
        TauCeti.puiseuxField.algebraMap_mul_single, mul_one, realToComplexPuiseux_single,
        TauCeti.puiseuxField.coe_single, coeff_single]
      by_cases hqr : q = r
      · subst hqr; simp only [↓reduceIte]; exact Complex.ext rfl (by simp [hψ_real q])
      · have hrq : r ≠ q := Ne.symm hqr; simp [hqr, hrq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s r]
    split_ifs with hmem
    · rfl
    · symm; by_contra hne
      exact hmem (hfin.mem_toFinset.mpr ((mem_support (ψ : HahnSeries ℚ ℂ) r).mpr hne))
  refine ⟨N, P, φ, hφ, hN1, hP_an, hP0, hconv_eq, fun t ht ↦ ?_⟩
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  dsimp only [f_term]; congr 1
  rw [← Real.rpow_natCast t N, ← Real.rpow_mul ht.le, ← Real.rpow_natCast t (k q)]
  congr 1
  rw [mul_comm]
  exact_mod_cast hkq q hq

private theorem mem_analyticCurveExps_of_realPairApprox {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ψ : PuiseuxSeries}
    (hψ_mem : ψ ∈ realPairApproxFinset
      (puiseuxRoots (fun x y ↦ f x y * g x y)) (genericSeparationParam f g)) :
    (arcSeparationExp ψ (realPuiseuxRoots f) (realPuiseuxRoots g)
      (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : ℝ) ∈
      analyticCurveExps f g := by
  classical
  obtain ⟨hord1, hreal, hnot_h, _, _, _⟩ := realPairApproxFinset_generic_convergent hf hg hψ_mem
  have hfin : (ψ : HahnSeries ℚ ℂ).support.Finite := by
    rw [realPairApproxFinset_def, Finset.mem_image] at hψ_mem
    obtain ⟨⟨γ₁, γ₂⟩, hmem, rfl⟩ := hψ_mem
    have hne : γ₁ ≠ γ₂ := (Finset.mem_filter.mp hmem).2.1
    obtain ⟨ρ, hρ⟩ := exists_puiseuxOrder_eq_coe (sub_ne_zero.mpr hne)
    have hpair : pairApprox γ₁ γ₂ (genericSeparationParam f g) =
        rhoApprox γ₁ ρ (genericSeparationParam f g) := by simp [pairApprox_def, hρ]
    rw [hpair]
    refine (insert ρ (supportLtFinset γ₁ ρ)).finite_toSet.subset fun q hq ↦ ?_
    rw [mem_support, ← puiseuxCoeff_def, puiseuxCoeff_rhoApprox] at hq
    rw [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, mem_supportLtFinset_iff]
    rcases lt_trichotomy q ρ with hlt | rfl | hgt
    · exact Or.inr ⟨by simpa [hlt] using hq, hlt⟩
    · exact Or.inl rfl
    · simp [hgt.not_gt, hgt.ne'] at hq
  obtain ⟨N, P, φ, hφ, hN1, hP_an, hP0, hconv_eq, hP_eval⟩ :=
    exists_polynomial_realization_of_puiseux hreal hord1 hfin
  have hord1_φ : (1 : WithTop ℚ) ≤ puiseuxOrder (toPuiseuxOfConv φ hφ) := hconv_eq.symm ▸ hord1
  have hnot_h_φ : toPuiseuxOfConv φ hφ ∉
      ((by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) : Finset PuiseuxSeries) :=
    hconv_eq.symm ▸ hnot_h
  obtain ⟨hℓ1, C₁, C₂, δ, hC₁, hC₁₂, hδ, hb⟩ :=
    arc_separation_asymptotic hf hg hf0 hg0 hφ hord1_φ hnot_h_φ
  obtain ⟨dh, hdh⟩ := WithTop.ne_top_iff_exists.mp (orderDist_eq_top_iff_mem.not.mpr hnot_h_φ)
  obtain ⟨B₁, _, δ_h, hB₁, _, hδ_h, hb_h⟩ :=
    lemma_distance_inter_miniRegular hf hg hf0 hg0 hφ hord1_φ hdh.symm
  let γ : ℝ → ℝ × ℝ := fun t ↦ (P t, t ^ N)
  have hγ_an : AnalyticAt ℝ γ 0 := hP_an.prod (analyticAt_id.pow N)
  have hγ0 : γ 0 = (0, 0) := by simp [γ, hP0, zero_pow (Nat.pos_iff_ne_zero.mp hN1)]
  have ht_pow_mem : ∀ {r : ℝ} (hr : 0 < r) {t : ℝ}, t ∈ Ioo 0 (min r 1) → t ^ N ∈ Ioo 0 r := by
    intro r hr t ht
    refine ⟨pow_pos ht.1 N, ?_⟩
    have ht1 : t ≤ 1 := (ht.2.trans_le (min_le_right _ _)).le
    have hpow_le : t ^ N ≤ t ^ 1 := pow_le_pow_of_le_one ht.1.le ht1 hN1
    rw [pow_one] at hpow_le
    exact hpow_le.trans_lt (ht.2.trans_le (min_le_left _ _))
  have hnot_in : ¬ ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ zeroLocus2D f ∩ zeroLocus2D g := by
    intro hev
    obtain ⟨δ', hδ', hmem_on⟩ := exists_Ioo_of_eventually_nhdsGT hev
    let t₀ : ℝ := min (min δ' δ_h) 1 / 2
    have ht₀_pos : 0 < t₀ := half_pos (lt_min (lt_min hδ' hδ_h) zero_lt_one)
    have ht₀_δ' : t₀ ∈ Ioo 0 δ' :=
      ⟨ht₀_pos, (half_lt_self (lt_min (lt_min hδ' hδ_h) zero_lt_one)).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))⟩
    have ht₀_pow : t₀ ^ N ∈ Ioo 0 δ_h :=
      ht_pow_mem hδ_h ⟨ht₀_pos, (half_lt_self (lt_min (lt_min hδ' hδ_h) zero_lt_one)).trans_le
        (min_le_min (min_le_right _ _) le_rfl)⟩
    have hgt0 : 0 < setDist (γ t₀) (zeroLocus2D f ∩ zeroLocus2D g) := by
      have hγ_eq : γ t₀ = (φ (t₀ ^ N), t₀ ^ N) := by simp [γ, hP_eval t₀ ht₀_pos]
      rw [hγ_eq]
      exact lt_of_lt_of_le (mul_pos hB₁ (Real.rpow_pos_of_pos ht₀_pow.1 _)) (hb_h _ ht₀_pow).1
    exact hgt0.ne' (setDist_eq_zero_of_mem (hmem_on t₀ ht₀_δ'))
  rw [← hconv_eq]
  refine ⟨by exact_mod_cast hℓ1, γ, hγ_an, hγ0, hnot_in, C₁, C₂, min δ 1, hC₁, hC₁₂,
    lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
  have hγ_eq : γ t = (φ (t ^ N), t ^ N) := by simp [γ, hP_eval t ht.1]
  rw [hγ_eq]
  exact hb (t ^ N) (ht_pow_mem hδ ht)

private theorem dist_euclidPt_refl (p q : ℝ × ℝ) :
    dist (euclidPt (p.1, -p.2)) (euclidPt (q.1, -q.2)) = dist (euclidPt p) (euclidPt q) := by
  rw [euclidPt_dist, euclidPt_dist]; congr 1; ring

private theorem setDist_reflY_eq (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) :
    setDist (p.1, -p.2) ((fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' X) = setDist p X := by
  let σ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, -q.2)
  have hinv : ∀ q : ℝ × ℝ, σ (σ q) = q := fun q ↦ by simp [σ]
  by_cases hX : X.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hX
    have hpre : (σ ⁻¹' X).Nonempty := ⟨σ q₀, by simpa [hinv] using hq₀⟩
    apply le_antisymm
    · refine le_setDist_of_forall_mem ⟨q₀, hq₀⟩ fun q hq ↦ ?_
      calc setDist (σ p) (σ ⁻¹' X) ≤ dist (euclidPt (σ p)) (euclidPt (σ q)) :=
            setDist_le_dist_of_mem (by simpa [hinv] using hq)
        _ = dist (euclidPt p) (euclidPt q) := dist_euclidPt_refl p q
    · refine le_setDist_of_forall_mem hpre fun q hq ↦ ?_
      calc setDist p X ≤ dist (euclidPt p) (euclidPt (σ q)) := setDist_le_dist_of_mem hq
        _ = dist (euclidPt (σ p)) (euclidPt q) := by
            conv_rhs => rw [← hinv q]
            exact (dist_euclidPt_refl p (σ q)).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hX; subst hX; simp

private theorem zeroLocus2D_reflectY (f : ℝ → ℝ → ℝ) :
    zeroLocus2D (reflectY f) = (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' zeroLocus2D f := by
  ext ⟨x, y⟩
  change reflectY f x y = 0 ↔ f x (-y) = 0
  rw [reflectY_apply]

private theorem mem_analyticCurveExps_of_reflectY {f g : ℝ → ℝ → ℝ} {ℓ : ℝ}
    (h : ℓ ∈ analyticCurveExps (reflectY f) (reflectY g)) :
    ℓ ∈ analyticCurveExps f g := by
  rw [analyticCurveExps_def] at h ⊢
  obtain ⟨h1, γ, hγ, hγ0, hnot, C₁, C₂, δ, hC₁, hC₁₂, hδ, hb⟩ := h
  let γ' : ℝ → ℝ × ℝ := fun t ↦ ((γ t).1, -(γ t).2)
  have hx : AnalyticAt ℝ (fun t ↦ (γ t).1) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (γ 0) |>.comp hγ
  have hy : AnalyticAt ℝ (fun t ↦ (γ t).2) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (γ 0) |>.comp hγ
  have hγ' : AnalyticAt ℝ γ' 0 := hx.prod hy.neg
  have hγ'0 : γ' 0 = (0, 0) := by simp [γ', hγ0]
  have hZf := zeroLocus2D_reflectY f
  have hZg := zeroLocus2D_reflectY g
  have hZfg : zeroLocus2D (reflectY f) ∩ zeroLocus2D (reflectY g) =
      (fun q : ℝ × ℝ ↦ (q.1, -q.2)) ⁻¹' (zeroLocus2D f ∩ zeroLocus2D g) := by
    rw [hZf, hZg]; rfl
  have hnot' : ¬ ∀ᶠ t : ℝ in 𝓝[>] 0, γ' t ∈ zeroLocus2D f ∩ zeroLocus2D g := by
    intro hev
    apply hnot
    exact hev.mono fun t ht ↦ by rw [hZfg]; exact ht
  refine ⟨h1, γ', hγ', hγ'0, hnot', C₁, C₂, δ, hC₁, hC₁₂, hδ, fun t ht ↦ ?_⟩
  have hbt := hb t ht
  have hpt : ((γ' t).1, -(γ' t).2) = γ t := by simp [γ']
  rwa [hZfg, hZf, hZg, ← hpt, setDist_reflY_eq (γ' t), setDist_reflY_eq (γ' t),
    setDist_reflY_eq (γ' t)] at hbt

/-- **Equation (10) (`\label{Eqn10}`, lines 283–286)** over real analytic curves:
the separation Łojasiewicz exponent $\mathscr{L}(V_f, V_g)$ equals the supremum of $\ell(\gamma)$
over all real analytic curves $\gamma : (\mathbb{R}, 0) \to (\mathbb{R}^2, 0)$ not eventually
contained in $V_f \cap V_g$. -/
theorem separationLojasiewiczExp_eq_sSup_analytic_arcs {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) :
    (analyticCurveExps f g).Nonempty ∧
      BddAbove (analyticCurveExps f g) ∧
      separationLojasiewiczExp (zeroLocus2D f) (zeroLocus2D g) = sSup (analyticCurveExps f g) := by
  classical
  let L : ℚ := max (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g)
  have hL1 : 1 ≤ L := (one_le_separationLojasiewiczPlus f g).trans (le_max_left _ _)
  have h_one_mem : (1 : ℝ) ∈ analyticCurveExps f g := by
    obtain ⟨_, δ_box, _, hδ_box, _, _, _, _, _, _, hslice⟩ :=
      exists_miniRegular_weierstrass_box hf hf0
    obtain ⟨M, C_cone, r_cone, _, hC_cone, hC_cone_le, hr_cone, hcone⟩ :=
      exists_exterior_cone_asymptotic hf hf0 hg0
    let γ : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
    have hγ_an : AnalyticAt ℝ γ 0 := analyticAt_id.prod analyticAt_const
    have hγ0 : γ 0 = (0, 0) := rfl
    have hnot_in : ¬ ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ zeroLocus2D f ∩ zeroLocus2D g := by
      intro hev
      obtain ⟨δ', hδ', hmem_on⟩ := exists_Ioo_of_eventually_nhdsGT hev
      let t₀ : ℝ := min δ' δ_box / 2
      have ht₀_pos : 0 < t₀ := half_pos (lt_min hδ' hδ_box)
      have ht₀_δ' : t₀ ∈ Ioo 0 δ' :=
        ⟨ht₀_pos, (half_lt_self (lt_min hδ' hδ_box)).trans_le (min_le_left _ _)⟩
      have ht₀_box : |t₀| < δ_box := by
        rw [abs_of_pos ht₀_pos]
        exact (half_lt_self (lt_min hδ' hδ_box)).trans_le (min_le_right _ _)
      have hf_eq0 : f t₀ 0 = 0 := (hmem_on t₀ ht₀_δ').1
      exact ht₀_pos.ne' ((hslice t₀ ht₀_box).mp hf_eq0)
    refine ⟨le_rfl, γ, hγ_an, hγ0, hnot_in, C_cone, 2, r_cone, hC_cone, hC_cone_le, hr_cone,
      fun t ht ↦ ?_⟩
    refine hcone (t, 0) ?_ ?_
    · have hsq : ‖euclidPt (t, 0)‖ ^ 2 = t ^ 2 := by simpa using euclidPt_norm_sq (t, 0)
      have hnorm : ‖euclidPt (t, 0)‖ = t := calc
        ‖euclidPt (t, 0)‖ = Real.sqrt (‖euclidPt (t, 0)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (t ^ 2) := by rw [hsq]
        _ = t := Real.sqrt_sq ht.1.le
      rw [hnorm]; exact ht.2.le
    · simp [abs_nonneg t]
  have hne : (analyticCurveExps f g).Nonempty := ⟨1, h_one_mem⟩
  have hle_L : ∀ ℓ' ∈ analyticCurveExps f g, ℓ' ≤ (L : ℝ) := by
    intro ℓ' hℓ'
    rw [analyticCurveExps_def] at hℓ'
    obtain ⟨_, γ, hγ, hγ0, hnot_in, C₁, C₂, δ, hC₁, hC₁₂, hδ, hb⟩ := hℓ'
    have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
    have hsep_L : HasSeparationLojasiewiczBound (zeroLocus2D f) (zeroLocus2D g) (L : ℝ) :=
      (hasSeparationLojasiewiczBound_iff_max hf hg hf0 hg0 (L : ℝ)).mpr le_rfl
    obtain ⟨_, C_L, hC_L, r_L, hr_L, hbound_L⟩ := hsep_L
    by_contra hlt_L
    push Not at hlt_L
    let F : ℝ → ℝ := fun t ↦ f (γ t).1 (γ t).2
    let G : ℝ → ℝ := fun t ↦ g (γ t).1 (γ t).2
    have hF_an : AnalyticAt ℝ F 0 := hf.1.comp_of_eq hγ hγ0
    have hG_an : AnalyticAt ℝ G 0 := hg.1.comp_of_eq hγ hγ0
    have hfg_ne_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, F t ≠ 0 ∨ G t ≠ 0 := by
      have hnot_ev0 : ∀ {H : ℝ → ℝ}, AnalyticAt ℝ H 0 → (¬ ∀ᶠ t : ℝ in 𝓝[>] 0, H t = 0) →
          ∀ᶠ t : ℝ in 𝓝[>] 0, H t ≠ 0 := by
        intro H hH hnotH
        have hnot_nhd : ¬ ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), H t = 0 := fun hev ↦
          hnotH (eventually_nhdsWithin_of_eventually_nhds hev)
        have hne_punc : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), H t ≠ 0 :=
          hH.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_nhd
        exact hne_punc.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      by_cases hF0 : ∀ᶠ t : ℝ in 𝓝[>] 0, F t = 0
      · have hG0 : ¬ ∀ᶠ t : ℝ in 𝓝[>] 0, G t = 0 := fun hG0 ↦
          hnot_in (Filter.Eventually.and hF0 hG0)
        exact (hnot_ev0 hG_an hG0).mono fun _ ↦ Or.inr
      · exact (hnot_ev0 hF_an hF0).mono fun _ ↦ Or.inl
    have hf_cont_ev : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ContinuousAt (Function.uncurry f) z :=
      hf.1.eventually_analyticAt.mono fun _ hz ↦ hz.continuousAt
    have hg_cont_ev : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ContinuousAt (Function.uncurry g) z :=
      hg.1.eventually_analyticAt.mono fun _ hz ↦ hz.continuousAt
    have hev_γ : ∀ᶠ z : ℝ × ℝ in 𝓝 (γ 0),
        ContinuousAt (Function.uncurry f) z ∧ ContinuousAt (Function.uncurry g) z :=
      hγ0 ▸ (hf_cont_ev.and hg_cont_ev)
    have hcont_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ContinuousAt (Function.uncurry f) (γ t) ∧ ContinuousAt (Function.uncurry g) (γ t) :=
      eventually_nhdsWithin_of_eventually_nhds (hγ.continuousAt.tendsto.eventually hev_γ)
    have hd_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) := by
      filter_upwards [hfg_ne_ev, hcont_ev] with t hne ⟨hcf, hcg⟩
      rcases hne with hFt | hGt
      · obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hcf.eventually_ne hFt)
        refine lt_of_lt_of_le hη (le_setDist_of_forall_mem
          ⟨(0, 0), show (0, 0) ∈ zeroLocus2D f ∩ zeroLocus2D g from ⟨hf0, hg0⟩⟩ fun q hq ↦ ?_)
        by_contra hlt_η; push Not at hlt_η
        have hq_dist : dist q (γ t) < η := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨(abs_sub_le_euclidPt_dist_fst q (γ t)).trans_lt (dist_comm (euclidPt (γ t)) _ ▸
            hlt_η), (abs_sub_le_euclidPt_dist_snd q (γ t)).trans_lt
            (dist_comm (euclidPt (γ t)) _ ▸ hlt_η)⟩
        exact hball hq_dist hq.1
      · obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hcg.eventually_ne hGt)
        refine lt_of_lt_of_le hη (le_setDist_of_forall_mem
          ⟨(0, 0), show (0, 0) ∈ zeroLocus2D f ∩ zeroLocus2D g from ⟨hf0, hg0⟩⟩ fun q hq ↦ ?_)
        by_contra hlt_η; push Not at hlt_η
        have hq_dist : dist q (γ t) < η := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨(abs_sub_le_euclidPt_dist_fst q (γ t)).trans_lt (dist_comm (euclidPt (γ t)) _ ▸
            hlt_η), (abs_sub_le_euclidPt_dist_snd q (γ t)).trans_lt
            (dist_comm (euclidPt (γ t)) _ ▸ hlt_η)⟩
        exact hball hq_dist hq.2
    have hnorm_tend : Tendsto (fun t : ℝ ↦ ‖euclidPt (γ t)‖) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun t ↦ ‖euclidPt (γ t)‖) 0 := by
        have hcomp : ContinuousAt (fun t ↦ Real.sqrt ((γ t).1 ^ 2 + (γ t).2 ^ 2)) 0 :=
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (γ 0) |>.comp hγ).continuousAt.pow 2 |>.add
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (γ 0) |>.comp hγ).continuousAt.pow
              2)).sqrt
        refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
        have hdist := euclidPt_dist (γ t) (0, 0)
        simp only [dist_eq_norm, euclidPt_zero, sub_zero] at hdist
        exact hdist.symm
      have h0 : ‖euclidPt (γ 0)‖ = 0 := by rw [hγ0]; simp
      exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    have hd_tend : Tendsto (fun t : ℝ ↦ setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend
        (fun t ↦ setDist_nonneg _ _) (fun t ↦ ?_)
      simpa using setDist_le_dist_of_mem (p := γ t)
        (show (0, 0) ∈ zeroLocus2D f ∩ zeroLocus2D g from ⟨hf0, hg0⟩)
    let diff : ℝ := ℓ' - (L : ℝ)
    have hdiff_pos : 0 < diff := sub_pos.mpr hlt_L
    have hdiff_tend : Tendsto (fun t : ℝ ↦ setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ diff)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun d : ℝ ↦ d ^ diff) 0 :=
        continuousAt_id.rpow_const (Or.inr hdiff_pos.le)
      have hc_comp :
          Tendsto (fun t ↦ setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ diff)
            (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ diff)) := hc.tendsto.comp hd_tend
      simpa [Real.zero_rpow hdiff_pos.ne'] using hc_comp
    have hr_L_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖euclidPt (γ t)‖ ≤ r_L :=
      (hnorm_tend.eventually (Iio_mem_nhds hr_L)).mono fun _ ht ↦ ht.le
    have hsmall_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g) ^ diff < C_L / C₂ :=
      hdiff_tend.eventually (Iio_mem_nhds (div_pos hC_L hC₂))
    obtain ⟨t, ht_d_pos, ht_r, ht_small, ht_Ioo⟩ :=
      (hd_pos_ev.and (hr_L_ev.and (hsmall_ev.and (Ioo_mem_nhdsGT hδ)))).exists
    set d := setDist (γ t) (zeroLocus2D f ∩ zeroLocus2D g)
    have h_lo := hbound_L (γ t) ht_r
    have h_hi := (hb t ht_Ioo).2
    have h_cmp : C_L * d ^ (L : ℝ) ≤ C₂ * d ^ ℓ' := h_lo.trans h_hi
    have h_split : d ^ ℓ' = d ^ (L : ℝ) * d ^ diff := by
      rw [← Real.rpow_add ht_d_pos, show (L : ℝ) + diff = ℓ' by dsimp only [diff]; ring]
    rw [h_split] at h_cmp
    have hpowL_pos : 0 < d ^ (L : ℝ) := Real.rpow_pos_of_pos ht_d_pos _
    have h_div : C_L ≤ C₂ * d ^ diff := by
      nlinarith [mul_le_mul_of_nonneg_right h_cmp (inv_pos.mpr hpowL_pos).le,
        mul_inv_cancel₀ hpowL_pos.ne']
    have h_lt : C₂ * d ^ diff < C_L := (lt_div_iff₀' hC₂).mp ht_small
    linarith
  have hbdd : BddAbove (analyticCurveExps f g) := ⟨(L : ℝ), hle_L⟩
  have hL_mem : (L : ℝ) ∈ analyticCurveExps f g := by
    by_cases hL_eq_1 : L = 1
    · rw [hL_eq_1, Rat.cast_one]; exact h_one_mem
    · have hL_gt_1 : 1 < L := lt_of_le_of_ne hL1 (Ne.symm hL_eq_1)
      rcases max_choice (separationLojasiewiczPlus f g) (separationLojasiewiczMinus f g) with
        hplus | hminus
      · have hplus_gt : 1 < separationLojasiewiczPlus f g := by
          dsimp only [L] at hL_gt_1; rwa [hplus] at hL_gt_1
        rw [separationLojasiewiczPlus_def, separationExpPlus_def] at hplus_gt
        obtain ⟨ψ, hψ_mem, hψ_eq⟩ :=
          Finset.mem_image.mp (fold_max_mem_of_one_lt hplus_gt)
        have hL_eq_ψ : L = arcSeparationExp ψ (realPuiseuxRoots f) (realPuiseuxRoots g)
            (by classical exact realPuiseuxRoots f ∩ realPuiseuxRoots g) := by
          dsimp only [L]; rw [hplus, separationLojasiewiczPlus_def, separationExpPlus_def, hψ_eq]
        rw [hL_eq_ψ]
        exact mem_analyticCurveExps_of_realPairApprox hf hg hf0 hg0 hψ_mem
      · have hminus_gt : 1 < separationLojasiewiczMinus f g := by
          dsimp only [L] at hL_gt_1; rwa [hminus] at hL_gt_1
        rw [separationLojasiewiczMinus_def, separationLojasiewiczPlus_def,
          separationExpPlus_def] at hminus_gt
        obtain ⟨ψ, hψ_mem, hψ_eq⟩ :=
          Finset.mem_image.mp (fold_max_mem_of_one_lt hminus_gt)
        have hL_eq_ψ : L = arcSeparationExp ψ (realPuiseuxRoots (reflectY f))
            (realPuiseuxRoots (reflectY g))
            (by classical exact realPuiseuxRoots (reflectY f) ∩ realPuiseuxRoots (reflectY g)) := by
          dsimp only [L]
          rw [hminus, separationLojasiewiczMinus_def, separationLojasiewiczPlus_def,
            separationExpPlus_def, hψ_eq]
        rw [hL_eq_ψ]
        exact mem_analyticCurveExps_of_reflectY
          (mem_analyticCurveExps_of_realPairApprox hf.reflectY hg.reflectY
            (by simp [hf0]) (by simp [hg0]) hψ_mem)
  have hsup_eq : sSup (analyticCurveExps f g) = (L : ℝ) :=
    le_antisymm (csSup_le hne hle_L) (le_csSup hbdd hL_mem)
  rw [separation_theorem hf hg hf0 hg0, ← Rat.cast_max]
  exact ⟨hne, hbdd, hsup_eq.symm⟩

end Papers.arxiv_2603_15532
