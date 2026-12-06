module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12558.WienerGelfand

/-!
# Auxiliary Bounds for Gelfand Numbers Between Weighted Wiener Spaces (`θ < η ≤ 2`)

Provides layer-counting upper bounds, geometric-polynomial series sums, the truncation level
`K(n)`, the `θ ≤ 1` middle-block estimate (via FPRU), and the lower bound for
`thm:gel_th<eta<2`.
-/

noncomputable section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

theorem summable_geom_mul_rpow_sub {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (_hK : 0 ≤ K) :
    Summable (fun n : ℕ ↦ ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K) := by
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_of_nonneg hρ0.le] using hρ1
  have hsg := ((summable_pow_mul_geometric_of_norm_lt_one ⌈K⌉₊ hnorm).comp_injective
    Nat.succ_injective).mul_right ρ⁻¹
  refine hsg.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hpow_le : ((n + 1 : ℕ) : ℝ) ^ K ≤ ((n + 1 : ℕ) : ℝ) ^ ⌈K⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil K)
  calc ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K ≤ ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ ⌈K⌉₊ :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) ^ ⌈K⌉₊ * ρ ^ (n + 1) * ρ⁻¹ := by
        rw [pow_succ]; field_simp [hρ0.ne']

theorem finset_sum_inv_sq_le_two (K : ℕ) :
    ∑ u ∈ Finset.Icc 1 K, ((u : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hstep : ∀ m : ℕ, 1 ≤ m →
        ∑ u ∈ Finset.Icc 1 m, ((u : ℝ) ^ 2)⁻¹ ≤ 2 - (m : ℝ)⁻¹ := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ihk =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
        have hbound : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          have h1 : (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ = ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
            field_simp; ring
          rw [h1, inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    exact (hstep K hK).trans (by linarith [show (0 : ℝ) ≤ (K : ℝ)⁻¹ by positivity])

theorem layerCard_upper_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
      (layerCard d j : ℝ) ≤ C * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
  obtain ⟨_c₁, C, _hc₁, hC, h⟩ := layerCard_asymp d hd
  refine ⟨C, hC, fun j hj ↦ ?_⟩
  simpa [Real.rpow_natCast, mul_assoc] using (h j hj).2

theorem two_rpow_invLayerIndex_mul_rpow (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_l : ℝ, 0 < C_l ∧ ∃ n_l : ℕ, ∀ n : ℕ, n_l ≤ n →
      (2 : ℝ) ^ (invLayerIndex d n) * (invLayerIndex d n : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤
        C_l * (2 : ℝ) ^ n := by
  have h1 := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd (-1))).1
  obtain ⟨C₁, hC₁, n₁, hn₁⟩ := (asympLe_iff _ _).mp h1
  have h2 := ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd ((d - 1 : ℕ) : ℝ))).1
  obtain ⟨C₂, hC₂, n₂, hn₂⟩ := (asympLe_iff _ _).mp h2
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max (max n₁ n₂) 2, fun n hn ↦ ?_⟩
  have hA : (2 : ℝ) ^ (invLayerIndex d n) ≤
      C₁ * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) := by
    have := hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    simpa [← Real.rpow_natCast] using this
  have hB : (invLayerIndex d n : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ C₂ * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) :=
    hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (le_trans (le_max_right _ _) hn)
  calc (2 : ℝ) ^ (invLayerIndex d n) * (invLayerIndex d n : ℝ) ^ ((d - 1 : ℕ) : ℝ)
      ≤ (C₁ * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)))) *
          (C₂ * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = (C₁ * C₂) * (2 : ℝ) ^ n *
          ((n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = (C₁ * C₂) * (2 : ℝ) ^ n := by
        rw [← Real.rpow_add hnpos, neg_add_cancel, Real.rpow_zero, mul_one]

theorem sum_Icc_eq_sum_range_add (L K : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (L + 1) K, f j = ∑ u ∈ Finset.range (K - L), f (L + 1 + u) := by
  refine Finset.sum_bij (fun j _ ↦ j - (L + 1)) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
  · intro u hu
    rw [Finset.mem_range] at hu
    exact ⟨L + 1 + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega

theorem sum_geom_mul_rpow_Icc {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {γ μ : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (L K : ℕ) (hL : 1 ≤ L) :
    ∑ j ∈ Finset.Icc (L + 1) K, ((j - L : ℕ) : ℝ) ^ γ * ρ ^ (j : ℝ) * (j : ℝ) ^ μ ≤
      (ρ * (2 : ℝ) ^ μ * max (∑' u : ℕ, ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ (γ + μ)) 1) *
        (ρ ^ (L : ℝ) * (L : ℝ) ^ μ) := by
  let S_inf : ℝ := ∑' u : ℕ, ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ (γ + μ)
  have hsumm := summable_geom_mul_rpow_sub hρ0 hρ1 (add_nonneg hγ hμ)
  rw [sum_Icc_eq_sum_range_add]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hterm : ∀ u ∈ Finset.range (K - L),
      ((L + 1 + u - L : ℕ) : ℝ) ^ γ * ρ ^ ((L + 1 + u : ℕ) : ℝ) *
        ((L + 1 + u : ℕ) : ℝ) ^ μ ≤
      (ρ * (2 : ℝ) ^ μ * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ)) *
        (ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ (γ + μ)) := by
    intro u _
    have heq_sub : L + 1 + u - L = u + 1 := by omega
    have hrpow : ρ ^ ((L + 1 + u : ℕ) : ℝ) = ρ ^ (L : ℝ) * ρ * ρ ^ u := by
      have hcast : ((L + 1 + u : ℕ) : ℝ) = (L : ℝ) + 1 + (u : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_add hρ0, Real.rpow_add hρ0, Real.rpow_one]
      congr 1; rw [Real.rpow_natCast]
    have hprod : L + 1 + u ≤ 2 * L * (u + 1) := by
      have h1 : L + 1 + u ≤ (L + 1) * (u + 1) := by nlinarith
      have h2 : L + 1 ≤ 2 * L := by omega
      exact h1.trans (Nat.mul_le_mul_right (u + 1) h2)
    have hrpow_j : ((L + 1 + u : ℕ) : ℝ) ^ μ ≤
        (2 : ℝ) ^ μ * (L : ℝ) ^ μ * ((u + 1 : ℕ) : ℝ) ^ μ := by
      have hpr : ((L + 1 + u : ℕ) : ℝ) ≤ (2 * (L : ℝ)) * ((u + 1 : ℕ) : ℝ) := by
        exact_mod_cast hprod
      calc ((L + 1 + u : ℕ) : ℝ) ^ μ
          ≤ ((2 * (L : ℝ)) * ((u + 1 : ℕ) : ℝ)) ^ μ :=
            Real.rpow_le_rpow (by positivity) hpr hμ
        _ = (2 : ℝ) ^ μ * (L : ℝ) ^ μ * ((u + 1 : ℕ) : ℝ) ^ μ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hLpos.le]
    rw [heq_sub, hrpow]
    calc ((u + 1 : ℕ) : ℝ) ^ γ * (ρ ^ (L : ℝ) * ρ * ρ ^ u) * ((L + 1 + u : ℕ) : ℝ) ^ μ
        ≤ ((u + 1 : ℕ) : ℝ) ^ γ * (ρ ^ (L : ℝ) * ρ * ρ ^ u) *
            ((2 : ℝ) ^ μ * (L : ℝ) ^ μ * ((u + 1 : ℕ) : ℝ) ^ μ) := by gcongr
      _ = (ρ * (2 : ℝ) ^ μ * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ)) *
            (ρ ^ u * (((u + 1 : ℕ) : ℝ) ^ γ * ((u + 1 : ℕ) : ℝ) ^ μ)) := by ring
      _ = (ρ * (2 : ℝ) ^ μ * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ)) *
            (ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ (γ + μ)) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((u + 1 : ℕ) : ℝ))]
  calc ∑ u ∈ Finset.range (K - L),
        ((L + 1 + u - L : ℕ) : ℝ) ^ γ * ρ ^ ((L + 1 + u : ℕ) : ℝ) *
          ((L + 1 + u : ℕ) : ℝ) ^ μ
      ≤ ∑ u ∈ Finset.range (K - L),
          (ρ * (2 : ℝ) ^ μ * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ)) *
            (ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ (γ + μ)) := Finset.sum_le_sum hterm
    _ = (ρ * (2 : ℝ) ^ μ * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ)) *
          ∑ u ∈ Finset.range (K - L), ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ (γ + μ) := by
          rw [← Finset.mul_sum]
    _ ≤ (ρ * (2 : ℝ) ^ μ * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ)) * S_inf := by
          gcongr
          exact hsumm.sum_le_tsum _ fun _ _ ↦ by positivity
    _ ≤ (ρ * (2 : ℝ) ^ μ * max S_inf 1) * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ) := by
          have h1 : S_inf ≤ max S_inf 1 := le_max_left _ _
          nlinarith [show 0 ≤ ρ * (2 : ℝ) ^ μ * (ρ ^ (L : ℝ) * (L : ℝ) ^ μ) by positivity]

theorem sum_geom_neg_rpow_Icc {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {γ ν : ℝ} (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (L K : ℕ) (hL : 1 ≤ L) :
    ∑ j ∈ Finset.Icc (L + 1) K, ((j - L : ℕ) : ℝ) ^ γ * ρ ^ (j : ℝ) * (j : ℝ) ^ (-ν) ≤
      (ρ * max (∑' u : ℕ, ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ γ) 1) *
        (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν)) := by
  let S_inf : ℝ := ∑' u : ℕ, ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ γ
  have hsumm := summable_geom_mul_rpow_sub hρ0 hρ1 hγ
  rw [sum_Icc_eq_sum_range_add]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hterm : ∀ u ∈ Finset.range (K - L),
      ((L + 1 + u - L : ℕ) : ℝ) ^ γ * ρ ^ ((L + 1 + u : ℕ) : ℝ) *
        ((L + 1 + u : ℕ) : ℝ) ^ (-ν) ≤
      (ρ * (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν))) * (ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ γ) := by
    intro u _
    have heq_sub : L + 1 + u - L = u + 1 := by omega
    have hrpow : ρ ^ ((L + 1 + u : ℕ) : ℝ) = ρ ^ (L : ℝ) * ρ * ρ ^ u := by
      have hcast : ((L + 1 + u : ℕ) : ℝ) = (L : ℝ) + 1 + (u : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_add hρ0, Real.rpow_add hρ0, Real.rpow_one]
      congr 1; rw [Real.rpow_natCast]
    have hL_le : (L : ℝ) ≤ ((L + 1 + u : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ L + 1 + u)
    have hneg : ((L + 1 + u : ℕ) : ℝ) ^ (-ν) ≤ (L : ℝ) ^ (-ν) :=
      Real.rpow_le_rpow_of_nonpos hLpos hL_le (neg_nonpos.mpr hν)
    rw [heq_sub, hrpow]
    calc ((u + 1 : ℕ) : ℝ) ^ γ * (ρ ^ (L : ℝ) * ρ * ρ ^ u) * ((L + 1 + u : ℕ) : ℝ) ^ (-ν)
        ≤ ((u + 1 : ℕ) : ℝ) ^ γ * (ρ ^ (L : ℝ) * ρ * ρ ^ u) * (L : ℝ) ^ (-ν) := by gcongr
      _ = (ρ * (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν))) * (ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ γ) := by ring
  calc ∑ u ∈ Finset.range (K - L),
        ((L + 1 + u - L : ℕ) : ℝ) ^ γ * ρ ^ ((L + 1 + u : ℕ) : ℝ) *
          ((L + 1 + u : ℕ) : ℝ) ^ (-ν)
      ≤ ∑ u ∈ Finset.range (K - L),
          (ρ * (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν))) * (ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ γ) :=
        Finset.sum_le_sum hterm
    _ = (ρ * (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν))) *
          ∑ u ∈ Finset.range (K - L), ρ ^ u * ((u + 1 : ℕ) : ℝ) ^ γ := by
          rw [← Finset.mul_sum]
    _ ≤ (ρ * (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν))) * S_inf := by
          gcongr
          exact hsumm.sum_le_tsum _ fun _ _ ↦ by positivity
    _ ≤ (ρ * max S_inf 1) * (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν)) := by
          have h1 : S_inf ≤ max S_inf 1 := le_max_left _ _
          nlinarith [show 0 ≤ ρ * (ρ ^ (L : ℝ) * (L : ℝ) ^ (-ν)) by positivity]

theorem log_le_linear_mul {A B : ℝ} (_hA : 0 < A) (_hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.log A + B * x ≤ C * x := by
  refine ⟨max 1 (max 0 (Real.log A) + B), by positivity, fun x hx ↦ ?_⟩
  have h1 : Real.log A ≤ max 0 (Real.log A) * x := by
    calc Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
      _ ≤ max 0 (Real.log A) * x := le_mul_of_one_le_right (le_max_left _ _) hx
  calc Real.log A + B * x ≤ max 0 (Real.log A) * x + B * x := by linarith
    _ = (max 0 (Real.log A) + B) * x := by ring
    _ ≤ max 1 (max 0 (Real.log A) + B) * x := by gcongr; exact le_max_right _ _

theorem logb2_le_const_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ (2 / Real.log 2) * Real.sqrt x := by
  have hx_pos : 0 < x := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln_le : Real.log x ≤ 2 * Real.sqrt x := by
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx_pos.le).symm
    have h1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [hsq, Real.log_pow]
      norm_num
    linarith
  rw [Real.logb, div_eq_mul_inv]
  calc Real.log x * (Real.log 2)⁻¹
      ≤ (2 * Real.sqrt x) * (Real.log 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hln_le (inv_nonneg.mpr hlog2_pos.le)
    _ = (2 / Real.log 2) * Real.sqrt x := by ring

theorem finset_sum_ofReal_rpow_le {ι : Type*} (S : Finset ι) {p : ℝ} (hp : 0 < p)
    (f : ι → ℝ≥0∞) (g : ι → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hf : ∀ i ∈ S, f i ≤ ENNReal.ofReal (g i)) :
    ∑ i ∈ S, f i ^ p ≤ ENNReal.ofReal (∑ i ∈ S, g i ^ p) := by
  calc ∑ i ∈ S, f i ^ p
      ≤ ∑ i ∈ S, (ENNReal.ofReal (g i)) ^ p :=
        Finset.sum_le_sum fun i hi ↦ ENNReal.rpow_le_rpow (hf i hi) hp.le
    _ = ∑ i ∈ S, ENNReal.ofReal (g i ^ p) :=
        Finset.sum_congr rfl fun i hi ↦
          ENNReal.ofReal_rpow_of_nonneg (hg i hi) hp.le
    _ = ENNReal.ofReal (∑ i ∈ S, g i ^ p) :=
        (ENNReal.ofReal_sum_of_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi) p).symm

theorem K_fn_bounds (d : ℕ) (hd : 1 ≤ d) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (nt : ℕ) :
    ∃ n_k : ℕ, ∀ n : ℕ, n_k ≤ n →
      let K := Nat.ceil ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
      1 ≤ invLayerIndex d n ∧
      invLayerIndex d n + 1 ≤ K ∧
      nt ≤ K ∧
      (K : ℝ) ≤ (2 : ℝ) ^ n ∧
      (n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ≤ (K : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
  have hdr : 0 < δ / r := div_pos hδ hr
  let C_log2 : ℝ := 2 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_log2_pos : 0 < C_log2 := by positivity
  let M₁ : ℕ := max 4 (max (Nat.ceil (2 + δ / r))
    (Nat.ceil ((C_log2 * ((d - 1 : ℕ) : ℝ) + (nt : ℝ) + 2) / (δ / r))))
  refine ⟨max n₀ (M₁ * M₁ + 16), fun n hn ↦ ?_⟩
  have hn₀' : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M₁ * M₁ + 16 ≤ n := le_trans (le_max_right _ _) hn
  have hL1 : 1 ≤ invLayerIndex d n := (hn₀ n hn₀').1
  have hL_le : (invLayerIndex d n : ℝ) ≤
      (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n := (hn₀ n hn₀').2.2.1
  have h2_sq : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have h2m : 2 * m + 1 ≤ m * m := by nlinarith
      calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
        _ ≤ m * m + m * m := by omega
        _ = 2 * (m * m) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  have hnsq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (by simpa [sq] using h2_sq n (by omega))
  have hM_le_sqrt : (M₁ : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt' (by positivity)]
    exact_mod_cast (by simpa [sq] using (by nlinarith : M₁ * M₁ ≤ n))
  have hM_le_n : (M₁ : ℝ) ≤ n := by
    have : M₁ ≤ M₁ * M₁ := Nat.le_mul_self M₁
    exact_mod_cast (by omega : M₁ ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hM_ge1 : (2 + δ / r : ℝ) ≤ M₁ :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
  have hM_ge2 : (C_log2 * ((d - 1 : ℕ) : ℝ) + (nt : ℝ) + 2) ≤ (M₁ : ℝ) * (δ / r) := by
    rw [← div_le_iff₀ hdr]
    exact (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
  have h_nt_le : (nt : ℝ) ≤ (n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n := by
    have hMpos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
    have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) / (M₁ : ℝ) := by
      rw [le_div_iff₀ hMpos]
      calc Real.sqrt n * (M₁ : ℝ) ≤ Real.sqrt n * Real.sqrt n := by gcongr
        _ = n := Real.mul_self_sqrt (by positivity)
    have hlog_bd : ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ≤
        C_log2 * ((d - 1 : ℕ) : ℝ) * ((n : ℝ) / (M₁ : ℝ)) := by
      have h1 := logb2_le_const_sqrt hn1
      have h2 : Real.logb 2 n ≤ C_log2 * ((n : ℝ) / (M₁ : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left hsqrt_le_n hC_log2_pos.le)
      calc ((d - 1 : ℕ) : ℝ) * Real.logb 2 n
          ≤ ((d - 1 : ℕ) : ℝ) * (C_log2 * ((n : ℝ) / (M₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = C_log2 * ((d - 1 : ℕ) : ℝ) * ((n : ℝ) / (M₁ : ℝ)) := by ring
    have hmul_M : (C_log2 * ((d - 1 : ℕ) : ℝ) + (nt : ℝ) + 2) * ((n : ℝ) / (M₁ : ℝ)) ≤
        (n : ℝ) * (δ / r) := by
      calc (C_log2 * ((d - 1 : ℕ) : ℝ) + (nt : ℝ) + 2) * ((n : ℝ) / (M₁ : ℝ))
          ≤ ((M₁ : ℝ) * (δ / r)) * ((n : ℝ) / (M₁ : ℝ)) := by gcongr
        _ = (n : ℝ) * (δ / r) := by field_simp [hMpos.ne']
    have h1_le_ratio : 1 ≤ (n : ℝ) / (M₁ : ℝ) := (one_le_div hMpos).mpr hM_le_n
    have hnt_ratio : (nt : ℝ) ≤ (nt : ℝ) * ((n : ℝ) / (M₁ : ℝ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg nt) h1_le_ratio
    nlinarith [show 0 ≤ ((d - 1 : ℕ) : ℝ) * Real.logb 2 n by
      exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two hn1)]
  have h_L_lt : (invLayerIndex d n + 1 : ℝ) ≤
      (n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n := by
    have h1 : 1 ≤ (M₁ : ℝ) * (δ / r) := by
      have hnt_nn : 0 ≤ C_log2 * ((d - 1 : ℕ) : ℝ) + (nt : ℝ) := by positivity
      linarith
    have h2 : 1 ≤ (n : ℝ) * (δ / r) := by
      calc (1 : ℝ) ≤ (M₁ : ℝ) * (δ / r) := h1
        _ ≤ (n : ℝ) * (δ / r) := by gcongr
    linarith
  have h_K_upper : (Nat.ceil ((n : ℝ) * (1 + δ / r) -
      ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) : ℝ) ≤ (2 : ℝ) ^ n := by
    have harg_le : (n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ≤
        (n : ℝ) * (1 + δ / r) := by
      have : 0 ≤ ((d - 1 : ℕ) : ℝ) * Real.logb 2 n :=
        mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two hn1)
      linarith
    have hceil_le : (Nat.ceil ((n : ℝ) * (1 + δ / r) -
        ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) : ℝ) ≤ (n : ℝ) * (1 + δ / r) + 1 := by
      rcases le_or_gt ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) 0 with
        hneg | hpos
      · have hK0 : Nat.ceil ((n : ℝ) * (1 + δ / r) -
            ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) = 0 := Nat.ceil_eq_zero.mpr hneg
        rw [hK0]
        have hnn : 0 ≤ (n : ℝ) * (1 + δ / r) := by positivity
        linarith
      · exact (Nat.ceil_lt_add_one hpos.le).le.trans (by linarith)
    calc (Nat.ceil ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) : ℝ)
        ≤ (n : ℝ) * (1 + δ / r) + 1 := hceil_le
      _ ≤ (n : ℝ) * (2 + δ / r) := by nlinarith
      _ ≤ (n : ℝ) * (M₁ : ℝ) := by gcongr
      _ ≤ (n : ℝ) * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ n := hnsq
  refine ⟨hL1, ?_, ?_, h_K_upper, Nat.le_ceil _⟩
  · exact_mod_cast h_L_lt.trans (Nat.le_ceil _)
  · exact_mod_cast h_nt_le.trans (Nat.le_ceil _)

theorem quasiGelfandNumber_wiener_lt_two_lower {d : ℕ} (hd : 1 ≤ d) {r s : ℝ} (hs : 0 ≤ s)
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hθη : θ < η) (hη2 : η ≤ 2) (hr_pos : 0 < r)
    (hEmb : HasWeightedEmbedding θ η ((r + s) - s)) :
    AsympLe
      (powLog (r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ)
        (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber
        (embedSpace d hθ (lt_trans hθ hθη) hEmb) m).toReal) := by
  have hη : 0 < η := lt_trans hθ hθη
  have hθ2 : θ < 2 := lt_of_lt_of_le hθη hη2
  have hθtop : θ ≠ ⊤ := (lt_of_lt_of_le hθ2 (by norm_num)).ne
  have hηtop : η ≠ ⊤ := (lt_of_le_of_lt hη2 (by norm_num)).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  have hθη_real : θ.toReal < η.toReal := ENNReal.toReal_strict_mono hηtop hθη
  have hη2_real : η.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hη2
  have hθ2_real : θ.toReal < 2 := lt_of_lt_of_le hθη_real hη2_real
  have hδ : 0 < PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
      PaperLib.NormedSpace.invExponent_of_ne_top hηtop,
      sub_pos]
    exact one_div_lt_one_div_of_lt hθt hθη_real
  set δ : ℝ := PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η
  set α : ℝ := r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ
  set β : ℝ := ((d - 1 : ℕ) : ℝ) * r
  have hα_eq : α = r + δ := by dsimp [α, δ]; ring
  have hEmb0 : HasWeightedEmbedding θ η (r - 0) := by convert hEmb using 1; ring
  have hanti := quasiGelfandNumber_embedSpace_toReal_antitone d hs hθ hη hEmb
  refine asympLe_dyadic_of_antitone hanti α β ?_
  obtain ⟨c_d, n_cd, hcd⟩ := (invLayerIndex_asymp d hd).2
  obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
  have hpow_r := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd r)).2
  obtain ⟨Cr, hCr, nr, hnr⟩ := (asympLe_iff _ _).mp hpow_r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_lp_lower : ∃ c_l : ℝ, 0 < c_l ∧ ∀ N m : ℕ, 1 ≤ m → 2 * m ≤ N →
      ENNReal.ofReal (c_l * (m : ℝ) ^ (-δ)) ≤
        PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N θ η) m := by
    rcases le_or_gt θ 1 with hθ1 | h1θ
    · have hθ1_real : θ.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hθ1
      obtain ⟨c₁, _c₂, hc₁, _hc₂, hfpru⟩ :=
        fpru_lpFiniteId_bounds hθt hθ1_real hθη_real hη2_real
      refine ⟨c₁, hc₁, fun N m hm h2mN ↦ ?_⟩
      have hmN : m < N := by omega
      have hfp := (hfpru N m hm hmN).1
      have hθeq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθtop
      have hηeq : ENNReal.ofReal η.toReal = η := ENNReal.ofReal_toReal hηtop
      rw [hθeq, hηeq] at hfp
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hlog_ge : 1 ≤ Real.log (Real.exp 1 * N / m) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp 1 * N / m) := by
            refine Real.log_le_log (Real.exp_pos 1) ?_
            rw [le_div_iff₀ hmpos]
            have h2r : (2 : ℝ) * m ≤ N := by exact_mod_cast h2mN
            nlinarith [Real.exp_pos 1]
      have hrhs : (m : ℝ) ^ (-δ) ≤
          (min 1 (Real.log (Real.exp 1 * N / m) / m)) ^ (1 / θ.toReal - 1 / η.toReal) := by
        have hδeq : δ = 1 / θ.toReal - 1 / η.toReal := by
          dsimp [δ]
          rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
            PaperLib.NormedSpace.invExponent_of_ne_top hηtop]
        rw [← hδeq, Real.rpow_neg hmpos.le, ← Real.inv_rpow hmpos.le, ← one_div]
        refine Real.rpow_le_rpow (by positivity) (le_min ?_ ?_) hδ.le
        · exact (div_le_one hmpos).mpr (by exact_mod_cast hm)
        · exact div_le_div_of_nonneg_right hlog_ge hmpos.le
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrhs hc₁.le)).trans hfp
    · have h1θ_real : 1 < θ.toReal := by
        simpa using ENNReal.toReal_strict_mono hθtop h1θ
      obtain ⟨c₁, _c₂, hc₁, _hc₂, hvyb⟩ :=
        vybiral_lpFiniteId_lt_two_bounds h1θ_real hθη_real hη2_real
      refine ⟨c₁, hc₁, fun N m hm h2mN ↦ ?_⟩
      have hmN : m < N := by omega
      have hvy := (hvyb N m hm hmN).1
      have hθeq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθtop
      have hηeq : ENNReal.ofReal η.toReal = η := ENNReal.ofReal_toReal hηtop
      rw [hθeq, hηeq] at hvy
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN_ge : (m : ℝ) ≤ N := by exact_mod_cast (by omega : m ≤ N)
      have h1θ_pos : 0 < 1 - 1 / θ.toReal := by
        rw [sub_pos, div_lt_one hθt]; exact h1θ_real
      have hθhalf_pos : 0 < 1 / θ.toReal - 1 / 2 := by
        rw [sub_pos]; exact one_div_lt_one_div_of_lt hθt hθ2_real
      have hγ_pos : 0 < (1 / θ.toReal - 1 / η.toReal) / (1 / θ.toReal - 1 / 2) := by
        refine div_pos ?_ hθhalf_pos
        rw [sub_pos]; exact one_div_lt_one_div_of_lt hθt hθη_real
      have hmin_ge : (m : ℝ) ^ (1 / 2 - 1 / θ.toReal) ≤
          min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by
        refine le_min (Real.rpow_le_one_of_one_le_of_nonpos hm1 ?_) ?_
        · linarith
        · calc (m : ℝ) ^ (1 / 2 - 1 / θ.toReal)
              = (m : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_add hmpos]; congr 1; ring
            _ ≤ (N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
      have hrhs : (m : ℝ) ^ (-δ) ≤
          (min 1 ((N : ℝ) ^ (1 - 1 / θ.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ)))) ^
            ((1 / θ.toReal - 1 / η.toReal) / (1 / θ.toReal - 1 / 2)) := by
        have hexp : (1 / 2 - 1 / θ.toReal) *
            ((1 / θ.toReal - 1 / η.toReal) / (1 / θ.toReal - 1 / 2)) = -δ := by
          rw [show δ = 1 / θ.toReal - 1 / η.toReal by
            dsimp [δ]
            rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
              PaperLib.NormedSpace.invExponent_of_ne_top hηtop]]
          field_simp [hθhalf_pos.ne']
          ring
        calc (m : ℝ) ^ (-δ)
            = ((m : ℝ) ^ (1 / 2 - 1 / θ.toReal)) ^
                ((1 / θ.toReal - 1 / η.toReal) / (1 / θ.toReal - 1 / 2)) := by
              rw [← Real.rpow_mul hmpos.le, hexp]
          _ ≤ _ := Real.rpow_le_rpow (by positivity) hmin_ge hγ_pos.le
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrhs hc₁.le)).trans hvy
  obtain ⟨c_l, hc_l, h_lp⟩ := h_lp_lower
  set n₁ := max (max n_cd n₀) (max nr 2)
  refine (asympLe_iff _ _).mpr
    ⟨Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β * c_l⁻¹,
      by positivity, n₁, fun n hn ↦ ?_⟩
  have hncd : n_cd ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnr' : nr ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  set J := invLayerIndex d n + c_d
  set N := layerCard d J
  have hN_ge : 2 * 2 ^ n ≤ N := by
    have := hcd n hncd
    rwa [pow_succ'] at this
  have hm_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hc_S : ∀ k ∈ hypLayer d J,
      (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ omegaWeight k ^ (-(r - 0)) :=
    fun k hk ↦ by
      obtain ⟨_, hhigh⟩ := omegaWeight_mem_hypLayer_bounds hk
      have h := Real.rpow_le_rpow_of_nonpos (omegaWeight_pos k) hhigh (neg_nonpos.mpr hr_pos.le)
      rw [← Real.rpow_mul zero_le_two, mul_comm (J : ℝ)] at h
      have hstep : (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-r * (J : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast; nlinarith
      simpa using hstep.trans h
  have hblk_le := quasiGelfandNumber_lpFiniteId_le_diagOp (hypLayer d J) hθ hη hEmb0
    (c_S := (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ))) (by positivity) hc_S (2 ^ n)
  rw [card_hypLayer] at hblk_le
  have hlow_en :
      ENNReal.ofReal ((2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c_l * ((2 ^ n : ℕ) : ℝ) ^ (-δ))) ≤
        PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) := by
    have hdiag_eq : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) =
        PaperLib.NormedSpace.quasiGelfandNumber (diagOp d (r - 0) hθ hη hEmb0) (2 ^ n) := by
      rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
      congr 1; ext x k; simp [diagOp_apply]
    rw [hdiag_eq, ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_of_nonneg_left (h_lp N (2 ^ n) hm_ge1 hN_ge) bot_le).trans hblk_le
  have hne_top : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) ≠ ⊤ := by
    rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
    have h0 : PaperLib.NormedSpace.quasiGelfandNumber (diagOp d ((r +
      s) - s) hθ hη hEmb) 0 < ⊤ := by
      rw [quasiGelfandNumber_zero_eq]
      exact quasiOpENorm_diagOp_lt_top d ((r + s) - s) hθ hη hEmb
    exact ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_lt h0).ne
  have hreal_le : (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c_l * ((2 ^ n : ℕ) : ℝ) ^ (-δ)) ≤
      (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n)).toReal :=
    (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (hlow_en.trans (ENNReal.ofReal_toReal hne_top).ge)
  have h2J_eq : (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ)) =
      (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) := by
    have hJ : ((J + 1 : ℕ) : ℝ) = (invLayerIndex d n : ℝ) + ((c_d + 1 : ℕ) : ℝ) := by
      dsimp [J]; push_cast; ring
    rw [← Real.rpow_add two_pos]; congr 1; rw [hJ]; ring
  have hnr_le := hnr n hnr'
  have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn_pos : (0 : ℝ) < n := by
    have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
    linarith
  have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-r) = (2 : ℝ) ^ (-r * (n : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
      mul_comm]
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos zero_lt_two n
  calc powLog α β (2 ^ n)
      = ((2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ β) *
          ((2 ^ n : ℕ) : ℝ) ^ (-δ) * (Real.log 2) ^ β := by
        rw [powLog_def, hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le, hα_eq, neg_add,
          Real.rpow_add h2n_pos, hpow2_eq]
        ring
    _ ≤ (Cr * (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ))) *
          ((2 ^ n : ℕ) : ℝ) ^ (-δ) * (Real.log 2) ^ β := by gcongr
    _ = (Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β * c_l⁻¹) *
          ((2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c_l * ((2 ^ n : ℕ) : ℝ) ^ (-δ))) := by
        rw [h2J_eq]
        field_simp [hc_l.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hreal_le (by positivity)

theorem quasiGelfandNumber_wiener_lt_two_mid_le_one {d : ℕ} (hd : 1 ≤ d) {r s : ℝ}
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθη : θ < η) (hη2 : η ≤ 2) (hr_pos : 0 < r)
    (nt : ℕ) :
    let δ : ℝ := PaperLib.NormedSpace.invExponent θ - PaperLib.NormedSpace.invExponent η
    let α : ℝ := r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ
    let K_fn : ℕ → ℕ := fun n ↦
      Nat.ceil ((n : ℝ) * (1 + δ / r) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
    ∃ (C_m : ℕ) (n_m : ℕ) (m_mid : ℕ → ℕ → ℕ) (C_b : ℝ),
      1 ≤ C_m ∧ 0 < C_b ∧ ∀ n : ℕ, n_m ≤ n →
        (∑ j ∈ Finset.range (invLayerIndex d n + 1), layerCard d j +
          ∑ j ∈ Finset.Icc (invLayerIndex d n + 1) (K_fn n), m_mid n j ≤ C_m * 2 ^ n) ∧
        (∑ j ∈ Finset.Icc (invLayerIndex d n + 1) (K_fn n),
          PaperLib.NormedSpace.quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ (lt_trans hθ hθη)) (m_mid n j) ^
            lpSubaddExp η ≤
          (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (invLayerIndex d n : ℝ)) *
            (invLayerIndex d n : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η) := by
  intro δ α K_fn
  have hη : 0 < η := lt_trans hθ hθη
  have hθ2 : θ < 2 := lt_of_lt_of_le hθη hη2
  have hθtop : θ ≠ ⊤ := (lt_of_lt_of_le hθ2 (by norm_num)).ne
  have hηtop : η ≠ ⊤ := (lt_of_le_of_lt hη2 (by norm_num)).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  have hθη_real : θ.toReal < η.toReal := ENNReal.toReal_strict_mono hηtop hθη
  have hη2_real : η.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hη2
  have hθ1_real : θ.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hθ1
  have hδ : 0 < δ := by
    dsimp [δ]
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
      PaperLib.NormedSpace.invExponent_of_ne_top hηtop, sub_pos]
    exact one_div_lt_one_div_of_lt hθt hθη_real
  have hα_eq : α = r + δ := by dsimp [α, δ]; ring
  have hp := lpSubaddExp_pos hη
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨cL, hcL, nL, hLcard⟩ :=
    (asympLe_iff _ _).mp ((asympEq_iff _ _).mp (invLayerIndex_asymp d hd).1).1
  obtain ⟨Cu, hCu, hCu_bound⟩ := layerCard_upper_bound hd
  obtain ⟨Cl, hCl, nl, hnl_card⟩ := two_rpow_invLayerIndex_mul_rpow d hd
  obtain ⟨n_k, hn_k⟩ := K_fn_bounds d hd hδ hr_pos nt
  obtain ⟨_c₁, c₂, _hc₁, hc₂, hfpru⟩ :=
    fpru_lpFiniteId_bounds hθt hθ1_real hθη_real hη2_real
  set κ : ℝ := 1 + r / (2 * δ)
  have hκ1 : 1 < κ := by dsimp [κ]; linarith [div_pos hr_pos (mul_pos zero_lt_two hδ)]
  have hr_rem : r - (κ - 1) * δ = r / 2 := by
    dsimp [κ]; field_simp [hδ.ne']; ring
  let m_mid : ℕ → ℕ → ℕ := fun n j ↦
    Nat.ceil ((2 : ℝ) ^ j * (2 : ℝ) ^ (((invLayerIndex d n : ℝ) - j) * κ) *
      (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))
  let ρ_dim : ℝ := (2 : ℝ) ^ (1 - κ)
  have hρ_dim0 : 0 < ρ_dim := Real.rpow_pos_of_pos zero_lt_two _
  have hρ_dim1 : ρ_dim < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let S_dim_inf : ℝ := ∑' u : ℕ, ρ_dim ^ u * ((u + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) : ℝ)
  let C_dim_c : ℝ := ρ_dim * (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) * max S_dim_inf 1
  have hC_dim_pos : 0 < C_dim_c := by positivity
  obtain ⟨C₀, hC₀_ge, hC₀_val⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ 2 * cL + 1 + C_dim_c * Cl ≤ C₀ :=
    ⟨max (Nat.ceil (2 * cL + 1 + C_dim_c * Cl)) 1, le_max_right _ _,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)⟩
  obtain ⟨C_log, hC_log, h_log_bd⟩ := log_le_linear_mul (mul_pos (Real.exp_pos 1) hCu)
    (mul_nonneg (zero_le_one.trans hκ1.le) hlog2_pos.le)
  let ρ_g : ℝ := (2 : ℝ) ^ (-(r / 2) * lpSubaddExp η)
  have hρ_g0 : 0 < ρ_g := Real.rpow_pos_of_pos zero_lt_two _
  have hρ_g1 : ρ_g < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_neg_of_pos (by linarith) hp)
  let S_g_inf : ℝ := ∑' u : ℕ, ρ_g ^ u * ((u + 1 : ℕ) : ℝ) ^ (δ * lpSubaddExp η)
  let S_g : ℝ := ρ_g * max S_g_inf 1
  have hS_g_pos : 0 < S_g := by positivity
  let K_c : ℝ := (2 : ℝ) ^ (r * d) * c₂ * C_log ^ δ
  let C_b : ℝ := K_c * S_g ^ (lpSubaddExp η)⁻¹
  refine ⟨C₀, max (max nL nl) n_k, m_mid, C_b, hC₀_ge, by positivity, fun n hn ↦ ?_⟩
  have hnL : nL ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnl : nl ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnk : n_k ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hL1, hLK, _hKnt, hK2n, _hK_low⟩ := hn_k n hnk
  set L := invLayerIndex d n
  set K := K_fn n
  have h_sum1 : (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ) ≤ (2 * cL) * (2 : ℝ) ^ n := by
    calc (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ)
        ≤ 2 * (layerCard d L : ℝ) := by exact_mod_cast sum_layerCard_le d L hd
      _ ≤ 2 * (cL * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hLcard n hnL) zero_le_two
      _ = (2 * cL) * (2 : ℝ) ^ n := by ring
  have h_sum2 : (∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℝ) ≤
      (1 + C_dim_c * Cl) * (2 : ℝ) ^ n := by
    have hm_le (j : ℕ) (_hj : j ∈ Finset.Icc (L + 1) K) :
        (m_mid n j : ℝ) ≤ 1 + (2 : ℝ) ^ ((L : ℝ) * κ) *
          (ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
      have harg : 0 ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (((L : ℝ) - j) * κ) *
          (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by positivity
      have hceil := (Nat.ceil_lt_add_one harg).le
      have hrew : (2 : ℝ) ^ j * (2 : ℝ) ^ (((L : ℝ) - j) * κ) *
          (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) =
          (2 : ℝ) ^ ((L : ℝ) * κ) * (ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast 2 j]
        have hρj : ρ_dim ^ (j : ℝ) = (2 : ℝ) ^ ((1 - κ) * (j : ℝ)) := by
          dsimp [ρ_dim]; rw [← Real.rpow_mul zero_le_two]
        rw [hρj]
        have hpow_eq : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - j) * κ) =
            (2 : ℝ) ^ ((L : ℝ) * κ) * (2 : ℝ) ^ ((1 - κ) * (j : ℝ)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; ring
        calc (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - j) * κ) *
              (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)
            = ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((L : ℝ) - j) * κ)) *
                (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := rfl
          _ = ((2 : ℝ) ^ ((L : ℝ) * κ) * (2 : ℝ) ^ ((1 - κ) * (j : ℝ))) *
                (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by rw [hpow_eq]
          _ = _ := by ring
      linarith
    have hgeom := sum_geom_mul_rpow_Icc hρ_dim0 hρ_dim1 (le_refl 0)
      (Nat.cast_nonneg (d - 1)) L K hL1
    simp only [Real.rpow_zero, one_mul, zero_add] at hgeom
    have h2L : (2 : ℝ) ^ ((L : ℝ) * κ) * (ρ_dim ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
      dsimp [ρ_dim]
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 L]
      calc (2 : ℝ) ^ ((L : ℝ) * κ) * ((2 : ℝ) ^ ((1 - κ) * (L : ℝ)) *
            (L : ℝ) ^ ((d - 1 : ℕ) : ℝ))
          = ((2 : ℝ) ^ ((L : ℝ) * κ) * (2 : ℝ) ^ ((1 - κ) * (L : ℝ))) *
              (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by ring
        _ = (2 : ℝ) ^ ((L : ℝ) * κ + (1 - κ) * (L : ℝ)) *
              (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by rw [← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by congr 2; ring
    have hnl' : (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ Cl * (2 : ℝ) ^ n :=
      hnl_card n hnl
    calc (∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℝ)
        = ∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ) := rfl
      _ ≤ ∑ j ∈ Finset.Icc (L + 1) K, (1 + (2 : ℝ) ^ ((L : ℝ) * κ) *
            (ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := Finset.sum_le_sum hm_le
      _ = ((Finset.Icc (L + 1) K).card : ℝ) +
            (2 : ℝ) ^ ((L : ℝ) * κ) *
              ∑ j ∈ Finset.Icc (L + 1) K, ρ_dim ^ (j : ℝ) * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ ≤ (K : ℝ) + (2 : ℝ) ^ ((L : ℝ) * κ) *
            (C_dim_c * (ρ_dim ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := by
            have hcard : ((Finset.Icc (L + 1) K).card : ℝ) ≤ K := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - (L + 1) ≤ K)
            gcongr
      _ = (K : ℝ) + C_dim_c * ((2 : ℝ) ^ ((L : ℝ) * κ) *
            (ρ_dim ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := by ring
      _ = (K : ℝ) + C_dim_c * ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by rw [h2L]
      _ ≤ (2 : ℝ) ^ n + C_dim_c * (Cl * (2 : ℝ) ^ n) :=
            add_le_add (mod_cast hK2n) (mul_le_mul_of_nonneg_left hnl' hC_dim_pos.le)
      _ = (1 + C_dim_c * Cl) * (2 : ℝ) ^ n := by ring
  refine ⟨?_, ?_⟩
  · have htot : ((∑ j ∈ Finset.range (L + 1), layerCard d j +
        ∑ j ∈ Finset.Icc (L + 1) K, m_mid n j : ℕ) : ℝ) ≤ ((C₀ * 2 ^ n : ℕ) : ℝ) := by
      push_cast
      calc (∑ j ∈ Finset.range (L + 1), (layerCard d j : ℝ)) +
            (∑ j ∈ Finset.Icc (L + 1) K, (m_mid n j : ℝ))
          ≤ (2 * cL) * (2 : ℝ) ^ n + (1 + C_dim_c * Cl) * (2 : ℝ) ^ n := add_le_add h_sum1 h_sum2
        _ = (2 * cL + 1 + C_dim_c * Cl) * (2 : ℝ) ^ n := by ring
        _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hC₀_val (by positivity)
    exact_mod_cast htot
  · have hterm_en (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
        PaperLib.NormedSpace.quasiGelfandNumber
          (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j) ≤
        ENNReal.ofReal (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
          (((j - L : ℕ) : ℝ) ^ δ * (2 : ℝ) ^ (-(r / 2) * (j : ℝ)) *
            (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ))))) := by
      have hj_ge1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hLj : L + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hm_arg_pos : 0 < (2 : ℝ) ^ j * (2 : ℝ) ^ (((L : ℝ) - j) * κ) *
          (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) < j := by exact_mod_cast hj_ge1
        positivity
      have hm1 : 1 ≤ m_mid n j := Nat.ceil_pos.mpr hm_arg_pos
      rcases le_or_gt (layerCard d j) (m_mid n j) with hle | hmN
      · have h0 : PaperLib.NormedSpace.quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j) = 0 := by
          have := PaperLib.NormedSpace.antitone_quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) hle
          rw [blockDiagOp_hypLayer_quasiGelfandNumber_zero hθ hη j] at this
          exact le_antisymm this bot_le
        rw [h0]; exact bot_le
      · have hb : ∀ k ∈ hypLayer d j,
            omegaWeight k ^ (-((r + s) - s)) ≤
              (2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ)) := by
          intro k hk
          obtain ⟨hlow, _⟩ := omegaWeight_mem_hypLayer_bounds hk
          have h1 : omegaWeight k ^ (-((r + s) - s)) ≤
              ((2 : ℝ) ^ ((j : ℝ) - d)) ^ (-r) := by
            have hrw : -((r + s) - s) = -r := by ring
            rw [hrw]
            exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _)
              hlow (neg_nonpos.mpr hr_pos.le)
          calc omegaWeight k ^ (-((r + s) - s))
              ≤ ((2 : ℝ) ^ ((j : ℝ) - d)) ^ (-r) := h1
            _ = (2 : ℝ) ^ (((j : ℝ) - d) * (-r)) := by rw [← Real.rpow_mul zero_le_two]
            _ = (2 : ℝ) ^ (r * d + -r * (j : ℝ)) := by congr 1; ring
            _ = (2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ)) := Real.rpow_add two_pos _ _
        have hblk := quasiGelfandNumber_blockDiagOp_le (hypLayer d j) hθ hη
          (by positivity : 0 ≤ (2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) hb (m_mid n j)
        rw [card_hypLayer] at hblk
        have hfp := (hfpru (layerCard d j) (m_mid n j) hm1 hmN).2
        have hθeq : ENNReal.ofReal θ.toReal = θ := ENNReal.ofReal_toReal hθtop
        have hηeq : ENNReal.ofReal η.toReal = η := ENNReal.ofReal_toReal hηtop
        rw [hθeq, hηeq] at hfp
        have hδeq : 1 / θ.toReal - 1 / η.toReal = δ := by
          dsimp [δ]
          rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
            PaperLib.NormedSpace.invExponent_of_ne_top hηtop]
        rw [hδeq] at hfp
        have hm_low : (2 : ℝ) ^ j * (2 : ℝ) ^ (((L : ℝ) - j) * κ) *
            (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ m_mid n j := Nat.le_ceil _
        have hN_up := hCu_bound j hj_ge1
        have hratio_le : Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ) ≤
            (Real.exp 1 * Cu) * (2 : ℝ) ^ (((j : ℝ) - L) * κ) := by
          have hmpos : (0 : ℝ) < m_mid n j := by exact_mod_cast hm1
          rw [div_le_iff₀ hmpos]
          calc Real.exp 1 * (layerCard d j : ℝ)
              ≤ Real.exp 1 * (Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by gcongr
            _ = (Real.exp 1 * Cu) * (2 : ℝ) ^ (((j : ℝ) - L) * κ) *
                  ((2 : ℝ) ^ j * (2 : ℝ) ^ (((L : ℝ) - j) * κ) *
                    (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
                  have hpow : (2 : ℝ) ^ (((j : ℝ) - L) * κ) *
                      (2 : ℝ) ^ (((L : ℝ) - j) * κ) = 1 := by
                    rw [← Real.rpow_add two_pos]
                    have : ((j : ℝ) - L) * κ + ((L : ℝ) - j) * κ = 0 := by ring
                    rw [this, Real.rpow_zero]
                  calc Real.exp 1 * (Cu * (2 : ℝ) ^ j * (j : ℝ) ^ ((d - 1 : ℕ) : ℝ))
                      = Real.exp 1 * Cu * (2 : ℝ) ^ j * 1 *
                          (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by ring
                    _ = Real.exp 1 * Cu * (2 : ℝ) ^ j *
                          ((2 : ℝ) ^ (((j : ℝ) - L) * κ) *
                            (2 : ℝ) ^ (((L : ℝ) - j) * κ)) *
                          (j : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by rw [hpow]
                    _ = _ := by ring
            _ ≤ (Real.exp 1 * Cu) * (2 : ℝ) ^ (((j : ℝ) - L) * κ) * (m_mid n j : ℝ) := by
                  gcongr
        have hm_pos : (0 : ℝ) < m_mid n j := by exact_mod_cast hm1
        have hN_pos : (0 : ℝ) < layerCard d j := by exact_mod_cast (by omega : 0 < layerCard d j)
        have hratio_pos : 0 < Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ) := by
          positivity
        have hlog_pos : 0 ≤ Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) := by
          refine Real.log_nonneg ?_
          rw [le_div_iff₀ hm_pos, one_mul]
          have h2e : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          have hmN_r : (m_mid n j : ℝ) ≤ (layerCard d j : ℝ) := by exact_mod_cast hmN.le
          nlinarith
        have hjL1 : (1 : ℝ) ≤ ((j - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - L)
        have hjL_eq : ((j - L : ℕ) : ℝ) = (j : ℝ) - L := by
          rw [Nat.cast_sub (by omega : L ≤ j)]
        have hlog_le : Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) ≤
            C_log * ((j - L : ℕ) : ℝ) := by
          calc Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ))
              ≤ Real.log ((Real.exp 1 * Cu) * (2 : ℝ) ^ (((j : ℝ) - L) * κ)) :=
                Real.log_le_log hratio_pos hratio_le
            _ = Real.log (Real.exp 1 * Cu) + (((j : ℝ) - L) * κ) * Real.log 2 := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow two_pos]
            _ = Real.log (Real.exp 1 * Cu) + (κ * Real.log 2) * ((j - L : ℕ) : ℝ) := by
                rw [hjL_eq]; ring
            _ ≤ C_log * ((j - L : ℕ) : ℝ) := h_log_bd _ hjL1
        have h_real_term :
            ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
              (c₂ * (Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) /
                (m_mid n j : ℝ)) ^ δ) ≤
            K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
              (((j - L : ℕ) : ℝ) ^ δ * (2 : ℝ) ^ (-(r / 2) * (j : ℝ)) *
                (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ)))) := by
          have hbase_le :
              Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) /
                (m_mid n j : ℝ) ≤
              C_log * ((j - L : ℕ) : ℝ) *
                ((2 : ℝ) ^ (-((L : ℝ) * κ)) * (2 : ℝ) ^ ((κ - 1) * (j : ℝ)) *
                  (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) := by
            have hdiv1 : Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) /
                (m_mid n j : ℝ) ≤
                (C_log * ((j - L : ℕ) : ℝ)) /
                  ((2 : ℝ) ^ j * (2 : ℝ) ^ (((L : ℝ) - j) * κ) *
                    (j : ℝ) ^ ((d - 1 : ℕ) : ℝ)) :=
              div_le_div₀ (by positivity) hlog_le hm_arg_pos hm_low
            refine hdiv1.trans_eq ?_
            have hjpos : (0 : ℝ) < j := by exact_mod_cast hj_ge1
            rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_natCast 2 j,
              ← Real.rpow_neg zero_le_two, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_neg hjpos.le]
            have hpow2 : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(((L : ℝ) - j) * κ)) =
                (2 : ℝ) ^ (-((L : ℝ) * κ)) * (2 : ℝ) ^ ((κ - 1) * (j : ℝ)) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              congr 1; ring
            calc (C_log * ((j - L : ℕ) : ℝ)) *
                  ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(((L : ℝ) - j) * κ)) *
                    (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ)))
                = C_log * ((j - L : ℕ) : ℝ) *
                    (((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(((L : ℝ) - j) * κ))) *
                      (j : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) := by ring
              _ = _ := by rw [hpow2]
          have hrpow_δ :
              (Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) /
                (m_mid n j : ℝ)) ^ δ ≤
              C_log ^ δ * ((j - L : ℕ) : ℝ) ^ δ *
                ((2 : ℝ) ^ (-((L : ℝ) * κ * δ)) * (2 : ℝ) ^ (((κ - 1) * δ) * (j : ℝ)) *
                  (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ)))) := by
            have hjpos : (0 : ℝ) < j := by exact_mod_cast hj_ge1
            have hle1 := Real.rpow_le_rpow (by positivity) hbase_le hδ.le
            refine hle1.trans_eq ?_
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul hjpos.le]
            have h1 : -((L : ℝ) * κ) * δ = -((L : ℝ) * κ * δ) := by ring
            have h2 : (κ - 1) * (j : ℝ) * δ = ((κ - 1) * δ) * (j : ℝ) := by ring
            have h3 : -((d - 1 : ℕ) : ℝ) * δ = -(δ * ((d - 1 : ℕ) : ℝ)) := by ring
            rw [h1, h2, h3]
          calc ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                (c₂ * (Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) /
                  (m_mid n j : ℝ)) ^ δ)
              ≤ ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                  (c₂ * (C_log ^ δ * ((j - L : ℕ) : ℝ) ^ δ *
                    ((2 : ℝ) ^ (-((L : ℝ) * κ * δ)) * (2 : ℝ) ^ (((κ - 1) * δ) * (j : ℝ)) *
                      (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ)))))) := by gcongr
            _ = K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
                  (((j - L : ℕ) : ℝ) ^ δ *
                    ((2 : ℝ) ^ (-r * (j : ℝ)) * (2 : ℝ) ^ (((κ - 1) * δ) * (j : ℝ))) *
                    (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ)))) := by dsimp [K_c]; ring
            _ = K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
                  (((j - L : ℕ) : ℝ) ^ δ * (2 : ℝ) ^ (-(r / 2) * (j : ℝ)) *
                    (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ)))) := by
                  rw [← Real.rpow_add two_pos]
                  have hexp : -r * (j : ℝ) + ((κ - 1) * δ) * (j : ℝ) = -(r / 2) * (j : ℝ) := by
                    linear_combination -(j : ℝ) * hr_rem
                  rw [hexp]
        calc PaperLib.NormedSpace.quasiGelfandNumber
              (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                PaperLib.NormedSpace.quasiGelfandNumber
                  (PaperLib.NormedSpace.lpFiniteId ℂ (layerCard d j) θ η) (m_mid n j) := hblk
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                ENNReal.ofReal (c₂ * (Real.log (Real.exp 1 * (layerCard d j : ℝ) /
                  (m_mid n j : ℝ)) / (m_mid n j : ℝ)) ^ δ) := by
              have hfp' : PaperLib.NormedSpace.quasiGelfandNumber
                  (PaperLib.NormedSpace.lpFiniteId ℂ (layerCard d j) θ η) (m_mid n j) ≤
                  ENNReal.ofReal (c₂ * (Real.log (Real.exp 1 * (layerCard d j : ℝ) /
                    (m_mid n j : ℝ)) / (m_mid n j : ℝ)) ^ δ) :=
                hfp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_min zero_le_one (div_nonneg hlog_pos hm_pos.le))
                    (min_le_right 1 _) hδ.le) hc₂.le))
              gcongr
          _ = ENNReal.ofReal (((2 : ℝ) ^ (r * d) * (2 : ℝ) ^ (-r * (j : ℝ))) *
                (c₂ * (Real.log (Real.exp 1 * (layerCard d j : ℝ) / (m_mid n j : ℝ)) /
                  (m_mid n j : ℝ)) ^ δ)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
                (((j - L : ℕ) : ℝ) ^ δ * (2 : ℝ) ^ (-(r / 2) * (j : ℝ)) *
                  (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ))))) :=
                ENNReal.ofReal_le_ofReal h_real_term
    have hp_nn : 0 ≤ lpSubaddExp η := hp.le
    have hsum_ofReal := finset_sum_ofReal_rpow_le (Finset.Icc (L + 1) K) hp
      (fun j ↦ PaperLib.NormedSpace.quasiGelfandNumber
        (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (m_mid n j))
      (fun j ↦ K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
        (((j - L : ℕ) : ℝ) ^ δ * (2 : ℝ) ^ (-(r / 2) * (j : ℝ)) *
          (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ)))))
      (fun _ _ ↦ by positivity) hterm_en
    have hCb_nn : 0 ≤ C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
        (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) := by positivity
    have hpow_rhs :
        (ENNReal.ofReal (C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
          (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η =
        ENNReal.ofReal ((C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
          (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)))) ^ lpSubaddExp η) :=
      ENNReal.ofReal_rpow_of_nonneg hCb_nn hp_nn
    refine hsum_ofReal.trans (hpow_rhs ▸ ENNReal.ofReal_le_ofReal ?_)
    have hgeom := sum_geom_neg_rpow_Icc hρ_g0 hρ_g1 (mul_nonneg hδ.le hp_nn)
      (mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg (d - 1))) hp_nn) L K hL1
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
    have hterm_pow (j : ℕ) (hj : j ∈ Finset.Icc (L + 1) K) :
        (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
          (((j - L : ℕ) : ℝ) ^ δ * (2 : ℝ) ^ (-(r / 2) * (j : ℝ)) *
            (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η =
        (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ))) ^ lpSubaddExp η *
          (((j - L : ℕ) : ℝ) ^ (δ * lpSubaddExp η) * ρ_g ^ (j : ℝ) *
            (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ) * lpSubaddExp η))) := by
      have hjpos : (0 : ℝ) < j := by
        have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : 0 < j)
      have hjL_nn : (0 : ℝ) ≤ ((j - L : ℕ) : ℝ) := Nat.cast_nonneg _
      have hρj : ρ_g ^ (j : ℝ) = ((2 : ℝ) ^ (-(r / 2) * (j : ℝ))) ^ lpSubaddExp η := by
        dsimp [ρ_g]
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hjL_nn, ← hρj, ← Real.rpow_mul hjpos.le]
      have h3 : -(δ * ((d - 1 : ℕ) : ℝ)) * lpSubaddExp η =
          -(δ * ((d - 1 : ℕ) : ℝ) * lpSubaddExp η) := by ring
      rw [h3]
    have hsum_eq :
        ∑ j ∈ Finset.Icc (L + 1) K,
          (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
            (((j - L : ℕ) : ℝ) ^ δ * (2 : ℝ) ^ (-(r / 2) * (j : ℝ)) *
              (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ))))) ^ lpSubaddExp η =
        (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ))) ^ lpSubaddExp η *
          ∑ j ∈ Finset.Icc (L + 1) K,
            ((j - L : ℕ) : ℝ) ^ (δ * lpSubaddExp η) * ρ_g ^ (j : ℝ) *
              (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ) * lpSubaddExp η)) := by
      rw [Finset.sum_congr rfl hterm_pow, ← Finset.mul_sum]
    rw [hsum_eq]
    have hρL : ρ_g ^ (L : ℝ) = ((2 : ℝ) ^ (-(r / 2) * (L : ℝ))) ^ lpSubaddExp η := by
      dsimp [ρ_g]
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have h_S_g_eq : S_g = (S_g ^ (lpSubaddExp η)⁻¹) ^ lpSubaddExp η := by
      rw [← Real.rpow_mul hS_g_pos.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    calc (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ))) ^ lpSubaddExp η *
          ∑ j ∈ Finset.Icc (L + 1) K,
            ((j - L : ℕ) : ℝ) ^ (δ * lpSubaddExp η) * ρ_g ^ (j : ℝ) *
              (j : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ) * lpSubaddExp η))
        ≤ (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ))) ^ lpSubaddExp η *
            (S_g * (ρ_g ^ (L : ℝ) * (L : ℝ) ^ (-(δ * ((d - 1 : ℕ) : ℝ) * lpSubaddExp η)))) :=
          mul_le_mul_of_nonneg_left
            (by simpa [S_g, S_g_inf, mul_assoc] using hgeom) (by positivity)
      _ = (K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ))) ^ lpSubaddExp η *
            ((S_g ^ (lpSubaddExp η)⁻¹) ^ lpSubaddExp η *
              (((2 : ℝ) ^ (-(r / 2) * (L : ℝ))) ^ lpSubaddExp η *
                ((L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) ^ lpSubaddExp η)) := by
          rw [← h_S_g_eq, hρL, ← Real.rpow_mul hLpos.le]
          have h4 : -δ * ((d - 1 : ℕ) : ℝ) * lpSubaddExp η =
              -(δ * ((d - 1 : ℕ) : ℝ) * lpSubaddExp η) := by ring
          rw [h4]
      _ = (C_b * ((2 : ℝ) ^ (-α * (L : ℝ)) *
            (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ)))) ^ lpSubaddExp η := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          dsimp [C_b]
          have h2_comb : (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) * (2 : ℝ) ^ (-(r / 2) * (L : ℝ)) =
              (2 : ℝ) ^ (-α * (L : ℝ)) := by
            rw [← Real.rpow_add two_pos]
            congr 1
            have hκδ : κ * δ = δ + r / 2 := by
              dsimp [κ]; field_simp [hδ.ne']
            calc -((L : ℝ) * κ * δ) + -(r / 2) * (L : ℝ)
                = -(κ * δ + r / 2) * (L : ℝ) := by ring
              _ = -(r + δ) * (L : ℝ) := by rw [hκδ]; ring
              _ = -α * (L : ℝ) := by rw [← hα_eq]
          congr 1
          calc K_c * (2 : ℝ) ^ (-((L : ℝ) * κ * δ)) *
                (S_g ^ (lpSubaddExp η)⁻¹ *
                  ((2 : ℝ) ^ (-(r / 2) * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))))
              = K_c * S_g ^ (lpSubaddExp η)⁻¹ *
                  ((2 : ℝ) ^ (-((L : ℝ) * κ * δ)) * (2 : ℝ) ^ (-(r / 2) * (L : ℝ)) *
                    (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) := by ring
            _ = K_c * S_g ^ (lpSubaddExp η)⁻¹ *
                  ((2 : ℝ) ^ (-α * (L : ℝ)) * (L : ℝ) ^ (-δ * ((d - 1 : ℕ) : ℝ))) := by
                  rw [h2_comb]

end

end Papers.arxiv_2611_12558
