module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21354.WindowEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Proof of the Main Theorem (Theorem 1.1, Section 5)

This module formalizes Theorem 1.1 (`theorem_main`, `main.tex:82-94` and `1227-1391`) and the
integral-test equivalence (`summable_main_iff_integrableOn`, `main.tex:98-101`) of William
Verreault, *"Almost sure upper bound for sums of random multiplicative functions and critical
chaos"* (`arXiv:2608.21354v2`), under standard Lean axioms:

* Equivalence between the discrete summability hypothesis `∑_{ℓ ≥ 3} ℓ log ℓ / G(ℓ)² < ∞` and the
  improper integral condition `∫_3^∞ t log t / G(t)² dt < ∞` (`summable_main_iff_integrableOn`);
* Truncation and global monotonization of `G` by `min(G(max(t, T₁)), max(t, T₁)^{3/2})`;
* Critical-chaos fractional-moment estimate at the stopping threshold `a_ℓ = B_ℓ / √Λ_ℓ` and
  `q_ℓ = 1 - 1 / log ℓ`;
* Consecutive-window Borel–Cantelli control of the quadratic clock `V_ℓ(x_i)` and stopped
  subgaussian concentration of `𝓜_ℓ(x_i)` across sparse-grid points in `(X_ℓ, X_{ℓ+1}]`;
* Lau–Tenenbaum–Wu sparse-grid interpolation from `x_{i-1}` to arbitrary real `x → +∞`
  (`theorem_main`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Integral-test equivalence for the summability hypothesis (`main.tex:98-101`) -/

/-- **Integral-test characterization of the main summability condition (`main.tex:98-101`).**
For any `G : ℝ → ℝ` that is positive and nondecreasing on `[3, ∞)`,
`Summable (fun ℓ : ℕ ↦ if 3 ≤ ℓ then ℓ log ℓ / G(ℓ)² else 0)` holds if and only if
`IntegrableOn (fun t : ℝ ↦ t log t / G(t)²) (Set.Ici 3)`. -/
theorem summable_main_iff_integrableOn {G : ℝ → ℝ}
    (hG_pos : ∀ t ≥ 3, 0 < G t) (hG_mono : MonotoneOn G (Set.Ici 3)) :
    Summable (fun ℓ : ℕ ↦ if 3 ≤ ℓ then (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 else 0) ↔
      IntegrableOn (fun t : ℝ ↦ t * Real.log t / (G t) ^ 2) (Set.Ici 3) := by
  let a : ℕ → ℝ := fun ℓ ↦ if 3 ≤ ℓ then (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 else 0
  let g : ℝ → ℝ := fun t ↦ t * Real.log t / (G t) ^ 2
  let G_ext : ℝ → ℝ := fun t ↦ G (max t 3)
  have hG_ext_mono : Monotone G_ext := fun x y hxy ↦
    hG_mono (le_max_right x 3) (le_max_right y 3) (max_le_max_right 3 hxy)
  let g_ext : ℝ → ℝ := fun t ↦ t * Real.log t / (G_ext t) ^ 2
  have hg_ext_meas : Measurable g_ext :=
    (measurable_id.mul Real.measurable_log).div ((hG_ext_mono.measurable).pow_const 2)
  have hEqOn : Set.EqOn g_ext g (Set.Ici 3) := fun t ht ↦ by
    dsimp [g_ext, G_ext, g]
    rw [max_eq_left ht]
  have haesm : AEStronglyMeasurable g (volume.restrict (Set.Ici 3)) :=
    hg_ext_meas.aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ hEqOn ht))
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ici 3)] g :=
    (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ by
      have ht3 : 3 ≤ t := ht
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (sq_nonneg _))
  have ha_nn : ∀ ℓ : ℕ, 0 ≤ a ℓ := fun ℓ ↦ by
    dsimp [a]
    split_ifs with h3
    · have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr h3
      exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (sq_nonneg _)
    · exact le_rfl
  let S : ℕ → Set ℝ := fun k ↦ Set.Ico ((k + 3 : ℕ) : ℝ) ((k + 4 : ℕ) : ℝ)
  have hIci_eq : Set.Ici (3 : ℝ) = ⋃ k : ℕ, S k := by
    ext t
    simp only [Set.mem_Ici, Set.mem_iUnion, S, Set.mem_Ico]
    constructor
    · intro ht3
      have hfl3 : 3 ≤ ⌊t⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast ht3)
      refine ⟨⌊t⌋₊ - 3, ?_, ?_⟩
      · rw [Nat.sub_add_cancel hfl3]; exact Nat.floor_le (by linarith)
      · rw [show ⌊t⌋₊ - 3 + 4 = ⌊t⌋₊ + 1 by omega, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one t
    · rintro ⟨k, hk, _⟩
      have h3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 3 by omega)
      exact h3.trans hk
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro t hti htj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have : ((i + 4 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) :=
        by exact_mod_cast (show i + 4 ≤ j + 3 by omega)
      linarith [hti.2, htj.1]
    · exact hij rfl
    · have : ((j + 4 : ℕ) : ℝ) ≤ ((i + 3 : ℕ) : ℝ) :=
        by exact_mod_cast (show j + 4 ≤ i + 3 by omega)
      linarith [htj.2, hti.1]
  have hvol_S : ∀ k : ℕ, volume (S k) = 1 := fun k ↦ by
    dsimp [S]
    rw [Real.volume_Ico]
    have hdiff : ((k + 4 : ℕ) : ℝ) - ((k + 3 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, ENNReal.ofReal_one]
  have hratio_step : ∀ k : ℕ,
      ((k + 4 : ℕ) : ℝ) * Real.log ((k + 4 : ℕ) : ℝ) ≤
        4 * (((k + 3 : ℕ) : ℝ) * Real.log ((k + 3 : ℕ) : ℝ)) := fun k ↦ by
    set u : ℝ := ((k + 3 : ℕ) : ℝ)
    have hu3 : 3 ≤ u := by dsimp [u]; exact_mod_cast (show 3 ≤ k + 3 by omega)
    have hu_succ : ((k + 4 : ℕ) : ℝ) = u + 1 := by dsimp [u]; push_cast; ring
    rw [hu_succ]
    have h1 : u + 1 ≤ 2 * u := by linarith
    have h2 : Real.log (u + 1) ≤ 2 * Real.log u := by
      have hsq : u + 1 ≤ u ^ 2 := by nlinarith
      calc Real.log (u + 1) ≤ Real.log (u ^ 2) := Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log u := by rw [Real.log_pow]; push_cast; rfl
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
    nlinarith [Real.log_nonneg (show 1 ≤ u + 1 by linarith)]
  have hlint_decomp : (∫⁻ t in Set.Ici 3, ENNReal.ofReal (g t)) =
      ∑' k : ℕ, ∫⁻ t in S k, ENNReal.ofReal (g_ext t) := by
    have hcongr : (∫⁻ t in Set.Ici 3, ENNReal.ofReal (g t)) =
        ∫⁻ t in Set.Ici 3, ENNReal.ofReal (g_ext t) :=
      setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ by rw [hEqOn ht]
    rw [hcongr, hIci_eq,
      lintegral_iUnion (fun _ ↦ measurableSet_Ico) hS_disj (fun t ↦ ENNReal.ofReal (g_ext t))]
  have hSk_bounds : ∀ k : ℕ,
      ENNReal.ofReal ((1 / 4 : ℝ) * a (k + 4)) ≤ (∫⁻ t in S k, ENNReal.ofReal (g_ext t)) ∧
        (∫⁻ t in S k, ENNReal.ofReal (g_ext t)) ≤ ENNReal.ofReal (4 * a (k + 3)) := fun k ↦ by
    set u0 : ℝ := ((k + 3 : ℕ) : ℝ)
    set u1 : ℝ := ((k + 4 : ℕ) : ℝ)
    have hu0_ge3 : 3 ≤ u0 := by dsimp [u0]; exact_mod_cast (show 3 ≤ k + 3 by omega)
    have hu1_ge3 : 3 ≤ u1 := by dsimp [u1]; exact_mod_cast (show 3 ≤ k + 4 by omega)
    have hG0_pos : 0 < G u0 := hG_pos u0 hu0_ge3
    have hG1_pos : 0 < G u1 := hG_pos u1 hu1_ge3
    have ha3 : a (k + 3) = u0 * Real.log u0 / (G u0) ^ 2 := by
      simp only [a, u0, show 3 ≤ k + 3 by omega, ↓reduceIte]
    have ha4 : a (k + 4) = u1 * Real.log u1 / (G u1) ^ 2 := by
      simp only [a, u1, show 3 ≤ k + 4 by omega, ↓reduceIte]
    have hpt : ∀ t ∈ S k,
        ENNReal.ofReal ((1 / 4 : ℝ) * a (k + 4)) ≤ ENNReal.ofReal (g_ext t) ∧
          ENNReal.ofReal (g_ext t) ≤ ENNReal.ofReal (4 * a (k + 3)) := by
      intro t ht
      have ht_lo : u0 ≤ t := ht.1
      have ht_hi : t ≤ u1 := ht.2.le
      have ht3 : 3 ≤ t := hu0_ge3.trans ht_lo
      have hGt_pos : 0 < G t := hG_pos t ht3
      have hG_lo : G u0 ≤ G t := hG_mono hu0_ge3 ht3 ht_lo
      have hG_hi : G t ≤ G u1 := hG_mono ht3 hu1_ge3 ht_hi
      have hnum_lo : u0 * Real.log u0 ≤ t * Real.log t :=
        mul_le_mul ht_lo (Real.log_le_log (by linarith) ht_lo)
          (Real.log_nonneg (by linarith)) (by linarith)
      have hnum_hi : t * Real.log t ≤ u1 * Real.log u1 :=
        mul_le_mul ht_hi (Real.log_le_log (by linarith) ht_hi)
          (Real.log_nonneg (by linarith)) (by linarith)
      have hgt_eq : g_ext t = t * Real.log t / (G t) ^ 2 := hEqOn ht3
      rw [hgt_eq]
      refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal ?_⟩
      · rw [ha4]
        calc (1 / 4 : ℝ) * (u1 * Real.log u1 / (G u1) ^ 2)
            = ((1 / 4 : ℝ) * (u1 * Real.log u1)) / (G u1) ^ 2 := by ring
          _ ≤ (u0 * Real.log u0) / (G u1) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith [hratio_step k]) (sq_nonneg _)
          _ ≤ (t * Real.log t) / (G t) ^ 2 :=
              div_le_div₀ (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
                hnum_lo (sq_pos_of_pos hGt_pos) (pow_le_pow_left₀ hGt_pos.le hG_hi 2)
      · rw [ha3]
        calc (t * Real.log t) / (G t) ^ 2
            ≤ (u1 * Real.log u1) / (G u0) ^ 2 :=
              div_le_div₀ (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
                hnum_hi (sq_pos_of_pos hG0_pos) (pow_le_pow_left₀ hG0_pos.le hG_lo 2)
          _ ≤ (4 * (u0 * Real.log u0)) / (G u0) ^ 2 :=
              div_le_div_of_nonneg_right (hratio_step k) (sq_nonneg _)
          _ = 4 * (u0 * Real.log u0 / (G u0) ^ 2) := by ring
    refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal ((1 / 4 : ℝ) * a (k + 4))
          = ENNReal.ofReal ((1 / 4 : ℝ) * a (k + 4)) * volume (S k) := by rw [hvol_S k, mul_one]
        _ = ∫⁻ _t in S k, ENNReal.ofReal ((1 / 4 : ℝ) * a (k + 4)) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ t in S k, ENNReal.ofReal (g_ext t) :=
            setLIntegral_mono (ENNReal.measurable_ofReal.comp hg_ext_meas) fun t ht ↦ (hpt t ht).1
    · calc ∫⁻ t in S k, ENNReal.ofReal (g_ext t)
          ≤ ∫⁻ _t in S k, ENNReal.ofReal (4 * a (k + 3)) :=
            setLIntegral_mono measurable_const fun t ht ↦ (hpt t ht).2
        _ = ENNReal.ofReal (4 * a (k + 3)) * volume (S k) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ = ENNReal.ofReal (4 * a (k + 3)) := by rw [hvol_S k, mul_one]
  rw [IntegrableOn, Integrable, and_iff_right haesm, hasFiniteIntegral_iff_ofReal hg_nn,
    hlint_decomp]
  constructor
  · intro hsum
    have hsum_shift : Summable (fun k : ℕ ↦ 4 * a (k + 3)) :=
      (hsum.comp_injective (add_left_injective 3)).mul_left 4
    exact (tsum_le_tsum fun k ↦ (hSk_bounds k).2).trans_lt hsum_shift.tsum_ofReal_ne_top.lt_top
  · intro hlt_top
    set M := ∑' k : ℕ, ∫⁻ t in S k, ENNReal.ofReal (g_ext t)
    have hM_ne_top : M ≠ ∞ := hlt_top.ne
    have hsum4 : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * a (k + 4)) := by
      refine summable_of_sum_le (c := M.toReal)
        (fun k ↦ mul_nonneg (by norm_num) (ha_nn (k + 4))) fun s ↦ ?_
      have henn : ENNReal.ofReal (∑ k ∈ s, (1 / 4 : ℝ) * a (k + 4)) ≤ M := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by norm_num) (ha_nn (k + 4))]
        exact (Finset.sum_le_sum fun k _ ↦ (hSk_bounds k).1).trans (sum_le_tsum s)
      have hto := ENNReal.toReal_mono hM_ne_top henn
      rwa [ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by norm_num) (ha_nn (k + 4)))] at hto
    have hsum_shift : Summable (fun k : ℕ ↦ a (k + 4)) := by
      simpa using hsum4.mul_left 4
    exact (summable_nat_add_iff 4).mp hsum_shift

/-! ### Step 1: Truncation and global monotonization of `G` (`main.tex:1230-1244`) -/

private lemma truncatedG_reduction {G : ℝ → ℝ} (hG_pos : ∀ t ≥ 3, 0 < G t)
    {T₀ : ℝ} (hT₀3 : 3 ≤ T₀) (hG_mono : MonotoneOn G (Set.Ici T₀))
    (hG_sum : Summable (fun ℓ : ℕ ↦
      if 3 ≤ ℓ then (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 else 0)) :
    ∃ (T₁ : ℝ) (G₁ : ℝ → ℝ) (c_min : ℝ),
      16 ≤ T₁ ∧ 0 < c_min ∧ Monotone G₁ ∧
      (∀ t : ℝ, c_min ≤ G₁ t) ∧
      (∀ t ≥ T₁, G₁ t ≤ G t ∧ G₁ t ≤ t ^ (3 / 2 : ℝ)) ∧
      Summable (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / ((G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ))) := by
  set T₁ : ℝ := max T₀ 16
  have hT₁_16 : 16 ≤ T₁ := le_max_right T₀ 16
  have hT₁_0 : T₀ ≤ T₁ := le_max_left T₀ 16
  have hT₁_3 : 3 ≤ T₁ := hT₀3.trans hT₁_0
  let G₁ : ℝ → ℝ := fun t ↦ min (G (max t T₁)) ((max t T₁) ^ (3 / 2 : ℝ))
  set c_min : ℝ := G₁ T₁
  have hc_min_pos : 0 < c_min := by
    dsimp [c_min, G₁]
    rw [max_self]
    exact lt_min (hG_pos T₁ hT₁_3) (Real.rpow_pos_of_pos (by linarith) _)
  have hG₁_mono : Monotone G₁ := by
    intro s t hst
    dsimp [G₁]
    have hm : max s T₁ ≤ max t T₁ := max_le_max_right T₁ hst
    have hsT₀ : T₀ ≤ max s T₁ := hT₁_0.trans (le_max_right s T₁)
    have htT₀ : T₀ ≤ max t T₁ := hT₁_0.trans (le_max_right t T₁)
    exact min_le_min (hG_mono hsT₀ htT₀ hm)
      (Real.rpow_le_rpow (by linarith [le_max_right s T₁]) hm (by norm_num))
  have hG₁_lb : ∀ t : ℝ, c_min ≤ G₁ t := fun t ↦ by
    have hle : G₁ (max t T₁) = G₁ t := by dsimp [G₁]; rw [max_assoc, max_self]
    rw [← hle]
    exact hG₁_mono (le_max_right t T₁)
  have hG₁_ub : ∀ t ≥ T₁, G₁ t ≤ G t ∧ G₁ t ≤ t ^ (3 / 2 : ℝ) := fun t ht ↦ by
    dsimp [G₁]
    rw [max_eq_left ht]
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  refine ⟨T₁, G₁, c_min, hT₁_16, hc_min_pos, hG₁_mono, hG₁_lb, hG₁_ub, ?_⟩
  have hp_tail : Summable (fun ℓ : ℕ ↦ 2 * (ℓ : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 2
  have hdom : Summable (fun ℓ : ℕ ↦
      (if 3 ≤ ℓ then (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 else 0) +
        2 * (ℓ : ℝ) ^ (-(3 / 2 : ℝ))) := hG_sum.add hp_tail
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  set L₁ : ℕ := ⌈T₁⌉₊ + 3
  filter_upwards [Filter.Ici_mem_atTop L₁] with ℓ (hℓ : L₁ ≤ ℓ)
  have hL₁_eq : L₁ = ⌈T₁⌉₊ + 3 := rfl
  have hℓ3 : 3 ≤ ℓ := by omega
  have hℓ_T₁ : T₁ ≤ (ℓ : ℝ) :=
    (Nat.le_ceil T₁).trans (by exact_mod_cast (show ⌈T₁⌉₊ ≤ ℓ by omega))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hlog_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by linarith)
  have hG₁_pos : 0 < G₁ (ℓ : ℝ) := hc_min_pos.trans_le (hG₁_lb (ℓ : ℝ))
  have hnn : 0 ≤ Real.log (ℓ : ℝ) / ((G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)) :=
    div_nonneg hlog_nn (div_nonneg (sq_nonneg _) hℓ_pos.le)
  rw [Real.norm_of_nonneg hnn]
  simp only [hℓ3, ↓reduceIte]
  have hrew : Real.log (ℓ : ℝ) / ((G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)) =
      (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G₁ (ℓ : ℝ)) ^ 2 := by
    field_simp [hℓ_pos.ne', (sq_pos_of_pos hG₁_pos).ne']
  rw [hrew]
  have hmax_eq : max (ℓ : ℝ) T₁ = (ℓ : ℝ) := max_eq_left hℓ_T₁
  have hmin_cases : G₁ (ℓ : ℝ) = G (ℓ : ℝ) ∨ G₁ (ℓ : ℝ) = (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp [G₁]
    rw [hmax_eq]
    exact min_choice _ _
  have hrpow_nn : 0 ≤ 2 * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg hℓ_pos.le _)
  have htermG_nn : 0 ≤ (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 :=
    div_nonneg (mul_nonneg hℓ_pos.le hlog_nn) (sq_nonneg _)
  rcases hmin_cases with hEqG | hEqPow
  · rw [hEqG]
    linarith
  · rw [hEqPow]
    have hlog_le : Real.log (ℓ : ℝ) ≤ 2 * Real.sqrt (ℓ : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr hℓ_pos
      have h1 : Real.log (Real.sqrt (ℓ : ℝ)) ≤ Real.sqrt (ℓ : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      have h2 : Real.log (ℓ : ℝ) = 2 * Real.log (Real.sqrt (ℓ : ℝ)) := by
        rw [Real.log_sqrt hℓ_pos.le]; ring
      linarith
    have hpow_sq : ((ℓ : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (ℓ : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast ((ℓ : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hℓ_pos.le]
      norm_num
    have hbound : (ℓ : ℝ) * Real.log (ℓ : ℝ) / ((ℓ : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤
        2 * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hpow_sq]
      calc (ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ) ^ (3 : ℝ)
          ≤ (ℓ : ℝ) * (2 * Real.sqrt (ℓ : ℝ)) / (ℓ : ℝ) ^ (3 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hℓ_pos.le)
              (Real.rpow_nonneg hℓ_pos.le _)
        _ = 2 * ((ℓ : ℝ) ^ (1 : ℝ) * (ℓ : ℝ) ^ (1 / 2 : ℝ) * ((ℓ : ℝ) ^ (3 : ℝ))⁻¹) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]; ring
        _ = 2 * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
            congr 1
            rw [← Real.rpow_add hℓ_pos, ← Real.rpow_neg hℓ_pos.le, ← Real.rpow_add hℓ_pos]
            norm_num
    linarith

/-! ### Step 2: Critical-chaos stopping-term bound (`main.tex:1245-1276`) -/

private lemma stopping_term_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {T₁ : ℝ} {G₁ : ℝ → ℝ} {c_min : ℝ}
    (hT₁_16 : 16 ≤ T₁) (hc_min : 0 < c_min)
    (hG₁_lb : ∀ t : ℝ, c_min ≤ G₁ t)
    (hG₁_ub : ∀ t ≥ T₁, G₁ t ≤ t ^ (3 / 2 : ℝ))
    (hB_sum : Summable (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / ((G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)))) :
    let B : ℕ → ℝ := fun ℓ ↦ (G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)
    let a : ℕ → ℝ := fun ℓ ↦ B ℓ / Real.sqrt (macroLambda ℓ : ℝ)
    let q : ℕ → ℝ := fun ℓ ↦ 1 - 1 / Real.log (ℓ : ℝ)
    ∃ C_stop > (0 : ℝ), ∀ᶠ ℓ : ℕ in atTop,
      2 / 3 ≤ q ℓ ∧ q ℓ < 1 ∧ 0 < a ℓ ∧ 1 ≤ B ℓ ∧
        (a ℓ) ^ (-q ℓ) * (∫ ω, (RandomMultiplicative.criticalEnergy μ f (layerCutoff ℓ 0) ω) ^
            (q ℓ) ∂μ) ≤
          C_stop * (Real.log (ℓ : ℝ) / B ℓ) := by
  intro B a q
  obtain ⟨C_mom, hC_mom_pos, Y₀, hY₀_16, hmom⟩ := lemma_critical_moment (Ω := Ω)
  have htend0 : Tendsto (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / B ℓ) atTop (𝓝 0) :=
    hB_sum.tendsto_atTop_zero
  have hev_lt1 : ∀ᶠ ℓ : ℕ in atTop, Real.log (ℓ : ℝ) / B ℓ < 1 :=
    htend0.eventually (gt_mem_nhds zero_lt_one)
  set C_stop : ℝ := 2 * C_mom * Real.exp 2
  have hC_stop_pos : 0 < C_stop := by dsimp [C_stop]; positivity
  refine ⟨C_stop, hC_stop_pos, ?_⟩
  set L₀ : ℕ := max (max (⌈T₁⌉₊ + 28) (2 * ⌈Y₀⌉₊ + 28)) 28
  filter_upwards [Filter.Ici_mem_atTop L₀, hev_lt1] with ℓ (hℓ : L₀ ≤ ℓ) hratio_lt1
  have hℓ28 : 28 ≤ ℓ := (le_max_right _ 28).trans hℓ
  have hℓ4 : 4 ≤ ℓ := by omega
  have hℓ_T₁ : T₁ ≤ (ℓ : ℝ) := by
    have h1 : ⌈T₁⌉₊ + 28 ≤ ℓ := ((le_max_left _ _).trans (le_max_left _ 28)).trans hℓ
    exact (Nat.le_ceil T₁).trans (Nat.cast_le.mpr (by omega))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hlogℓ_gt3 : 3 < Real.log (ℓ : ℝ) := by
    have he3 : Real.exp 3 < (28 : ℝ) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hp : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    have h28_le : (28 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ28
    exact (Real.lt_log_iff_exp_lt hℓ_pos).mpr (he3.trans_le h28_le)
  have hq_ge : 2 / 3 ≤ q ℓ := by
    dsimp [q]
    have hinv : 1 / Real.log (ℓ : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hlogℓ_gt3.le
    linarith
  have hq_lt1 : q ℓ < 1 := by
    dsimp [q]
    have : 0 < 1 / Real.log (ℓ : ℝ) := by positivity
    linarith
  have hq_pos : 0 < q ℓ := by linarith
  have hG₁_pos : 0 < G₁ (ℓ : ℝ) := hc_min.trans_le (hG₁_lb (ℓ : ℝ))
  have hB_pos : 0 < B ℓ := div_pos (sq_pos_of_pos hG₁_pos) hℓ_pos
  have hlam_pos : (0 : ℝ) < (macroLambda ℓ : ℝ) := by
    have := two_mul_add_one_le_macroLambda ℓ
    exact_mod_cast (show 0 < macroLambda ℓ by omega)
  have ha_pos : 0 < a ℓ := div_pos hB_pos (Real.sqrt_pos.mpr hlam_pos)
  have hB_gt_log : Real.log (ℓ : ℝ) < B ℓ := (div_lt_one hB_pos).mp hratio_lt1
  have hB_ge1 : 1 ≤ B ℓ := by linarith
  have hB_le_sq : B ℓ ≤ (ℓ : ℝ) ^ 2 := by
    dsimp [B]
    have hub := hG₁_ub (ℓ : ℝ) hℓ_T₁
    have hsq : (G₁ (ℓ : ℝ)) ^ 2 ≤ (ℓ : ℝ) ^ 3 := by
      calc (G₁ (ℓ : ℝ)) ^ 2 ≤ ((ℓ : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hG₁_pos.le hub 2
        _ = (ℓ : ℝ) ^ (3 : ℝ) := by
            rw [← Real.rpow_natCast ((ℓ : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hℓ_pos.le]
            norm_num
        _ = (ℓ : ℝ) ^ 3 := Real.rpow_natCast (ℓ : ℝ) 3
    rw [div_le_iff₀ hℓ_pos]
    nlinarith
  have htau0_half : (macroLambda ℓ : ℝ) / 2 ≤ ((macroTau0 ℓ : ℕ) : ℝ) := by
    have hb := (exp_le_macroLambda_and_le ℓ).1
    set xℓ : ℝ := (ℓ : ℝ)
    have hx4 : 4 ≤ xℓ := by dsimp [xℓ]; exact_mod_cast hℓ4
    have h1 : 1 + xℓ / 4 ≤ Real.exp (xℓ / 4) := by linarith [Real.add_one_le_exp (xℓ / 4)]
    have h4pow : (1 + xℓ / 4) ^ 4 ≤ Real.exp xℓ := by
      calc (1 + xℓ / 4) ^ 4 ≤ (Real.exp (xℓ / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = Real.exp xℓ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hgt4x : 4 * xℓ ≤ (1 + xℓ / 4) ^ 4 := by
      have hd0 : 0 ≤ xℓ - 4 := by linarith
      nlinarith [sq_nonneg (xℓ - 4), pow_nonneg hd0 3, pow_nonneg hd0 4]
    have hle_nat := two_mul_add_one_le_macroLambda ℓ
    rw [macroTau0_apply, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hy0_ge_Y₀ : Y₀ ≤ layerCutoff ℓ 0 := by
    have h2Y_add : 2 * ⌈Y₀⌉₊ + 28 ≤ ℓ := ((le_max_right _ _).trans (le_max_left _ 28)).trans hℓ
    have h2Y : 2 * ⌈Y₀⌉₊ ≤ ℓ := by omega
    have hlam_ge_ℓ : (ℓ : ℝ) ≤ (macroLambda ℓ : ℝ) := by
      linarith [(exp_le_macroLambda_and_le ℓ).1, Real.add_one_le_exp (ℓ : ℝ)]
    have hY_ceil : Y₀ ≤ (⌈Y₀⌉₊ : ℝ) := Nat.le_ceil Y₀
    have h2ceil : 2 * (⌈Y₀⌉₊ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h2Y
    have htau_ge_Y₀ : Y₀ ≤ ((macroTau0 ℓ : ℕ) : ℝ) := by linarith
    have hexp1 : ((macroTau0 ℓ : ℕ) : ℝ) ≤ Real.exp ((macroTau0 ℓ : ℕ) : ℝ) := by
      linarith [Real.add_one_le_exp ((macroTau0 ℓ : ℕ) : ℝ)]
    have hexp2 : Real.exp ((macroTau0 ℓ : ℕ) : ℝ) ≤ layerCutoff ℓ 0 := by
      rw [layerCutoff_apply, layerTau_apply, Nat.add_zero]
      linarith [Real.add_one_le_exp (Real.exp ((macroTau0 ℓ : ℕ) : ℝ))]
    linarith
  refine ⟨hq_ge, hq_lt1, ha_pos, hB_ge1, ?_⟩
  have hmom_y0 := hmom μ f hf hy0_ge_Y₀ hq_ge hq_lt1
  have hscale_le : RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0) ≤
      Real.sqrt 2 * Real.log (ℓ : ℝ) / Real.sqrt (macroLambda ℓ : ℝ) := by
    rw [RandomMultiplicative.criticalChaosScale_apply]
    refine (min_le_right _ _).trans ?_
    have hlog2_y0 : Real.log (Real.log (layerCutoff ℓ 0)) = ((macroTau0 ℓ : ℕ) : ℝ) := by
      have h := log2_layerCutoff ℓ 0
      simpa [log2_apply, layerTau_apply] using h
    rw [hlog2_y0]
    have h1mq : 1 - q ℓ = 1 / Real.log (ℓ : ℝ) := by dsimp [q]; ring
    rw [h1mq]
    have hsqrt_ge : Real.sqrt (macroLambda ℓ : ℝ) / Real.sqrt 2 ≤
        Real.sqrt ((macroTau0 ℓ : ℕ) : ℝ) := by
      rw [← Real.sqrt_div hlam_pos.le]
      exact Real.sqrt_le_sqrt htau0_half
    have hden_pos : 0 < (1 / Real.log (ℓ : ℝ)) * (Real.sqrt (macroLambda ℓ : ℝ) / Real.sqrt 2) :=
      by positivity
    calc 1 / ((1 / Real.log (ℓ : ℝ)) * Real.sqrt ((macroTau0 ℓ : ℕ) : ℝ))
        ≤ 1 / ((1 / Real.log (ℓ : ℝ)) * (Real.sqrt (macroLambda ℓ : ℝ) / Real.sqrt 2)) :=
          one_div_le_one_div_of_le hden_pos
            (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity))
      _ = Real.sqrt 2 * Real.log (ℓ : ℝ) / Real.sqrt (macroLambda ℓ : ℝ) := by
          have hlog_ne : Real.log (ℓ : ℝ) ≠ 0 := (by linarith : 0 < Real.log (ℓ : ℝ)).ne'
          have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          have hsqlam_ne : Real.sqrt (macroLambda ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
          field_simp [hlog_ne, hsq2_ne, hsqlam_ne]
  have hscale_nn : 0 ≤ RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0) :=
    (RandomMultiplicative.criticalChaosScale_pos hq_lt1
      (lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) (three_le_layerCutoff ℓ 0))).le
  set u : ℝ := Real.log (ℓ : ℝ) / B ℓ
  have hu_pos : 0 < u := div_pos (by linarith) hB_pos
  have hu_rpow_le : u ^ (q ℓ) ≤ Real.exp 2 * u := by
    have hq_split : q ℓ = 1 + -(1 / Real.log (ℓ : ℝ)) := by dsimp [q]; ring
    rw [hq_split, Real.rpow_add hu_pos, Real.rpow_one, mul_comm u]
    refine mul_le_mul_of_nonneg_right ?_ hu_pos.le
    rw [Real.rpow_def_of_pos hu_pos]
    refine Real.exp_le_exp.mpr ?_
    have hinv_le : u⁻¹ ≤ (ℓ : ℝ) ^ 2 := by
      rw [← one_div]
      dsimp [u]
      rw [one_div_div]
      calc B ℓ / Real.log (ℓ : ℝ) ≤ B ℓ / 1 :=
            div_le_div_of_nonneg_left hB_pos.le zero_lt_one (by linarith)
        _ ≤ (ℓ : ℝ) ^ 2 := by linarith
    have hlog_inv : -Real.log u ≤ 2 * Real.log (ℓ : ℝ) := by
      have h1 : Real.log (u⁻¹) ≤ Real.log ((ℓ : ℝ) ^ 2) :=
        Real.log_le_log (inv_pos.mpr hu_pos) hinv_le
      rw [Real.log_inv, Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hrew_arg : Real.log u * -(1 / Real.log (ℓ : ℝ)) = (-Real.log u) / Real.log (ℓ : ℝ) := by
      ring
    rw [hrew_arg]
    exact (div_le_iff₀ (by linarith : 0 < Real.log (ℓ : ℝ))).mpr hlog_inv
  have hprod_rpow : (a ℓ) ^ (-q ℓ) *
        (RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0)) ^ (q ℓ) ≤
      2 * Real.exp 2 * u := by
    have ha_neg : (a ℓ) ^ (-q ℓ) = (a ℓ)⁻¹ ^ (q ℓ) := by
      rw [Real.rpow_neg ha_pos.le, Real.inv_rpow ha_pos.le]
    rw [ha_neg, ← Real.mul_rpow (inv_nonneg.mpr ha_pos.le) hscale_nn]
    have hquot_le : (a ℓ)⁻¹ * RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0) ≤
        Real.sqrt 2 * u := by
      calc (a ℓ)⁻¹ * RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0)
          ≤ (a ℓ)⁻¹ * (Real.sqrt 2 * Real.log (ℓ : ℝ) / Real.sqrt (macroLambda ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hscale_le (inv_nonneg.mpr ha_pos.le)
        _ = Real.sqrt 2 * u := by
            dsimp [a, u]
            have hsqlam_ne : Real.sqrt (macroLambda ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
            field_simp [hB_pos.ne', hsqlam_ne]
    have hsq2_pow : (Real.sqrt 2) ^ (q ℓ) ≤ 2 := by
      have h1 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
      have h2 : Real.sqrt 2 ≤ 2 := by
        have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        linarith
      calc (Real.sqrt 2) ^ (q ℓ) ≤ (Real.sqrt 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 hq_lt1.le
        _ = Real.sqrt 2 := Real.rpow_one _
        _ ≤ 2 := h2
    calc ((a ℓ)⁻¹ * RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0)) ^ (q ℓ)
        ≤ (Real.sqrt 2 * u) ^ (q ℓ) :=
          Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr ha_pos.le) hscale_nn) hquot_le hq_pos.le
      _ = (Real.sqrt 2) ^ (q ℓ) * u ^ (q ℓ) :=
          Real.mul_rpow (Real.sqrt_nonneg 2) hu_pos.le
      _ ≤ 2 * (Real.exp 2 * u) :=
          mul_le_mul hsq2_pow hu_rpow_le (Real.rpow_nonneg hu_pos.le _) zero_le_two
      _ = 2 * Real.exp 2 * u := by ring
  calc (a ℓ) ^ (-q ℓ) *
          (∫ ω, (RandomMultiplicative.criticalEnergy μ f (layerCutoff ℓ 0) ω) ^ (q ℓ) ∂μ)
      ≤ (a ℓ) ^ (-q ℓ) *
          (C_mom * (RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0)) ^ (q ℓ)) :=
        mul_le_mul_of_nonneg_left hmom_y0 (Real.rpow_nonneg ha_pos.le _)
    _ = C_mom * ((a ℓ) ^ (-q ℓ) *
          (RandomMultiplicative.criticalChaosScale (q ℓ) (layerCutoff ℓ 0)) ^ (q ℓ)) := by ring
    _ ≤ C_mom * (2 * Real.exp 2 * u) :=
        mul_le_mul_of_nonneg_left hprod_rpow hC_mom_pos.le
    _ = C_stop * u := by dsimp [C_stop]; ring

/-! ### Step 3: Consecutive-window Borel–Cantelli & clock bound (`main.tex:1277-1319`) -/

private lemma quadratic_clock_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1)
    {T₁ : ℝ} {G₁ : ℝ → ℝ} {c_min : ℝ}
    (hT₁_16 : 16 ≤ T₁) (hc_min : 0 < c_min)
    (hG₁_lb : ∀ t : ℝ, c_min ≤ G₁ t)
    (hG₁_ub : ∀ t ≥ T₁, G₁ t ≤ t ^ (3 / 2 : ℝ))
    (hB_sum : Summable (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / ((G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)))) :
    let B : ℕ → ℝ := fun ℓ ↦ (G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)
    ∃ C_clk > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ ℓ : ℕ in atTop,
      ∀ i ∈ macroGridIndices c₀ ℓ,
        primeQuadraticClock f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω ≤
          C_clk * (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) *
            ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) := by
  have := hf.isProbabilityMeasure
  intro B
  obtain ⟨C_win, hC_win_pos, hwin⟩ := lemma_windows_finset
  obtain ⟨C_stop, hC_stop_pos, hstop⟩ :=
    stopping_term_eventually_le hf hT₁_16 hc_min hG₁_lb hG₁_ub hB_sum
  obtain ⟨A_sm, C_sm, hC_sm_pos, _, hA_sm_tsum, hsm⟩ := lemma_smoothing hf hc₀
  let a : ℕ → ℝ := fun ℓ ↦ B ℓ / Real.sqrt (macroLambda ℓ : ℝ)
  let q : ℕ → ℝ := fun ℓ ↦ 1 - 1 / Real.log (ℓ : ℝ)
  let ℐ_fn : ℕ → Finset (Finset ℕ) := fun ℓ ↦
    (Finset.Icc 1 (macroJ ℓ)).image
      (fun k ↦ Finset.Icc k (min (k + macroWindowWidth ℓ - 1) (macroJ ℓ)))
  have hIcc_ne : ∀ ℓ : ℕ, (Finset.Icc 1 (macroJ ℓ)).Nonempty :=
    fun ℓ ↦ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_macroJ ℓ⟩⟩
  have hℐ_ne : ∀ ℓ : ℕ, (ℐ_fn ℓ).Nonempty := fun ℓ ↦ (hIcc_ne ℓ).image _
  let maxWin : ℕ → Ω → ℝ := fun ℓ ω ↦
    (Finset.Icc 1 (macroJ ℓ)).sup' (hIcc_ne ℓ)
      (fun k ↦ ∑ j ∈ Finset.Icc k (min (k + macroWindowWidth ℓ - 1) (macroJ ℓ)),
        macroLayerEnergy f ℓ j ω)
  let E_win : ℕ → Set Ω := fun ℓ ↦
    {ω | 10 * C_win * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) < maxWin ℓ ω}
  have hE_win_bound : ∀ᶠ ℓ : ℕ in atTop,
      1 ≤ B ℓ ∧
        μ.real (E_win ℓ) ≤ C_stop * (Real.log (ℓ : ℝ) / B ℓ) + (ℓ : ℝ) ^ (-(2 : ℝ)) := by
    filter_upwards [hstop, Filter.Ici_mem_atTop 28] with ℓ hst (hℓ28 : 28 ≤ ℓ)
    rcases hst with ⟨hq_ge, hq_lt1, ha_pos, hB_ge1, hst_bound⟩
    refine ⟨hB_ge1, ?_⟩
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
    have hq_pos : 0 < q ℓ := by linarith
    set s : ℝ := 2 * Real.log (ℓ : ℝ)
    have hs_nn : 0 ≤ s := mul_nonneg zero_le_two (Real.log_nonneg hℓ_ge1)
    have hℐ_props : ∀ I ∈ ℐ_fn ℓ,
        I ⊆ Finset.Icc 1 (macroJ ℓ) ∧ I.card ≤ macroWindowWidth ℓ := by
      intro I hI
      rcases Finset.mem_image.mp hI with ⟨k, hk, rfl⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
      have hK1 : 1 ≤ macroWindowWidth ℓ := one_le_macroWindowWidth ℓ
      refine ⟨fun j hj ↦ Finset.mem_Icc.mpr
        ⟨hk1.trans (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (min_le_right _ _)⟩, ?_⟩
      rw [Nat.card_Icc]
      have hmin_le : min (k + macroWindowWidth ℓ - 1) (macroJ ℓ) ≤
          k + macroWindowWidth ℓ - 1 := min_le_left _ _
      omega
    have hparam_le : (macroWindowWidth ℓ : ℝ) + Real.log ((ℐ_fn ℓ).card : ℝ) + s ≤
        10 * (ℓ : ℝ) := by
      have hK_le : (macroWindowWidth ℓ : ℝ) ≤ 3 * (ℓ : ℝ) := by
        rw [macroWindowWidth_apply]
        push_cast
        have : (28 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ28
        linarith
      have hcard_pos : (0 : ℝ) < ((ℐ_fn ℓ).card : ℝ) :=
        by exact_mod_cast Finset.card_pos.mpr (hℐ_ne ℓ)
      have hcard_le_J : (ℐ_fn ℓ).card ≤ macroJ ℓ := by
        calc (ℐ_fn ℓ).card ≤ (Finset.Icc 1 (macroJ ℓ)).card := Finset.card_image_le
          _ = macroJ ℓ := by simp [Nat.card_Icc]
      have hJ_le_lam : macroJ ℓ ≤ macroLambda (ℓ + 1) := by
        have h := macroTau0_add_macroJ ℓ
        omega
      have hlam_le_exp : (macroLambda (ℓ + 1) : ℝ) ≤ Real.exp ((ℓ : ℝ) + 2) := by
        have hb := (exp_le_macroLambda_and_le (ℓ + 1)).2
        have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((ℓ + 1 : ℕ) : ℝ) :=
          Real.one_le_exp (Nat.cast_nonneg _)
        calc (macroLambda (ℓ + 1) : ℝ) ≤ Real.exp ((ℓ + 1 : ℕ) : ℝ) + 1 := hb
          _ ≤ 2 * Real.exp ((ℓ + 1 : ℕ) : ℝ) := by linarith
          _ ≤ Real.exp 1 * Real.exp ((ℓ + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right he1_ge2 (Real.exp_pos _).le
          _ = Real.exp ((ℓ : ℝ) + 2) := by rw [← Real.exp_add]; push_cast; ring_nf
      have hlog_card : Real.log ((ℐ_fn ℓ).card : ℝ) ≤ 2 * (ℓ : ℝ) := by
        have hle_exp : ((ℐ_fn ℓ).card : ℝ) ≤ Real.exp ((ℓ : ℝ) + 2) :=
          ((Nat.cast_le.mpr (hcard_le_J.trans hJ_le_lam)).trans hlam_le_exp)
        have hlog1 := Real.log_le_log hcard_pos hle_exp
        rw [Real.log_exp] at hlog1
        have : (28 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ28
        linarith
      have hs_le : s ≤ 2 * (ℓ : ℝ) := by
        dsimp [s]
        linarith [Real.log_le_sub_one_of_pos hℓ_pos]
      linarith
    have hsup_eq : ∀ ω : Ω,
        (ℐ_fn ℓ).sup' (hℐ_ne ℓ)
          (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (layerCutoff ℓ (j - 1)) (layerCutoff ℓ j) ω) =
        maxWin ℓ ω := fun ω ↦ by
      dsimp [ℐ_fn, maxWin]
      rw [Finset.sup'_image]
      refine Finset.sup'_congr (hIcc_ne ℓ) rfl fun k _ ↦ ?_
      exact Finset.sum_congr rfl fun j _ ↦ (macroLayerEnergy_apply f ℓ j ω).symm
    have hsub_ev : E_win ℓ ⊆
        {ω | C_win * (a ℓ) * ((macroWindowWidth ℓ : ℝ) + Real.log ((ℐ_fn ℓ).card : ℝ) + s) <
          (ℐ_fn ℓ).sup' (hℐ_ne ℓ)
            (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (layerCutoff ℓ (j - 1)) (layerCutoff ℓ j) ω)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, hsup_eq ω]
      have hthr : C_win * (a ℓ) * ((macroWindowWidth ℓ : ℝ) + Real.log ((ℐ_fn ℓ).card : ℝ) + s) ≤
          10 * C_win * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) := by
        calc C_win * (a ℓ) * ((macroWindowWidth ℓ : ℝ) + Real.log ((ℐ_fn ℓ).card : ℝ) + s)
            ≤ C_win * (a ℓ) * (10 * (ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_left hparam_le (mul_nonneg hC_win_pos.le ha_pos.le)
          _ = 10 * C_win * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) := by dsimp [a]; ring
      exact hthr.trans_lt hω
    have hwin_ℓ := hwin hf (hℐ_ne ℓ) (by linarith [three_le_layerCutoff ℓ 0])
      (fun j _ ↦ layerCutoff_strictMono ℓ (Nat.lt_succ_self j))
      (one_le_macroWindowWidth ℓ) hℐ_props hq_pos hq_lt1 ha_pos hs_nn
    have hexp_s : Real.exp (-s) = (ℓ : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hℓ_pos]
      dsimp [s]
      congr 1; ring
    calc μ.real (E_win ℓ)
        ≤ a ℓ ^ (-q ℓ) *
            (∫ ω, (RandomMultiplicative.criticalEnergy μ f (layerCutoff ℓ 0) ω) ^ (q ℓ) ∂μ) +
            Real.exp (-s) := (measureReal_mono hsub_ev).trans hwin_ℓ
      _ ≤ C_stop * (Real.log (ℓ : ℝ) / B ℓ) + (ℓ : ℝ) ^ (-(2 : ℝ)) := by
          rw [hexp_s]
          exact add_le_add hst_bound le_rfl
  have hsumm_E : Summable (fun ℓ : ℕ ↦ μ.real (E_win ℓ)) := by
    have hdom : Summable (fun ℓ : ℕ ↦
        C_stop * (Real.log (ℓ : ℝ) / B ℓ) + (ℓ : ℝ) ^ (-(2 : ℝ))) :=
      (hB_sum.mul_left C_stop).add (Real.summable_nat_rpow.mpr (by norm_num))
    refine Summable.of_norm_bounded_eventually_nat hdom ?_
    filter_upwards [hE_win_bound] with ℓ hℓ
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hℓ.2
  have htsum_E : (∑' ℓ : ℕ, μ (E_win ℓ)) ≠ ∞ := by
    have heq : (fun ℓ : ℕ ↦ μ (E_win ℓ)) = fun ℓ : ℕ ↦ ENNReal.ofReal (μ.real (E_win ℓ)) :=
      funext fun ℓ ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [heq]
    exact hsumm_E.tsum_ofReal_ne_top
  have hB1_ev : ∀ᶠ ℓ : ℕ in atTop, 1 ≤ B ℓ := by
    filter_upwards [hE_win_bound] with ℓ hℓ; exact hℓ.1
  set C_clk : ℝ := C_sm * (10 * C_win + 1)
  refine ⟨C_clk, by dsimp [C_clk]; positivity, ?_⟩
  filter_upwards [ae_eventually_notMem htsum_E, ae_eventually_notMem hA_sm_tsum] with ω hω_win hω_sm
  filter_upwards [hω_win, hω_sm, hB1_ev, Filter.Ici_mem_atTop 1] with ℓ hnot_win hnot_sm hB1 hℓ1
  intro i hi
  have hxi_pos : (0 : ℝ) < (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) := by
    obtain ⟨hx_gt, _⟩ := (mem_macroGridIndices_iff hc₀.1).mp hi
    linarith [three_le_macroEndpoint ℓ]
  have hsm_i := hsm ℓ hnot_sm i hi
  have hwin_le : maxWin ℓ ω ≤
      10 * C_win * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) := not_lt.mp hnot_win
  have hinv_lam_le : 1 / (macroLambda ℓ : ℝ) ≤
      (ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ) := by
    have hlam1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
      have := two_mul_add_one_le_macroLambda ℓ
      exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
    have hsqlam_ge1 : 1 ≤ Real.sqrt (macroLambda ℓ : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam1
    have hsqlam_le : Real.sqrt (macroLambda ℓ : ℝ) ≤ (macroLambda ℓ : ℝ) := by
      calc Real.sqrt (macroLambda ℓ : ℝ)
          ≤ Real.sqrt (macroLambda ℓ : ℝ) * Real.sqrt (macroLambda ℓ : ℝ) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqlam_ge1
        _ = (macroLambda ℓ : ℝ) := Real.mul_self_sqrt (by positivity)
    have h1_le_ℓB : 1 ≤ (ℓ : ℝ) * B ℓ := by
      have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ1
      nlinarith
    calc 1 / (macroLambda ℓ : ℝ)
        ≤ 1 / Real.sqrt (macroLambda ℓ : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hsqlam_le
      _ ≤ ((ℓ : ℝ) * B ℓ) / Real.sqrt (macroLambda ℓ : ℝ) :=
          div_le_div_of_nonneg_right h1_le_ℓB (Real.sqrt_nonneg _)
  have hdiv_le : primeQuadraticClock f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω /
        (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
      C_clk * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) := by
    calc primeQuadraticClock f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω /
            (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
        ≤ C_sm * (maxWin ℓ ω + 1 / (macroLambda ℓ : ℝ)) := hsm_i
      _ ≤ C_sm * (10 * C_win * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) +
            ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hwin_le hinv_lam_le) hC_sm_pos.le
      _ = C_clk * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) := by dsimp [C_clk]; ring
  have hm := (div_le_iff₀ hxi_pos).mp hdiv_le
  linarith [show C_clk * ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) *
      (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) =
    C_clk * (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) *
      ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ)) by ring]

/-! ### Step 4: Stopped subgaussian concentration on sparse-grid points (`main.tex:1320-1357`) -/

private lemma grid_points_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1)
    {T₁ : ℝ} {G₁ : ℝ → ℝ} {c_min : ℝ}
    (hT₁_16 : 16 ≤ T₁) (hc_min : 0 < c_min)
    (hG₁_lb : ∀ t : ℝ, c_min ≤ G₁ t)
    (hG₁_ub : ∀ t ≥ T₁, G₁ t ≤ t ^ (3 / 2 : ℝ))
    (hB_sum : Summable (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / ((G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)))) :
    ∃ C_grid > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ ℓ : ℕ in atTop,
      ∀ i ∈ macroGridIndices c₀ ℓ,
        ‖RandomMultiplicative.partialSum f (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω‖ ≤
          C_grid * Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) *
            (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ) := by
  have := hf.isProbabilityMeasure
  let B : ℕ → ℝ := fun ℓ ↦ (G₁ (ℓ : ℝ)) ^ 2 / (ℓ : ℝ)
  obtain ⟨C_clk, hC_clk_pos, hclk_ae⟩ :=
    quadratic_clock_eventually_le hf hc₀ hT₁_16 hc_min hG₁_lb hG₁_ub hB_sum
  obtain ⟨C_neg, hC_neg_pos, hneg_ae⟩ := lemma_negligible hf hc₀
  obtain ⟨_, _, hlp⟩ := lemma_largest_prime hf
  set A_grid : ℝ := (4 + Real.log 2) / c₀ + 1
  have hA_grid_pos : 0 < A_grid := by
    dsimp [A_grid]
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc₀_pos : 0 < c₀ := hc₀.1
    positivity
  set D : ℝ := Real.sqrt (10 * C_clk * (A_grid + 2))
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let v_fn : ℕ → ℕ → ℝ := fun ℓ i ↦
    C_clk * (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) *
      ((ℓ : ℝ) * B ℓ / Real.sqrt (macroLambda ℓ : ℝ))
  let t_fn : ℕ → ℕ → ℝ := fun ℓ i ↦
    D * Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) *
      (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ)
  let F_sub : ℕ → Set Ω := fun ℓ ↦
    ⋃ i ∈ macroGridIndices c₀ ℓ,
      {ω | t_fn ℓ i < ‖primeMartingale f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω‖ ∧
        primeQuadraticClock f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω ≤ v_fn ℓ i}
  have hF_bound : ∀ᶠ ℓ : ℕ in atTop,
      μ.real (F_sub ℓ) ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
    filter_upwards [Filter.Ici_mem_atTop 1] with ℓ hℓ1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
    have hG₁_pos : 0 < G₁ (ℓ : ℝ) := hc_min.trans_le (hG₁_lb (ℓ : ℝ))
    have hlam_ge1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
      have := two_mul_add_one_le_macroLambda ℓ
      exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
    have hlam_pos : (0 : ℝ) < (macroLambda ℓ : ℝ) := by positivity
    have hℓB_eq : (ℓ : ℝ) * B ℓ = (G₁ (ℓ : ℝ)) ^ 2 := by
      dsimp [B]; exact mul_div_cancel₀ _ hℓ_pos.ne'
    have hbiUnion_le : ∀ (s : Finset ℕ) (Ev : ℕ → Set Ω),
        μ.real (⋃ i ∈ s, Ev i) ≤ ∑ i ∈ s, μ.real (Ev i) := by
      intro s Ev
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i₀ t hi₀ ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hi₀]
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
    have hterm_le : ∀ i ∈ macroGridIndices c₀ ℓ,
        μ.real {ω | t_fn ℓ i <
            ‖primeMartingale f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω‖ ∧
          primeQuadraticClock f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω ≤ v_fn ℓ i} ≤
          2 * Real.exp (-(A_grid + 2) * (macroLambda ℓ : ℝ)) := by
      intro i hi
      obtain ⟨hx_gt, _⟩ := (mem_macroGridIndices_iff hc₀.1).mp hi
      set xi : ℝ := (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
      have hxi_pos : 0 < xi := lt_of_lt_of_le (by linarith [three_le_macroEndpoint ℓ]) hx_gt.le
      have hv_pos : 0 < v_fn ℓ i := by
        dsimp [v_fn]; rw [hℓB_eq]; positivity
      have ht_pos : 0 < t_fn ℓ i := by
        dsimp [t_fn]; positivity
      have hsubg := measureReal_primeMartingale_gt_and_clock_le hf ℓ xi ht_pos hv_pos
      have hratio : -(t_fn ℓ i) ^ 2 / (10 * v_fn ℓ i) = -(A_grid + 2) * (macroLambda ℓ : ℝ) := by
        have hD_sq : D ^ 2 = 10 * C_clk * (A_grid + 2) :=
          Real.sq_sqrt (by positivity)
        have hlam_rpow : ((macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
            Real.sqrt (macroLambda ℓ : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ)) 2,
            ← Real.rpow_mul hlam_pos.le]
          norm_num
        have ht_sq : (t_fn ℓ i) ^ 2 =
            ((A_grid + 2) * (macroLambda ℓ : ℝ)) * (10 * v_fn ℓ i) := by
          dsimp [t_fn, v_fn]
          rw [hℓB_eq]
          have hxi_sq : (Real.sqrt xi) ^ 2 = xi := Real.sq_sqrt hxi_pos.le
          have hsqlam_pos : 0 < Real.sqrt (macroLambda ℓ : ℝ) := Real.sqrt_pos.mpr hlam_pos
          calc (D * Real.sqrt xi * (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ)) ^ 2
              = D ^ 2 * (Real.sqrt xi) ^ 2 * ((macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ)) ^ 2 *
                  (G₁ (ℓ : ℝ)) ^ 2 := by ring
            _ = (10 * C_clk * (A_grid + 2)) * xi * Real.sqrt (macroLambda ℓ : ℝ) *
                  (G₁ (ℓ : ℝ)) ^ 2 := by rw [hD_sq, hxi_sq, hlam_rpow]
            _ = ((A_grid + 2) * (macroLambda ℓ : ℝ)) *
                  (10 * (C_clk * xi * ((G₁ (ℓ : ℝ)) ^ 2 / Real.sqrt (macroLambda ℓ : ℝ)))) := by
                have hlam_eq_sq : (macroLambda ℓ : ℝ) =
                    Real.sqrt (macroLambda ℓ : ℝ) * Real.sqrt (macroLambda ℓ : ℝ) :=
                  (Real.mul_self_sqrt hlam_pos.le).symm
                have hcancel : Real.sqrt (macroLambda ℓ : ℝ) *
                    ((G₁ (ℓ : ℝ)) ^ 2 / Real.sqrt (macroLambda ℓ : ℝ)) = (G₁ (ℓ : ℝ)) ^ 2 :=
                  mul_div_cancel₀ _ hsqlam_pos.ne'
                calc (10 * C_clk * (A_grid + 2)) * xi * Real.sqrt (macroLambda ℓ : ℝ) *
                        (G₁ (ℓ : ℝ)) ^ 2
                    = (A_grid + 2) * Real.sqrt (macroLambda ℓ : ℝ) * 10 * C_clk * xi *
                        (Real.sqrt (macroLambda ℓ : ℝ) *
                          ((G₁ (ℓ : ℝ)) ^ 2 / Real.sqrt (macroLambda ℓ : ℝ))) := by
                      rw [hcancel]; ring
                  _ = (A_grid + 2) *
                        (Real.sqrt (macroLambda ℓ : ℝ) * Real.sqrt (macroLambda ℓ : ℝ)) *
                        (10 * (C_clk * xi *
                          ((G₁ (ℓ : ℝ)) ^ 2 / Real.sqrt (macroLambda ℓ : ℝ)))) := by ring
                  _ = ((A_grid + 2) * (macroLambda ℓ : ℝ)) *
                        (10 * (C_clk * xi *
                          ((G₁ (ℓ : ℝ)) ^ 2 / Real.sqrt (macroLambda ℓ : ℝ)))) := by
                      rw [← hlam_eq_sq]
        rw [neg_div, ht_sq, mul_div_cancel_right₀ _ (by positivity), neg_mul]
      rwa [hratio] at hsubg
    have hcard := card_macroGridIndices_le_exp_macroLambda hc₀.1 ℓ
    have hexp_decay : Real.exp (-2 * (macroLambda ℓ : ℝ)) ≤
        ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
      have hlam_ge_succ : ((ℓ + 1 : ℕ) : ℝ) ≤ (macroLambda ℓ : ℝ) := by
        have hb := (exp_le_macroLambda_and_le ℓ).1
        push_cast
        linarith [Real.add_one_le_exp (ℓ : ℝ)]
      have hpos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
      rw [Real.rpow_def_of_pos hpos]
      refine Real.exp_le_exp.mpr ?_
      have hlog_le : Real.log ((ℓ + 1 : ℕ) : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      nlinarith
    calc μ.real (F_sub ℓ)
        ≤ ∑ _i ∈ macroGridIndices c₀ ℓ,
            (2 * Real.exp (-(A_grid + 2) * (macroLambda ℓ : ℝ))) :=
          (hbiUnion_le _ _).trans (Finset.sum_le_sum hterm_le)
      _ = ((macroGridIndices c₀ ℓ).card : ℝ) *
            (2 * Real.exp (-(A_grid + 2) * (macroLambda ℓ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (A_grid * (macroLambda ℓ : ℝ)) *
            (2 * Real.exp (-(A_grid + 2) * (macroLambda ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * Real.exp (-2 * (macroLambda ℓ : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_decay zero_le_two
  have hsumm_F : Summable (fun ℓ : ℕ ↦ μ.real (F_sub ℓ)) := by
    have hdom : Summable (fun ℓ : ℕ ↦ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
      ((Real.summable_nat_rpow.mpr (by norm_num)).comp_injective (add_left_injective 1)).mul_left 2
    refine Summable.of_norm_bounded_eventually_nat hdom ?_
    filter_upwards [hF_bound] with ℓ hℓ
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  have htsum_F : (∑' ℓ : ℕ, μ (F_sub ℓ)) ≠ ∞ := by
    have heq : (fun ℓ : ℕ ↦ μ (F_sub ℓ)) = fun ℓ : ℕ ↦ ENNReal.ofReal (μ.real (F_sub ℓ)) :=
      funext fun ℓ ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [heq]
    exact hsumm_F.tsum_ofReal_ne_top
  set C_grid : ℝ := D + C_neg / c_min
  refine ⟨C_grid, by dsimp [C_grid]; positivity, ?_⟩
  filter_upwards [hclk_ae, hneg_ae, ae_eventually_notMem htsum_F] with ω hclk hneg hnotF
  filter_upwards [hclk, hneg, hnotF, Filter.Ici_mem_atTop 1] with ℓ hclk_ℓ hneg_ℓ hnotF_ℓ _
  intro i hi
  obtain ⟨hx_gt, hx_le⟩ := (mem_macroGridIndices_iff hc₀.1).mp hi
  set xi : ℝ := (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
  have hxi_pos : 0 < xi := lt_of_lt_of_le (by linarith [three_le_macroEndpoint ℓ]) hx_gt.le
  have hsqrt_pos : 0 < Real.sqrt xi := Real.sqrt_pos.mpr hxi_pos
  have hdecomp := (hlp ℓ hx_le).1 ω
  have hM_le : ‖primeMartingale f ℓ xi ω‖ ≤ t_fn ℓ i := by
    by_contra hgt
    push Not at hgt
    exact hnotF_ℓ (Set.mem_biUnion hi ⟨hgt, hclk_ℓ i hi⟩)
  have hneg_i := (div_le_iff₀ hsqrt_pos).mp (hneg_ℓ i hi)
  have hlam_ge1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
    have := two_mul_add_one_le_macroLambda ℓ
    exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
  have hlam_rpow_ge1 : 1 ≤ (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hlam_ge1 (by norm_num)
  have hinv_lam_le1 : 1 / (macroLambda ℓ : ℝ) ≤ 1 :=
    div_le_one_of_le₀ hlam_ge1 (by positivity)
  have hG₁_ratio : 1 ≤ G₁ (ℓ : ℝ) / c_min := (one_le_div hc_min).mpr (hG₁_lb (ℓ : ℝ))
  have hneg_absorb : (C_neg / (macroLambda ℓ : ℝ)) * Real.sqrt xi ≤
      (C_neg / c_min) * Real.sqrt xi * (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ) := by
    calc (C_neg / (macroLambda ℓ : ℝ)) * Real.sqrt xi
        = C_neg * Real.sqrt xi * (1 / (macroLambda ℓ : ℝ)) := by ring
      _ ≤ C_neg * Real.sqrt xi * 1 :=
          mul_le_mul_of_nonneg_left hinv_lam_le1 (by positivity)
      _ ≤ C_neg * Real.sqrt xi *
            ((macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * (G₁ (ℓ : ℝ) / c_min)) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hlam_rpow_ge1 hG₁_ratio)
            (by positivity)
      _ = (C_neg / c_min) * Real.sqrt xi * (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ) := by
          ring
  calc ‖RandomMultiplicative.partialSum f xi ω‖
      = ‖(RandomMultiplicative.smoothSum f xi (layerCutoff ℓ 0) ω +
            primeRemainder f ℓ xi ω) + primeMartingale f ℓ xi ω‖ := by
        rw [hdecomp]; congr 1; ring
    _ ≤ (‖RandomMultiplicative.smoothSum f xi (layerCutoff ℓ 0) ω‖ +
          ‖primeRemainder f ℓ xi ω‖) + ‖primeMartingale f ℓ xi ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C_neg / (macroLambda ℓ : ℝ)) * Real.sqrt xi + t_fn ℓ i :=
        add_le_add hneg_i hM_le
    _ ≤ (C_neg / c_min) * Real.sqrt xi * (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ) +
          D * Real.sqrt xi * (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ) :=
        add_le_add hneg_absorb le_rfl
    _ = C_grid * Real.sqrt xi * (macroLambda ℓ : ℝ) ^ (1 / 4 : ℝ) * G₁ (ℓ : ℝ) := by
        dsimp [C_grid]; ring

/-! ### Step 5: Deterministic sparse-grid & macroblock geometry (`main.tex:1359-1390`) -/

private lemma sparseGridPoint_mono {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Monotone (RandomMultiplicative.sparseGridPoint c₀) := fun i j hij ↦ by
  rw [RandomMultiplicative.sparseGridPoint_def, RandomMultiplicative.sparseGridPoint_def]
  exact Nat.floor_mono (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr hij) hc₀.le))

private lemma sparseGridPoint_tendsto_atTop {c₀ : ℝ} (hc₀ : 0 < c₀) :
    Tendsto (fun i : ℕ ↦ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)) atTop atTop := by
  have hexp : Tendsto (fun i : ℕ ↦ Real.exp ((i : ℝ) ^ c₀) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1)
      (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hc₀).comp tendsto_natCast_atTop_atTop))
  refine tendsto_atTop_mono (fun i ↦ ?_) hexp
  rw [RandomMultiplicative.sparseGridPoint_def]
  exact (Nat.sub_one_lt_floor _).le

private lemma rpow_add_one_le {u c₀ : ℝ} (hu : 0 ≤ u) (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) :
    (u + 1) ^ c₀ ≤ u ^ c₀ + 1 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow hc₀.1.ne']
  · set s : ℝ := u + 1
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have h1 : u / s ≤ (u / s) ^ c₀ := by
      have hp : 0 < u / s := div_pos hu_pos hs_pos
      have hle1 : u / s ≤ 1 := (div_le_one hs_pos).mpr (by dsimp [s]; linarith)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hle1 hc₀.2.le
    have h2 : 1 / s ≤ (1 / s) ^ c₀ := by
      have hp : 0 < 1 / s := one_div_pos.mpr hs_pos
      have hle1 : 1 / s ≤ 1 := (div_le_one hs_pos).mpr (by dsimp [s]; linarith)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hle1 hc₀.2.le
    have hsum : 1 ≤ (u ^ c₀ + 1) / s ^ c₀ := by
      have hadd := add_le_add h1 h2
      have hlhs : u / s + 1 / s = 1 := by
        rw [← add_div]; exact div_self hs_pos.ne'
      rw [hlhs, Real.div_rpow hu_pos.le hs_pos.le, Real.div_rpow zero_le_one hs_pos.le,
        Real.one_rpow, ← add_div] at hadd
      exact hadd
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hs_pos c₀)).mp hsum |>.trans_eq' (one_mul _)

private lemma sparseGridPoint_le_five_mul_pred {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1)
    {i : ℕ} (hi2 : 2 ≤ i) :
    (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
      5 * (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) := by
  have hexp_step : (i : ℝ) ^ c₀ ≤ ((i - 1 : ℕ) : ℝ) ^ c₀ + 1 := by
    have hi_eq : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hi_eq]
    exact rpow_add_one_le (Nat.cast_nonneg (i - 1)) hc₀
  have hy_step : Real.exp ((i : ℝ) ^ c₀) ≤ 3 * Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) := by
    calc Real.exp ((i : ℝ) ^ c₀)
        ≤ Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀ + 1) := Real.exp_le_exp.mpr hexp_step
      _ = Real.exp 1 * Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) := by rw [add_comm, Real.exp_add]
      _ ≤ 3 * Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) :=
          mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num))
            (Real.exp_pos _).le
  have hprev_ge2 : (2 : ℝ) ≤ (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) := by
    have him1 : 1 ≤ i - 1 := by omega
    have h1 : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) ^ c₀ :=
      Real.one_le_rpow (Nat.one_le_cast.mpr him1) hc₀.1.le
    have h2 : (2 : ℝ) ≤ Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr h1)
    rw [RandomMultiplicative.sparseGridPoint_def]
    exact_mod_cast (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by exact_mod_cast h2)
  have hy_prev_lt : Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) ≤
      (3 / 2 : ℝ) * (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) := by
    have hlt : Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) <
        (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) + 1 := by
      rw [RandomMultiplicative.sparseGridPoint_def]
      exact Nat.lt_floor_add_one _
    linarith
  have hcur_le : (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤ Real.exp ((i : ℝ) ^ c₀) := by
    rw [RandomMultiplicative.sparseGridPoint_def]
    exact Nat.floor_le (Real.exp_pos _).le
  linarith

private lemma five_mul_macroEndpoint_pred_lt {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) :
    5 * macroEndpoint (ℓ - 1) < macroEndpoint ℓ := by
  have hlam_step : macroLambda (ℓ - 1) + 1 ≤ macroLambda ℓ := by
    have hb_prev := (exp_le_macroLambda_and_le (ℓ - 1)).2
    have hb_cur := (exp_le_macroLambda_and_le ℓ).1
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_prev_ge2 : (2 : ℝ) ≤ Real.exp ((ℓ - 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ ℓ - 1 by omega)
      exact he_gt2.le.trans (Real.exp_le_exp.mpr h1)
    have hexp_cur_eq : Real.exp (ℓ : ℝ) = Real.exp 1 * Real.exp ((ℓ - 1 : ℕ) : ℝ) := by
      rw [← Real.exp_add]
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hgap : (macroLambda (ℓ - 1) : ℝ) + 1 < (macroLambda ℓ : ℝ) := by
      rw [hexp_cur_eq] at hb_cur
      nlinarith
    have hnat_lt : macroLambda (ℓ - 1) < macroLambda ℓ := by
      exact_mod_cast (by linarith : (macroLambda (ℓ - 1) : ℝ) < (macroLambda ℓ : ℝ))
    omega
  have hexp_lam_step : 2 * Real.exp (macroLambda (ℓ - 1) : ℝ) ≤
      Real.exp (macroLambda ℓ : ℝ) := by
    have hcast : (macroLambda (ℓ - 1) : ℝ) + 1 ≤ (macroLambda ℓ : ℝ) := by
      exact_mod_cast hlam_step
    have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc 2 * Real.exp (macroLambda (ℓ - 1) : ℝ)
        ≤ Real.exp 1 * Real.exp (macroLambda (ℓ - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right he_ge2 (Real.exp_pos _).le
      _ = Real.exp ((macroLambda (ℓ - 1) : ℝ) + 1) := by rw [add_comm, Real.exp_add]
      _ ≤ Real.exp (macroLambda ℓ : ℝ) := Real.exp_le_exp.mpr hcast
  have hX_sq : (macroEndpoint (ℓ - 1)) ^ 2 ≤ macroEndpoint ℓ := by
    rw [macroEndpoint_apply, macroEndpoint_apply, ← Real.exp_nat_mul]
    push_cast
    exact Real.exp_le_exp.mpr hexp_lam_step
  have hX_gt5 : 5 < macroEndpoint (ℓ - 1) := by
    rw [macroEndpoint_apply]
    have hlam_ge3 : (3 : ℝ) ≤ (macroLambda (ℓ - 1) : ℝ) := by
      have := two_mul_add_one_le_macroLambda (ℓ - 1)
      exact_mod_cast (show 3 ≤ macroLambda (ℓ - 1) by omega)
    have h1 : (4 : ℝ) ≤ Real.exp (macroLambda (ℓ - 1) : ℝ) := by
      linarith [Real.add_one_le_exp (macroLambda (ℓ - 1) : ℝ)]
    have h2 : (5 : ℝ) < Real.exp 4 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he1 zero_le_two (by omega)
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact h2.trans_le (Real.exp_le_exp.mpr h1)
  nlinarith

/-! ### Main Theorem 1.1 (`theorem_main`, `main.tex:82-94`) -/

/-- **Almost sure upper bound for partial sums of random multiplicative functions (Theorem 1.1,
`main.tex:82-94`).** Let `G : ℝ → ℝ` be positive on `[3, ∞)`, eventually nondecreasing, and satisfy
`∑_{ℓ ≥ 3} ℓ log ℓ / G(ℓ)² < ∞`. For any Steinhaus or Rademacher random multiplicative function `f`
under `μ`, there exists a deterministic constant `C > 0` (independent of `ω`) such that almost
surely as `x → +∞`, `‖M_f(x)(ω)‖ ≤ C √x (log₂ x)^{1/4} G(log₃ x)`. -/
theorem theorem_main {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {G : ℝ → ℝ} (hG_pos : ∀ t ≥ 3, 0 < G t)
    (hG_mono : ∃ T₀ ≥ 3, MonotoneOn G (Set.Ici T₀))
    (hG_sum : Summable (fun ℓ : ℕ ↦
      if 3 ≤ ℓ then (ℓ : ℝ) * Real.log (ℓ : ℝ) / (G (ℓ : ℝ)) ^ 2 else 0)) :
    ∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ x : ℝ in atTop,
      ‖RandomMultiplicative.partialSum f x ω‖ ≤
        C * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := by
  have := hf.isProbabilityMeasure
  obtain ⟨T₀, hT₀3, hG_mono_T₀⟩ := hG_mono
  obtain ⟨T₁, G₁, c_min, hT₁_16, hc_min_pos, hG₁_mono, hG₁_lb, hG₁_ub, hB_sum⟩ :=
    truncatedG_reduction hG_pos hT₀3 hG_mono_T₀ hG_sum
  let c₀ : ℝ := RandomMultiplicative.sparseGridExp 1
  have hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨RandomMultiplicative.sparseGridExp_pos zero_lt_one,
      RandomMultiplicative.sparseGridExp_lt_one zero_lt_one⟩
  obtain ⟨C_grid, hC_grid_pos, hgrid_ae⟩ :=
    grid_points_eventually_le hf hc₀ hT₁_16 hc_min_pos hG₁_lb (fun t ht ↦ (hG₁_ub t ht).2) hB_sum
  have hinterp_ae := hf.sparseGrid_interpolation_at (A := 1) zero_lt_one
  set C_final : ℝ := C_grid + Real.sqrt 5 / c_min
  refine ⟨C_final, by dsimp [C_final]; positivity, ?_⟩
  filter_upwards [hgrid_ae, hinterp_ae] with ω hgrid_ω hinterp_ω
  obtain ⟨L_ω, hL_ω⟩ := Filter.eventually_atTop.mp hgrid_ω
  obtain ⟨I_ω, hI_ω⟩ := Filter.eventually_atTop.mp hinterp_ω
  set L_thr : ℕ := max L_ω 2 + 1
  set I_thr : ℕ := max I_ω 2
  set X_thr : ℝ := max (max (macroEndpoint L_thr)
      (RandomMultiplicative.sparseGridPoint c₀ I_thr : ℝ))
    (Real.exp (Real.exp (Real.exp T₁)))
  filter_upwards [Filter.Ioi_mem_atTop X_thr] with x (hx : X_thr < x)
  classical
  have hx_gt_Xthr : macroEndpoint L_thr < x :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx
  have hx_gt_grid : (RandomMultiplicative.sparseGridPoint c₀ I_thr : ℝ) < x :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hx
  have hx_gt_exp3 : Real.exp (Real.exp (Real.exp T₁)) < x :=
    (le_max_right _ _).trans_lt hx
  have hx_gt3 : 3 < x := (three_le_macroEndpoint L_thr).trans_lt hx_gt_Xthr
  have hx_pos : 0 < x := by linarith
  -- 1. Locate the sparse-grid interval `(x_{i-1}, x_i]` containing `x`
  have hex_i : ∃ k : ℕ, x ≤ (RandomMultiplicative.sparseGridPoint c₀ k : ℝ) :=
    ((sparseGridPoint_tendsto_atTop hc₀.1).eventually (eventually_ge_atTop x)).exists
  set i : ℕ := Nat.find hex_i
  have hxi_ge : x ≤ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) := Nat.find_spec hex_i
  have hI_lt_i : I_thr < i := by
    by_contra hle
    push Not at hle
    have hmono : (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
        (RandomMultiplicative.sparseGridPoint c₀ I_thr : ℝ) :=
      Nat.cast_le.mpr (sparseGridPoint_mono hc₀.1 hle)
    linarith
  have hi2 : 2 ≤ i := by dsimp [I_thr] at hI_lt_i; omega
  have hi_Iω : I_ω ≤ i := by dsimp [I_thr] at hI_lt_i; omega
  have hxim1_lt : (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) < x :=
    not_le.mp (Nat.find_min hex_i (by omega))
  -- 2. Locate the macroblock `(X_ℓ, X_{ℓ+1}]` containing `x`
  have hex_m : ∃ k : ℕ, x ≤ macroEndpoint k := by
    refine ⟨⌈x⌉₊, ?_⟩
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (⌈x⌉₊ : ℝ) ≤ (macroLambda ⌈x⌉₊ : ℝ) := by
      linarith [(exp_le_macroLambda_and_le ⌈x⌉₊).1, Real.add_one_le_exp (⌈x⌉₊ : ℝ)]
    have h3 : (macroLambda ⌈x⌉₊ : ℝ) ≤ macroEndpoint ⌈x⌉₊ := by
      rw [macroEndpoint_apply]
      have ha : (macroLambda ⌈x⌉₊ : ℝ) ≤ Real.exp (macroLambda ⌈x⌉₊ : ℝ) := by
        linarith [Real.add_one_le_exp (macroLambda ⌈x⌉₊ : ℝ)]
      have hb : Real.exp (macroLambda ⌈x⌉₊ : ℝ) ≤
          Real.exp (Real.exp (macroLambda ⌈x⌉₊ : ℝ)) := by
        linarith [Real.add_one_le_exp (Real.exp (macroLambda ⌈x⌉₊ : ℝ))]
      linarith
    linarith
  set m : ℕ := Nat.find hex_m
  have hXm_ge : x ≤ macroEndpoint m := Nat.find_spec hex_m
  have hL_lt_m : L_thr < m := by
    by_contra hle
    push Not at hle
    have hmono : macroEndpoint m ≤ macroEndpoint L_thr := by
      rw [macroEndpoint_apply, macroEndpoint_apply]
      exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Nat.cast_le.mpr (macroLambda_mono hle)))
    linarith
  set ℓ : ℕ := m - 1
  have hm_eq : ℓ + 1 = m := by dsimp [ℓ, L_thr] at hL_lt_m ⊢; omega
  have hX_lt : macroEndpoint ℓ < x := not_le.mp (Nat.find_min hex_m (by omega))
  have hX_ge : x ≤ macroEndpoint (ℓ + 1) := by rwa [hm_eq]
  have hℓ_ge_Lthr : L_thr ≤ ℓ := by dsimp [ℓ] at *; omega
  have hℓ2 : 2 ≤ ℓ := by dsimp [L_thr] at hℓ_ge_Lthr; omega
  have hℓ_prev_Lω : L_ω ≤ ℓ - 1 := by dsimp [L_thr] at hℓ_ge_Lthr; omega
  -- 3. Check `x_{i-1} > X_{ℓ-1}` using `x_i ≤ 5 x_{i-1}` and `5 X_{ℓ-1} < X_ℓ`
  have hxi_le_5prev : (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
      5 * (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) :=
    sparseGridPoint_le_five_mul_pred hc₀ hi2
  have h5X_lt : 5 * macroEndpoint (ℓ - 1) < macroEndpoint ℓ :=
    five_mul_macroEndpoint_pred_lt hℓ2
  have hprev_gt_Xprev : macroEndpoint (ℓ - 1) <
      (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) := by linarith
  -- 4. Bound `‖M_f(x_{i-1})(ω)‖` via `r ∈ {ℓ - 1, ℓ}`
  have hlog2_gt_lam : (macroLambda ℓ : ℝ) < log2 x := by
    have h1 : Real.exp (macroLambda ℓ : ℝ) < Real.log x := by
      have hX_lt' : Real.exp (Real.exp (macroLambda ℓ : ℝ)) < x := by
        rwa [← macroEndpoint_apply]
      have h := Real.log_lt_log (Real.exp_pos _) hX_lt'
      simpa using h
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    simpa [log2_apply] using h2
  have hlog2_ge1 : 1 ≤ log2 x := by
    have := two_mul_add_one_le_macroLambda ℓ
    have hlam1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) :=
      by exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
    linarith
  have hlog3_gt_ℓ : (ℓ : ℝ) < log3 x := by
    have hexp_le := (exp_le_macroLambda_and_le ℓ).1
    have hexp_lt : Real.exp (ℓ : ℝ) < log2 x := hexp_le.trans_lt hlog2_gt_lam
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
    simpa [log3_apply] using h
  have hlog3_ge_T₁ : T₁ ≤ log3 x := by
    have h1 : Real.exp (Real.exp T₁) < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos _) hx_gt_exp3
      simpa using h
    have h2 : Real.exp T₁ < log2 x := by
      have h := Real.log_lt_log (Real.exp_pos _) h1
      simpa [log2_apply] using h
    have h3 := Real.log_lt_log (Real.exp_pos _) h2
    rw [Real.log_exp, ← log3_apply] at h3
    exact h3.le
  have hG₁_le_G : G₁ (log3 x) ≤ G (log3 x) := (hG₁_ub (log3 x) hlog3_ge_T₁).1
  have hG_pos_x : 0 < G (log3 x) := hc_min_pos.trans_le ((hG₁_lb (log3 x)).trans hG₁_le_G)
  have hprev_bound : ‖RandomMultiplicative.partialSum f
        (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖ ≤
      C_grid * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := by
    have hprev_apply : ∀ r : ℕ, L_ω ≤ r → r ≤ ℓ →
        i - 1 ∈ macroGridIndices c₀ r →
        ‖RandomMultiplicative.partialSum f
            (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖ ≤
          C_grid * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := by
      intro r hrL hrℓ hmem
      have hg := hL_ω r hrL (i - 1) hmem
      have hsq_le : Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ≤
          Real.sqrt x := Real.sqrt_le_sqrt hxim1_lt.le
      have hlam_r_le : (macroLambda r : ℝ) ≤ log2 x :=
        (Nat.cast_le.mpr (macroLambda_mono hrℓ)).trans hlog2_gt_lam.le
      have hrpow_le : (macroLambda r : ℝ) ^ (1 / 4 : ℝ) ≤ (log2 x) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hlam_r_le (by norm_num)
      have hG_r_le : G₁ (r : ℝ) ≤ G (log3 x) := by
        have hr_le_log3 : (r : ℝ) ≤ log3 x :=
          (Nat.cast_le.mpr hrℓ).trans hlog3_gt_ℓ.le
        exact (hG₁_mono hr_le_log3).trans hG₁_le_G
      have hG_r_nn : 0 ≤ G₁ (r : ℝ) := hc_min_pos.le.trans (hG₁_lb (r : ℝ))
      calc ‖RandomMultiplicative.partialSum f
              (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖
          ≤ C_grid * Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) *
              (macroLambda r : ℝ) ^ (1 / 4 : ℝ) * G₁ (r : ℝ) := hg
        _ ≤ C_grid * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := by
            have h1 : C_grid * Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ≤
                C_grid * Real.sqrt x :=
              mul_le_mul_of_nonneg_left hsq_le hC_grid_pos.le
            have h2 : C_grid * Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) *
                  (macroLambda r : ℝ) ^ (1 / 4 : ℝ) ≤
                C_grid * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) :=
              mul_le_mul h1 hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
            exact mul_le_mul h2 hG_r_le hG_r_nn (by positivity)
    by_cases hle_Xℓ : (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ≤ macroEndpoint ℓ
    · refine hprev_apply (ℓ - 1) hℓ_prev_Lω (Nat.sub_le ℓ 1) ?_
      rw [mem_macroGridIndices_iff hc₀.1, show ℓ - 1 + 1 = ℓ by omega]
      exact ⟨hprev_gt_Xprev, hle_Xℓ⟩
    · push Not at hle_Xℓ
      refine hprev_apply ℓ (by omega) le_rfl ?_
      rw [mem_macroGridIndices_iff hc₀.1]
      exact ⟨hle_Xℓ, hxim1_lt.le.trans hX_ge⟩
  -- 5. Bound interpolation error `‖M_f(x)(ω) - M_f(x_{i-1})(ω)‖`
  have hinterp_x := hI_ω i hi_Iω x hxim1_lt hxi_ge
  rw [Real.rpow_one] at hinterp_x
  have hxi_le_5x : (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤ 5 * x :=
    hxi_le_5prev.trans (by linarith)
  have hlog_xi_ge1 : 1 ≤ Real.log (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) := by
    have he_le : Real.exp 1 ≤ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (hx_gt3.le.trans hxi_ge)
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) he_le)).mpr he_le
  have herr_bound : Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) /
        Real.log (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
      (Real.sqrt 5 / c_min) * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := by
    have hsq_xi : Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
        Real.sqrt 5 * Real.sqrt x := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt hxi_le_5x
    have hrpow_ge1 : 1 ≤ (log2 x) ^ (1 / 4 : ℝ) := Real.one_le_rpow hlog2_ge1 (by norm_num)
    have hG_ratio : 1 ≤ G (log3 x) / c_min :=
      (one_le_div hc_min_pos).mpr ((hG₁_lb (log3 x)).trans hG₁_le_G)
    calc Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) /
            Real.log (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
        ≤ Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one hlog_xi_ge1
      _ ≤ Real.sqrt 5 * Real.sqrt x * 1 := by linarith
      _ ≤ Real.sqrt 5 * Real.sqrt x *
            ((log2 x) ^ (1 / 4 : ℝ) * (G (log3 x) / c_min)) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hrpow_ge1 hG_ratio)
            (by positivity)
      _ = (Real.sqrt 5 / c_min) * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := by ring
  calc ‖RandomMultiplicative.partialSum f x ω‖
      = ‖(RandomMultiplicative.partialSum f x ω -
            RandomMultiplicative.partialSum f
              (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω) +
          RandomMultiplicative.partialSum f
            (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖ := by
        congr 1; abel
    _ ≤ ‖RandomMultiplicative.partialSum f x ω -
            RandomMultiplicative.partialSum f
              (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖ +
          ‖RandomMultiplicative.partialSum f
            (RandomMultiplicative.sparseGridPoint c₀ (i - 1) : ℝ) ω‖ := norm_add_le _ _
    _ ≤ (Real.sqrt 5 / c_min) * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) +
          C_grid * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) :=
        add_le_add (hinterp_x.trans herr_bound) hprev_bound
    _ = C_final * Real.sqrt x * (log2 x) ^ (1 / 4 : ℝ) * G (log3 x) := by
        dsimp [C_final]; ring

end Papers.arxiv_2608_21354

end
