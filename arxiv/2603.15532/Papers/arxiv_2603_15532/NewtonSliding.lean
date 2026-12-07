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

public import Papers.arxiv_2603_15532.NewtonDiagram

/-!
# Sliding Invariance of Order and Newton Polygons (Subsection 2.1, Lemma 2.2)

Formalizes Lemma 2.2 (`\label{lemma-sliding}`) of Phi-Dung Hoang and Hong-Duc Nguyen,
*On the separation Łojasiewicz exponents of real analytic sets in the real plane*
(`arXiv:2603.15532v2`, lines 162–175):

1. **Leading term extraction & sliding step coefficient (`pow_single_add_spec`,
   `puiseuxCoeff_substPuiseux_sliding_step`)**: for $\psi = \phi + c y^\rho + o(\rho)$ with
   $\rho \ge \tan \theta_{E_1} > 0$, all coefficients of $f(\psi(y), y)$ strictly below
   $h_1 = \mathrm{ord}\,f(\phi(y), y)$ vanish, and the coefficient at $h_1$ is
   $\mathcal{E}_{E_1}(c)$ when $\rho = \tan \theta_{E_1}$ and $c_{0, h_1}$ when
   $\rho > \tan \theta_{E_1}$.
2. **Lemma 2.2(i) (`lemma_sliding_part1`)**: if $\tan \theta_{E_1} < \rho$ or
   ($\tan \theta_{E_1} = \rho$ and $\mathcal{E}_{E_1}(c) \ne 0$), then
   $\mathrm{ord}\,f(\psi(y), y) = \mathrm{ord}\,f(\phi(y), y)$ and
   $\mathbb{P}(f, \psi) = \mathbb{P}(f, \phi)$.
3. **Lemma 2.2(ii) (`lemma_sliding_part2`)**: if $\tan \theta_{E_1} = \rho$ and
   $\mathcal{E}_{E_1}(c) = 0$, then $\mathrm{ord}\,f(\phi(y), y) < \mathrm{ord}\,f(\psi(y), y)$.

## Main declarations

* `Papers.«arxiv-2603.15532».pow_single_add_spec`
* `Papers.«arxiv-2603.15532».puiseuxCoeff_substPuiseux_sliding_step`
* `Papers.«arxiv-2603.15532».lemma_sliding_part1`
* `Papers.«arxiv-2603.15532».lemma_sliding_part2`

## Source correspondence

* `Separation_Loj_8.tex`, Subsection `\label{subsection-key-lemmas}`
  (lines 162–175):
  - Lemma `\label{lemma-sliding}`: `lemma_sliding_part1`, `lemma_sliding_part2`.
-/

@[expose] public section

open Filter HahnSeries Metric Set Topology
open scoped Pointwise Polynomial

namespace Papers.arxiv_2603_15532

/-- Helper: extracting the leading term of `(single ℂ ρ c + o_ρ) ^ k` when `ord o_ρ > ρ`. -/
theorem pow_single_add_spec {ρ : ℚ} (c : ℂ) {o_ρ : PuiseuxSeries}
    (ho : (ρ : WithTop ℚ) < puiseuxOrder o_ρ) (k : ℕ) :
    ∃ R : PuiseuxSeries,
      ((k : ℚ) * ρ : WithTop ℚ) < puiseuxOrder R ∧
        (TauCeti.puiseuxField.single ℂ ρ c + o_ρ) ^ k =
          TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k) + R := by
  induction k with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    ext r; simp [puiseuxCoeff_def, HahnSeries.coeff_one]
  | succ k ih =>
    obtain ⟨R, hR_ord, hR_eq⟩ := ih
    set s := TauCeti.puiseuxField.single ℂ ρ c
    have hs_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder s := by
      by_cases hc0 : c = 0
      · rw [coe_le_puiseuxOrder_iff]; intro r _
        simp [s, hc0, puiseuxCoeff_def, TauCeti.puiseuxField.coe_single]
      · rw [puiseuxOrder_single ρ hc0]
    have hR_ge : ((k : ℚ) * ρ : WithTop ℚ) ≤ puiseuxOrder R := hR_ord.le
    have hsk_ge : ((k : ℚ) * ρ : WithTop ℚ) ≤
        puiseuxOrder (TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k)) := by
      rw [← WithTop.coe_mul]
      by_cases hck : c ^ k = 0
      · rw [coe_le_puiseuxOrder_iff]; intro r _
        simp [hck, puiseuxCoeff_def, TauCeti.puiseuxField.coe_single]
      · rw [puiseuxOrder_single _ hck]
    have hsucc_eq : (((k + 1 : ℕ) : ℚ) * ρ : WithTop ℚ) =
        (((k : ℚ) * ρ + ρ : ℚ) : WithTop ℚ) := by
      rw [← WithTop.coe_mul]
      congr 1; push_cast; ring
    let R' := TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k) * o_ρ + R * s + R * o_ρ
    refine ⟨R', ?_, ?_⟩
    · refine lt_of_lt_of_le ?_ (min_le_puiseuxOrder_add _ _)
      refine lt_min ?_ ?_
      · refine lt_of_lt_of_le ?_ (min_le_puiseuxOrder_add _ _)
        refine lt_min ?_ ?_
        · rw [puiseuxOrder_mul, hsucc_eq, WithTop.coe_add]
          exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hsk_ge ho
        · rw [puiseuxOrder_mul, hsucc_eq, WithTop.coe_add]
          exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hR_ord hs_ge
      · rw [puiseuxOrder_mul, hsucc_eq, WithTop.coe_add]
        exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hR_ord ho.le
    · rw [pow_succ, hR_eq]
      have hmul_single : TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k) * s =
          TauCeti.puiseuxField.single ℂ (((k + 1 : ℕ) : ℚ) * ρ) (c ^ (k + 1)) := by
        ext r
        dsimp only [s]
        rw [puiseuxCoeff_def, puiseuxCoeff_def, Subalgebra.coe_mul,
          TauCeti.puiseuxField.coe_single, TauCeti.puiseuxField.coe_single,
          TauCeti.puiseuxField.coe_single, HahnSeries.coeff_mul_single,
          HahnSeries.coeff_single, HahnSeries.coeff_single, pow_succ]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; rw [Nat.cast_add, Nat.cast_one]; linarith
        · exfalso; apply h1; rw [Nat.cast_add, Nat.cast_one] at h2; linarith
        · simp
      dsimp only [R']
      calc (TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k) + R) * (s + o_ρ)
          = TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k) * s +
              (TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k) * o_ρ + R * s + R * o_ρ) := by
            ring
        _ = TauCeti.puiseuxField.single ℂ (((k + 1 : ℕ) : ℚ) * ρ) (c ^ (k + 1)) +
              (TauCeti.puiseuxField.single ℂ ((k : ℚ) * ρ) (c ^ k) * o_ρ + R * s + R * o_ρ) := by
            rw [hmul_single]

/-- **Coefficient of $y^{h_1}$ in $f(\psi(y), y)$ along a step of slope
$\rho \ge \tan\theta_{E_1}$**:
for $\psi = \phi + c y^\rho + o(\rho)$ with $\rho \ge \tan\theta_{E_1} > 0$, all coefficients of
$f(\psi(y), y)$ strictly below $h_1$ vanish, and the coefficient at $h_1$ is
$\mathcal{E}_{E_1}(c)$ when $\rho = \tan\theta_{E_1}$ and $c_{0, h_1}$ when
$\rho > \tan\theta_{E_1}$. -/
theorem puiseuxCoeff_substPuiseux_sliding_step {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) {ϕ o_ρ : PuiseuxSeries}
    (hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ) {h₁ : ℚ}
    (hh₁ : puiseuxOrder (substPuiseux f ϕ) = h₁) {c : ℂ} {ρ : ℚ}
    (hρ_ge : newtonEdgeSlope f ϕ m ≤ ρ) (ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ) :
    let ψ := ϕ + TauCeti.puiseuxField.single ℂ ρ c + o_ρ
    (∀ q < h₁, puiseuxCoeff (substPuiseux f ψ) q = 0) ∧
      puiseuxCoeff (substPuiseux f ψ) h₁ =
        if newtonEdgeSlope f ϕ m = ρ then (newtonEdgePoly f ϕ m).eval c
        else newtonDotCoeff f ϕ 0 h₁ := by
  intro ψ
  obtain ⟨hs_hm, hs_pos, hdot_ge, hdot_gt, _⟩ := newtonEdgeSlope_spec hf hf0 hh₁
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hs_pos hρ_ge
  let Δ := TauCeti.puiseuxField.single ℂ ρ c + o_ρ
  have hψ_eq : ψ = ϕ + Δ := by dsimp only [ψ, Δ]; ring
  have hΔ_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder Δ := by
    refine le_trans ?_ (min_le_puiseuxOrder_add _ _)
    refine le_min ?_ ho_gt.le
    by_cases hc0 : c = 0
    · rw [coe_le_puiseuxOrder_iff]; intro r _
      simp [hc0, puiseuxCoeff_def, TauCeti.puiseuxField.coe_single]
    · rw [puiseuxOrder_single ρ hc0]
  have hΔ_pos : (0 : WithTop ℚ) < puiseuxOrder Δ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hρ_pos) hΔ_ge
  have hk_term : ∀ (k : ℕ) (q : ℚ), 1 ≤ k → q ≤ h₁ →
      puiseuxCoeff (shiftSeries f ϕ k * Δ ^ k) q =
        if q = h₁ ∧ newtonEdgeSlope f ϕ m = ρ ∧ k ≤ m then
          newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) * c ^ k
        else 0 := by
    intro k q hk1 hqh₁
    have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    have hshift_ord : ((h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m : ℚ) : WithTop ℚ) ≤
        puiseuxOrder (shiftSeries f ϕ k) := by
      rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne
      have hle := hdot_ge k r hk1 hne; linarith
    have hprod_ge : ((h₁ + (k : ℚ) * (ρ - newtonEdgeSlope f ϕ m) : ℚ) : WithTop ℚ) ≤
        puiseuxOrder (shiftSeries f ϕ k * Δ ^ k) := by
      rw [puiseuxOrder_mul, puiseuxOrder_pow]
      have hΔk : (((k : ℚ) * ρ : ℚ) : WithTop ℚ) ≤ (k : ℕ) • puiseuxOrder Δ := by
        calc (((k : ℚ) * ρ : ℚ) : WithTop ℚ) = (k : ℕ) • (ρ : WithTop ℚ) := by
              rw [← WithTop.coe_nsmul, nsmul_eq_mul]
          _ ≤ (k : ℕ) • puiseuxOrder Δ := nsmul_le_nsmul_right hΔ_ge k
      calc ((h₁ + (k : ℚ) * (ρ - newtonEdgeSlope f ϕ m) : ℚ) : WithTop ℚ)
          = ((h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m : ℚ) : WithTop ℚ) +
              (((k : ℚ) * ρ : ℚ) : WithTop ℚ) := by rw [← WithTop.coe_add]; congr 1; ring
        _ ≤ puiseuxOrder (shiftSeries f ϕ k) + (k : ℕ) • puiseuxOrder Δ :=
            add_le_add hshift_ord hΔk
    by_cases hcond : q = h₁ ∧ newtonEdgeSlope f ϕ m = ρ ∧ k ≤ m
    · rcases hcond with ⟨hqeq, hs_eq_ρ, hkm⟩
      simp only [hqeq, hs_eq_ρ, hkm, and_self, ↓reduceIte]
      obtain ⟨R, hR_gt, hΔk_eq⟩ := pow_single_add_spec c ho_gt k
      rw [hΔk_eq, mul_add, puiseuxCoeff_add]
      have hR_term : puiseuxCoeff (shiftSeries f ϕ k * R) h₁ = 0 := by
        apply (coe_lt_puiseuxOrder_iff.mp _) h₁ le_rfl
        rw [puiseuxOrder_mul]
        calc (h₁ : WithTop ℚ)
            = ((h₁ - (k : ℚ) * ρ : ℚ) : WithTop ℚ) + (((k : ℚ) * ρ : ℚ) : WithTop ℚ) := by
              rw [← WithTop.coe_add]; congr 1; ring
          _ < puiseuxOrder (shiftSeries f ϕ k) + puiseuxOrder R :=
              WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top (hs_eq_ρ ▸ hshift_ord) hR_gt
      rw [hR_term, add_zero, puiseuxCoeff_def, Subalgebra.coe_mul,
        TauCeti.puiseuxField.coe_single, HahnSeries.coeff_mul_single]
      simp [newtonDotCoeff_def, puiseuxCoeff_def, sub_eq_add_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      apply (coe_lt_puiseuxOrder_iff.mp _) q le_rfl
      rcases lt_or_eq_of_le hqh₁ with hqlt | hqeq
      · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) hprod_ge
        have : 0 ≤ (k : ℚ) * (ρ - newtonEdgeSlope f ϕ m) :=
          mul_nonneg hkpos.le (sub_nonneg.mpr hρ_ge)
        linarith
      · rw [hqeq]
        rcases lt_or_eq_of_le hρ_ge with hρ_gt | hs_eq_ρ
        · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) hprod_ge
          have : 0 < (k : ℚ) * (ρ - newtonEdgeSlope f ϕ m) :=
            mul_pos hkpos (sub_pos.mpr hρ_gt)
          linarith
        · have hkm_not : ¬ k ≤ m := fun hkm ↦ hcond ⟨hqeq, hs_eq_ρ, hkm⟩
          push Not at hkm_not
          rw [puiseuxOrder_mul, puiseuxOrder_pow]
          have hshift_gt : ((h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m : ℚ) : WithTop ℚ) <
              puiseuxOrder (shiftSeries f ϕ k) := by
            rw [coe_lt_puiseuxOrder_iff]; intro r hr; by_contra hne
            have hgt := hdot_gt k r hkm_not hne; linarith
          have hΔk : (((k : ℚ) * ρ : ℚ) : WithTop ℚ) ≤ (k : ℕ) • puiseuxOrder Δ := by
            calc (((k : ℚ) * ρ : ℚ) : WithTop ℚ) = (k : ℕ) • (ρ : WithTop ℚ) := by
                  rw [← WithTop.coe_nsmul, nsmul_eq_mul]
              _ ≤ (k : ℕ) • puiseuxOrder Δ := nsmul_le_nsmul_right hΔ_ge k
          calc (h₁ : WithTop ℚ)
              = ((h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m : ℚ) : WithTop ℚ) +
                  (((k : ℚ) * ρ : ℚ) : WithTop ℚ) := by
                rw [← WithTop.coe_add, hs_eq_ρ]; congr 1; ring
            _ < puiseuxOrder (shiftSeries f ϕ k) + (k : ℕ) • puiseuxOrder Δ :=
                WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hshift_gt hΔk
  have hsum_formula : ∀ q ≤ h₁, puiseuxCoeff (substPuiseux f ψ) q =
      puiseuxCoeff (substPuiseux f ϕ) q +
        ∑ k ∈ Finset.Icc 1 (substTruncationBound Δ q),
          puiseuxCoeff (shiftSeries f ϕ k * Δ ^ k) q := by
    intro q _
    rw [hψ_eq, puiseuxCoeff_substPuiseux_add f hϕ_pos hΔ_pos q]
    have hsplit : Finset.range (substTruncationBound Δ q + 1) =
        insert 0 (Finset.Icc 1 (substTruncationBound Δ q)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero, mul_one, substPuiseux_def]
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · rw [hsum_formula q hq.le, (puiseuxOrder_eq_coe_iff.mp hh₁).2 q hq, zero_add]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hk_term k q (Finset.mem_Icc.mp hk).1 hq.le,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (ne_of_lt hq))]
  · rw [hsum_formula h₁ le_rfl]
    have hsum_h1 : (∑ k ∈ Finset.Icc 1 (substTruncationBound Δ h₁),
        puiseuxCoeff (shiftSeries f ϕ k * Δ ^ k) h₁) =
        ∑ k ∈ Finset.Icc 1 (substTruncationBound Δ h₁),
          if newtonEdgeSlope f ϕ m = ρ ∧ k ≤ m then
            newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) * c ^ k
          else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hk_term k h₁ (Finset.mem_Icc.mp hk).1 le_rfl]
      simp only [true_and]
    rw [hsum_h1]
    split_ifs with hs_eq_ρ
    · have hpoly_eval : (newtonEdgePoly f ϕ m).eval c =
          newtonDotCoeff f ϕ 0 h₁ +
            ∑ k ∈ Finset.Icc 1 m,
              newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) * c ^ k := by
        rw [newtonEdgePoly_def, hh₁]; dsimp only
        change Polynomial.evalRingHom c _ = _; rw [map_sum]
        have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, Nat.cast_zero,
          zero_mul, sub_zero, pow_zero, mul_one]
      rw [hpoly_eval]; congr 1
      have hsum_eq : ∑ k ∈ Finset.Icc 1 (substTruncationBound Δ h₁),
          (if newtonEdgeSlope f ϕ m = ρ ∧ k ≤ m then
            newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) * c ^ k else 0) =
          ∑ k ∈ Finset.Icc 1 m,
            newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) * c ^ k := by
        have hsub1 : Finset.Icc 1 (substTruncationBound Δ h₁) ⊆
            Finset.Icc 1 (max (substTruncationBound Δ h₁) m) :=
          Finset.Icc_subset_Icc_right (Nat.le_max_left (substTruncationBound Δ h₁) m)
        have hsub2 : Finset.Icc 1 m ⊆ Finset.Icc 1 (max (substTruncationBound Δ h₁) m) :=
          Finset.Icc_subset_Icc_right (Nat.le_max_right (substTruncationBound Δ h₁) m)
        rw [Finset.sum_subset (s₁ := Finset.Icc 1 (substTruncationBound Δ h₁))
          (s₂ := Finset.Icc 1 (max (substTruncationBound Δ h₁) m)) hsub1]
        · symm
          rw [Finset.sum_subset (s₁ := Finset.Icc 1 m)
            (s₂ := Finset.Icc 1 (max (substTruncationBound Δ h₁) m)) hsub2]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases hkm : k ≤ m
            · simp [hs_eq_ρ, hkm]
            · push Not at hkm
              have hneg : h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m < 0 := by
                have hk_gt : (m : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hkm
                have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
                have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (hf.one_le_order hf0)
                have hh₁_pos : 0 < h₁ :=
                  WithTop.coe_lt_coe.mp (hh₁ ▸ zero_lt_puiseuxOrder_substPuiseux hf0 ϕ)
                have hmul : h₁ < (k : ℚ) * (h₁ / (m : ℚ)) := by
                  calc h₁ = (m : ℚ) * (h₁ / (m : ℚ)) := (mul_div_cancel₀ _ hmpos.ne').symm
                    _ < (k : ℚ) * (h₁ / (m : ℚ)) :=
                        mul_lt_mul_of_pos_right hk_gt (div_pos hh₁_pos hmpos)
                have hmul2 : (k : ℚ) * (h₁ / (m : ℚ)) ≤ (k : ℚ) * newtonEdgeSlope f ϕ m :=
                  mul_le_mul_of_nonneg_left hs_hm hkpos.le
                linarith
              have h0 : newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) = 0 :=
                (coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries f ϕ k)) _ hneg
              rw [h0, zero_mul, ite_eq_right_iff.mpr
                fun (h : newtonEdgeSlope f ϕ m = ρ ∧ k ≤ m) ↦ absurd h.2 (Nat.not_le.mpr hkm)]
          · intro k hk hknot
            simp only [Finset.mem_Icc] at hk hknot
            have hkgt : m < k := by omega
            have hneg : h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m < 0 := by
              have hk_gt : (m : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hkgt
              have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
              have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (hf.one_le_order hf0)
              have hh₁_pos : 0 < h₁ :=
                WithTop.coe_lt_coe.mp (hh₁ ▸ zero_lt_puiseuxOrder_substPuiseux hf0 ϕ)
              have hmul : h₁ < (k : ℚ) * (h₁ / (m : ℚ)) := by
                calc h₁ = (m : ℚ) * (h₁ / (m : ℚ)) := (mul_div_cancel₀ _ hmpos.ne').symm
                  _ < (k : ℚ) * (h₁ / (m : ℚ)) :=
                      mul_lt_mul_of_pos_right hk_gt (div_pos hh₁_pos hmpos)
              have hmul2 : (k : ℚ) * (h₁ / (m : ℚ)) ≤ (k : ℚ) * newtonEdgeSlope f ϕ m :=
                mul_le_mul_of_nonneg_left hs_hm hkpos.le
              linarith
            have h0 : newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) = 0 :=
              (coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries f ϕ k)) _ hneg
            rw [h0, zero_mul]
        · intro k hk hknot
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkgt : substTruncationBound Δ h₁ < k := by
            simp only [Finset.mem_Icc] at hk hknot; omega
          have hback : (if newtonEdgeSlope f ϕ m = ρ ∧ k ≤ m then
              newtonDotCoeff f ϕ k (h₁ - (k : ℚ) * newtonEdgeSlope f ϕ m) * c ^ k else 0) =
              puiseuxCoeff (shiftSeries f ϕ k * Δ ^ k) h₁ := by
            rw [hk_term k h₁ hk1 le_rfl]; simp only [true_and]
          rw [hback]
          have hΔk : (h₁ : WithTop ℚ) < puiseuxOrder (Δ ^ k) := by
            have hle := le_puiseuxOrder_pow_mul_puiseuxY_pow hΔ_pos k 0
            rw [pow_zero, mul_one, add_zero] at hle
            refine lt_of_lt_of_le ?_ hle
            rw [WithTop.coe_lt_coe]
            have hN : (0 : ℚ) < ((puiseuxCommonDen Δ : ℕ) : ℚ) :=
              Nat.cast_pos.mpr (puiseuxCommonDen Δ).pos
            rw [lt_div_iff₀ hN]
            have hceil : ⌈h₁ * ((puiseuxCommonDen Δ : ℕ) : ℚ)⌉ < (k : ℤ) := by
              rw [substTruncationBound_def] at hkgt; omega
            exact_mod_cast (Int.le_ceil _).trans_lt (by exact_mod_cast hceil)
          exact puiseuxCoeff_mul_eq_zero_of_right_gt (zero_le_puiseuxOrder_shiftSeries f ϕ k) hΔk
      exact hsum_eq
    · simp [hs_eq_ρ, newtonDotCoeff_def, substPuiseux_def]

private theorem newtonPolyhedron_sliding_subset {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : IsMiniRegularInX f m) (hf0 : f 0 0 = 0) {ϕ Δ : PuiseuxSeries}
    (hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ) (hϕ_not_root : substPuiseux f ϕ ≠ 0)
    {ρ : ℚ} (hρ_ge : newtonEdgeSlope f ϕ m ≤ ρ)
    (hΔ_pos : (0 : WithTop ℚ) < puiseuxOrder Δ) (hΔ_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder Δ) :
    newtonPolyhedron f (ϕ + Δ) ⊆ newtonPolyhedron f ϕ := by
  let Q : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
  have hQ_conv : Convex ℝ Q := by
    intro p hp q hq a b ha hb hab
    exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
      add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩
  have hP_conv : Convex ℝ (newtonPolyhedron f ϕ) :=
    Convex.add (convex_convexHull ℝ (newtonDiagram f ϕ)) hQ_conv
  have hP_addQ : ∀ x ∈ newtonPolyhedron f ϕ, ∀ q ∈ Q, x + q ∈ newtonPolyhedron f ϕ := by
    rintro _ ⟨u, hu, v, hv, rfl⟩ w hw
    exact ⟨u, hu, v + w, ⟨add_nonneg hv.1 hw.1, add_nonneg hv.2 hw.2⟩, (add_assoc u v w).symm⟩
  have hdiag : newtonDiagram f (ϕ + Δ) ⊆ newtonPolyhedron f ϕ := by
    rintro p ⟨a, r, rfl, har⟩
    obtain ⟨h₁, hh₁⟩ := exists_puiseuxOrder_eq_coe hϕ_not_root
    have ⟨hdiv_le, hs_pos, hdot_ge, _, _⟩ := newtonEdgeSlope_spec hf hf0 hh₁
    have hm1 : 1 ≤ m := hf.one_le_order hf0
    have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm1
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hs_pos hρ_ge
    have hh₁_mem : ((0 : ℝ), (h₁ : ℝ)) ∈ newtonDiagram f ϕ :=
      ⟨0, h₁, by simp, by
        rw [newtonDotCoeff_def, ← substPuiseux_def]
        exact (puiseuxOrder_eq_coe_iff.mp hh₁).1⟩
    have hm_mem : ((m : ℝ), (0 : ℝ)) ∈ newtonDiagram f ϕ :=
      ⟨m, 0, by simp, newtonDotCoeff_order_zero_ne_zero hf ϕ⟩
    have hr_nn : 0 ≤ r := by
      by_contra hrneg; push Not at hrneg
      exact har ((coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries f (ϕ + Δ) a))
        r hrneg)
    by_cases hma : m ≤ a
    · have hsub_nn : (0 : ℝ) ≤ (a : ℝ) - (m : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hma)
      have heq : ((a : ℝ), (r : ℝ)) =
          ((m : ℝ), (0 : ℝ)) + ((a : ℝ) - (m : ℝ), (r : ℝ)) := by
        ext <;> simp
      rw [heq]
      exact hP_addQ _ ⟨((m : ℝ), 0), subset_convexHull ℝ _ hm_mem, (0, 0), ⟨le_rfl, le_rfl⟩,
        by simp⟩ _ ⟨hsub_nn, Rat.cast_nonneg.mpr hr_nn⟩
    · push Not at hma
      rw [newtonDotCoeff_def, puiseuxCoeff_shiftSeries_add f hϕ_pos hΔ_pos a r] at har
      obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero har
      have hprod_ne : puiseuxCoeff (shiftSeries f ϕ (a + k) * Δ ^ k) r ≠ 0 :=
        right_ne_zero_of_mul hk_ne
      rw [puiseuxCoeff_def, Subalgebra.coe_mul, HahnSeries.coeff_mul] at hprod_ne
      obtain ⟨⟨s, t⟩, hst_mem, hst_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod_ne
      have hst_eq : s + t = r := (Finset.mem_antidiagonal.mp hst_mem).2.2
      have hs_ne : newtonDotCoeff f ϕ (a + k) s ≠ 0 := left_ne_zero_of_mul hst_ne
      have ht_ne : puiseuxCoeff (Δ ^ k) t ≠ 0 := right_ne_zero_of_mul hst_ne
      have hs_nn : 0 ≤ s := by
        by_contra hsneg; push Not at hsneg
        exact hs_ne ((coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries f ϕ (a + k)))
          s hsneg)
      have ht_ge : (k : ℚ) * ρ ≤ t := by
        have h1 : (((k : ℚ) * ρ : ℚ) : WithTop ℚ) ≤ (t : WithTop ℚ) := by
          calc (((k : ℚ) * ρ : ℚ) : WithTop ℚ)
              = (k : ℕ) • (ρ : WithTop ℚ) := by rw [← WithTop.coe_nsmul, nsmul_eq_mul]
            _ ≤ (k : ℕ) • puiseuxOrder Δ := nsmul_le_nsmul_right hΔ_ge k
            _ = puiseuxOrder (Δ ^ k) := (puiseuxOrder_pow Δ k).symm
            _ ≤ (t : WithTop ℚ) := puiseuxOrder_le_of_coeff_ne_zero ht_ne
        exact WithTop.coe_le_coe.mp h1
      have hr_ge : s + (k : ℚ) * ρ ≤ r := by linarith
      by_cases ha0 : a = 0
      · subst ha0
        have hh₁_le_r : h₁ ≤ r := by
          cases k with
          | zero =>
            simp only [Nat.cast_zero, zero_mul, add_zero] at hr_ge
            have h1 : (h₁ : WithTop ℚ) ≤ (s : WithTop ℚ) :=
              hh₁ ▸ puiseuxOrder_le_of_coeff_ne_zero hs_ne
            exact (WithTop.coe_le_coe.mp h1).trans hr_ge
          | succ k' =>
            have h1 := hdot_ge (0 + (k' + 1)) s (by omega) hs_ne
            have h2 : (0 + (k' + 1) : ℕ) • newtonEdgeSlope f ϕ m ≤
                (0 + (k' + 1) : ℕ) • ρ := nsmul_le_nsmul_right hρ_ge _
            simp only [Nat.zero_add, nsmul_eq_mul] at h1 h2
            linarith
        have heq : (((0 : ℕ) : ℝ), (r : ℝ)) =
            ((0 : ℝ), (h₁ : ℝ)) + (0, (r : ℝ) - (h₁ : ℝ)) := by ext <;> simp
        rw [heq]
        exact hP_addQ _ ⟨((0 : ℝ), (h₁ : ℝ)), subset_convexHull ℝ _ hh₁_mem, (0, 0),
          ⟨le_rfl, le_rfl⟩, by simp⟩ _ ⟨le_rfl, sub_nonneg.mpr (Rat.cast_le.mpr hh₁_le_r)⟩
      · have hapos : 1 ≤ a := Nat.pos_of_ne_zero ha0
        by_cases hmak : m ≤ a + k
        · let y₀ : ℚ := ((m - a : ℚ) / (m : ℚ)) * h₁
          have hy₀_le : y₀ ≤ r := by
            have hma_nn : (0 : ℚ) ≤ (m - a : ℚ) := sub_nonneg.mpr (Nat.cast_le.mpr hma.le)
            have hmak_q : (m - a : ℚ) ≤ (k : ℚ) := by
              have : (m : ℚ) ≤ (a : ℚ) + (k : ℚ) := by exact_mod_cast hmak
              linarith
            have h1 : y₀ = (m - a : ℚ) * (h₁ / (m : ℚ)) := by dsimp only [y₀]; ring
            have h2 : (m - a : ℚ) * (h₁ / (m : ℚ)) ≤ (m - a : ℚ) * ρ :=
              mul_le_mul_of_nonneg_left (hdiv_le.trans hρ_ge) hma_nn
            have h3 : (m - a : ℚ) * ρ ≤ (k : ℚ) * ρ :=
              mul_le_mul_of_nonneg_right hmak_q hρ_pos.le
            linarith
          let w₁ : ℝ := ((m : ℝ) - (a : ℝ)) / (m : ℝ)
          let w₂ : ℝ := (a : ℝ) / (m : ℝ)
          have hw₁ : 0 ≤ w₁ :=
            div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hma.le)) (Nat.cast_nonneg m)
          have hw₂ : 0 ≤ w₂ := div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg m)
          have hm_ne0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hm_ne0]; ring
          have hpt : ((a : ℝ), (y₀ : ℝ)) =
              w₁ • ((0 : ℝ), (h₁ : ℝ)) + w₂ • ((m : ℝ), (0 : ℝ)) := by
            ext
            · dsimp only [w₁, w₂, Prod.smul_fst, Prod.fst_add]
              simp [hm_ne0]
            · dsimp only [w₁, w₂, y₀, Prod.smul_snd, Prod.snd_add]
              push_cast; ring
          have hconv_pt : ((a : ℝ), (y₀ : ℝ)) ∈ convexHull ℝ (newtonDiagram f ϕ) := by
            rw [hpt]
            exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hh₁_mem)
              (subset_convexHull ℝ _ hm_mem) hw₁ hw₂ hwsum
          have heq : ((a : ℝ), (r : ℝ)) =
              ((a : ℝ), (y₀ : ℝ)) + (0, (r : ℝ) - (y₀ : ℝ)) := by ext <;> simp
          rw [heq]
          exact hP_addQ _ ⟨_, hconv_pt, (0, 0), ⟨le_rfl, le_rfl⟩, by simp⟩ _
            ⟨le_rfl, sub_nonneg.mpr (Rat.cast_le.mpr hy₀_le)⟩
        · let n : ℕ := a + k
          have hnpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
          have h1n : 1 ≤ n := by omega
          have hdot_n := hdot_ge n s h1n hs_ne
          have hnk_mem : ((n : ℝ), (s : ℝ)) ∈ newtonDiagram f ϕ := ⟨n, s, rfl, hs_ne⟩
          let y₀ : ℚ := ((n - a : ℚ) / (n : ℚ)) * h₁ + ((a : ℚ) / (n : ℚ)) * s
          have hy₀_le : y₀ ≤ r := by
            have hn_ne : (n : ℚ) ≠ 0 := hnpos.ne'
            have hna_nn : (0 : ℚ) ≤ (n - a : ℚ) := by
              have : (a : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.le_add_right a k
              linarith
            have hnk_q : (n - a : ℚ) = (k : ℚ) := by
              have : (n : ℚ) = (a : ℚ) + (k : ℚ) := by exact_mod_cast rfl
              linarith
            have hslope_le : h₁ ≤ s + (n : ℚ) * ρ := by
              have : (n : ℚ) * newtonEdgeSlope f ϕ m ≤ (n : ℚ) * ρ :=
                mul_le_mul_of_nonneg_left hρ_ge hnpos.le
              linarith
            have hdiff : (n : ℚ) * (s + (k : ℚ) * ρ - y₀) =
                (n - a : ℚ) * (s + (n : ℚ) * ρ - h₁) := by
              dsimp only [y₀]
              rw [← hnk_q]
              field_simp [hn_ne]
              ring
            have hprod_nn : 0 ≤ (n : ℚ) * (s + (k : ℚ) * ρ - y₀) := by
              rw [hdiff]
              exact mul_nonneg hna_nn (sub_nonneg.mpr hslope_le)
            have hsub_nn : 0 ≤ s + (k : ℚ) * ρ - y₀ :=
              nonneg_of_mul_nonneg_right hprod_nn hnpos
            linarith
          let w₁ : ℝ := ((n : ℝ) - (a : ℝ)) / (n : ℝ)
          let w₂ : ℝ := (a : ℝ) / (n : ℝ)
          have hw₁ : 0 ≤ w₁ := div_nonneg
            (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_add_right a k))) (Nat.cast_nonneg n)
          have hw₂ : 0 ≤ w₂ := div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg n)
          have hn_ne0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hn_ne0]; ring
          have hpt : ((a : ℝ), (y₀ : ℝ)) =
              w₁ • ((0 : ℝ), (h₁ : ℝ)) + w₂ • ((n : ℝ), (s : ℝ)) := by
            ext
            · dsimp only [w₁, w₂, Prod.smul_fst, Prod.fst_add]
              simp [hn_ne0]
            · dsimp only [w₁, w₂, y₀, Prod.smul_snd, Prod.snd_add]
              push_cast; ring
          have hconv_pt : ((a : ℝ), (y₀ : ℝ)) ∈ convexHull ℝ (newtonDiagram f ϕ) := by
            rw [hpt]
            exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hh₁_mem)
              (subset_convexHull ℝ _ hnk_mem) hw₁ hw₂ hwsum
          have heq : ((a : ℝ), (r : ℝ)) =
              ((a : ℝ), (y₀ : ℝ)) + (0, (r : ℝ) - (y₀ : ℝ)) := by ext <;> simp
          rw [heq]
          exact hP_addQ _ ⟨_, hconv_pt, (0, 0), ⟨le_rfl, le_rfl⟩, by simp⟩ _
            ⟨le_rfl, sub_nonneg.mpr (Rat.cast_le.mpr hy₀_le)⟩
  rintro _ ⟨x, hx, q, hq, rfl⟩
  have hxP : x ∈ newtonPolyhedron f ϕ :=
    convexHull_min hdiag hP_conv hx
  exact hP_addQ x hxP q hq

/-- **Lemma 2.2(i) (`\label{lemma-sliding}`, lines 167–169)**: if $\phi$ is not a root of $f = 0$
and $\psi = \phi + c y^\rho + o(\rho)$ with $\rho > 0$ and $\mathrm{ord}\,o(\rho) > \rho$, and
either $\tan\theta_{E_1} < \rho$ or ($\tan\theta_{E_1} = \rho$ and $\mathcal{E}_{E_1}(c) \ne 0$),
then $\mathrm{ord}\,f(\psi(y), y) = \mathrm{ord}\,f(\phi(y), y)$ and
$\mathbb{P}(f, \psi) = \mathbb{P}(f, \phi)$. -/
theorem lemma_sliding_part1 {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m)
    (hf0 : f 0 0 = 0) {ϕ o_ρ : PuiseuxSeries} (hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hϕ_not_root : substPuiseux f ϕ ≠ 0) {c : ℂ} {ρ : ℚ}
    (ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ)
    (hcond : newtonEdgeSlope f ϕ m < ρ ∨
      (newtonEdgeSlope f ϕ m = ρ ∧ (newtonEdgePoly f ϕ m).eval c ≠ 0)) :
    let ψ := ϕ + TauCeti.puiseuxField.single ℂ ρ c + o_ρ
    puiseuxOrder (substPuiseux f ψ) = puiseuxOrder (substPuiseux f ϕ) ∧
      newtonPolygon f ψ = newtonPolygon f ϕ := by
  intro ψ
  obtain ⟨h₁, hh₁⟩ := exists_puiseuxOrder_eq_coe hϕ_not_root
  have hρ_ge : newtonEdgeSlope f ϕ m ≤ ρ := by
    rcases hcond with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  obtain ⟨hlt, hh₁_coeff⟩ :=
    puiseuxCoeff_substPuiseux_sliding_step hf hf0 hϕ_pos hh₁ hρ_ge ho_gt
  have hord_eq : puiseuxOrder (substPuiseux f ψ) = puiseuxOrder (substPuiseux f ϕ) := by
    rw [hh₁, puiseuxOrder_eq_coe_iff]
    refine ⟨?_, hlt⟩
    rw [hh₁_coeff]
    rcases hcond with hlt_s | ⟨heq_s, hpoly_ne⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hlt_s))]
      exact (puiseuxOrder_eq_coe_iff.mp hh₁).1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq_s h)]
      exact hpoly_ne
  refine ⟨hord_eq, congrArg frontier ?_⟩
  let Δ := TauCeti.puiseuxField.single ℂ ρ c + o_ρ
  have hψ_eq : ψ = ϕ + Δ := by dsimp only [ψ, Δ]; ring
  have hs_pos : 0 < newtonEdgeSlope f ϕ m := (newtonEdgeSlope_spec hf hf0 hh₁).2.1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hs_pos hρ_ge
  have hΔ_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder Δ := by
    refine le_trans (le_min ?_ ho_gt.le) (min_le_puiseuxOrder_add _ _)
    by_cases hc0 : c = 0
    · rw [coe_le_puiseuxOrder_iff]; intro r _; simp [hc0, puiseuxCoeff_single]
    · rw [puiseuxOrder_single ρ hc0]
  have hΔ_pos : (0 : WithTop ℚ) < puiseuxOrder Δ :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hρ_pos) hΔ_ge
  have hsub1 : newtonPolyhedron f ψ ⊆ newtonPolyhedron f ϕ := by
    rw [hψ_eq]
    exact newtonPolyhedron_sliding_subset hf hf0 hϕ_pos hϕ_not_root hρ_ge hΔ_pos hΔ_ge
  have hψ_pos : (0 : WithTop ℚ) < puiseuxOrder ψ := by
    rw [hψ_eq]; exact lt_of_lt_of_le (lt_min hϕ_pos hΔ_pos) (min_le_puiseuxOrder_add _ _)
  have hψ_not_root : substPuiseux f ψ ≠ 0 := by
    intro h0; rw [h0, puiseuxOrder_zero, hh₁] at hord_eq; exact WithTop.top_ne_coe hord_eq
  have hslope_ψ_le : newtonEdgeSlope f ψ m ≤ ρ := by
    have hh₁_ψ : puiseuxOrder (substPuiseux f ψ) = (h₁ : WithTop ℚ) := hord_eq.trans hh₁
    have hψ_poly : newtonDiagram f ψ ⊆ newtonPolyhedron f ϕ := fun x hx ↦
      hsub1 ⟨x, subset_convexHull ℝ _ hx, (0, 0), ⟨le_rfl, le_rfl⟩, by simp⟩
    have hline : ∀ p ∈ newtonPolyhedron f ϕ, (h₁ : ℝ) ≤ p.2 + p.1 * (ρ : ℝ) := by
      have hdiag_line : ∀ p ∈ newtonDiagram f ϕ, (h₁ : ℝ) ≤ p.2 + p.1 * (ρ : ℝ) := by
        rintro _ ⟨k, r, rfl, hkr⟩
        dsimp only
        cases k with
        | zero =>
          have h1 : (h₁ : WithTop ℚ) ≤ (r : WithTop ℚ) :=
            hh₁ ▸ puiseuxOrder_le_of_coeff_ne_zero hkr
          have h2 : h₁ ≤ r := WithTop.coe_le_coe.mp h1
          simp only [Nat.cast_zero, zero_mul, add_zero]; exact_mod_cast h2
        | succ k' =>
          have h1 := (newtonEdgeSlope_spec hf hf0 hh₁).2.2.1 (k' + 1) r (by omega) hkr
          have h2 : ((k' + 1 : ℕ) : ℚ) * newtonEdgeSlope f ϕ m ≤ ((k' + 1 : ℕ) : ℚ) * ρ :=
            mul_le_mul_of_nonneg_left hρ_ge (Nat.cast_nonneg _)
          exact_mod_cast (by linarith : h₁ ≤ r + ((k' + 1 : ℕ) : ℚ) * ρ)
      have hconv_line : ∀ p ∈ convexHull ℝ (newtonDiagram f ϕ),
          (h₁ : ℝ) ≤ p.2 + p.1 * (ρ : ℝ) := by
        have hconv_half : Convex ℝ {p : ℝ × ℝ | (h₁ : ℝ) ≤ p.2 + p.1 * (ρ : ℝ)} := by
          intro p hp q hq a b ha hb hab
          simp only [Set.mem_ofPred_eq, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd] at hp hq ⊢
          calc (h₁ : ℝ) = (a + b) * (h₁ : ℝ) := by rw [hab, one_mul]
            _ = a * (h₁ : ℝ) + b * (h₁ : ℝ) := add_mul a b _
            _ ≤ a * (p.2 + p.1 * (ρ : ℝ)) + b * (q.2 + q.1 * (ρ : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
            _ = (a * p.2 + b * q.2) + (a * p.1 + b * q.1) * (ρ : ℝ) := by ring
        exact convexHull_min (fun p hp ↦ hdiag_line p hp) hconv_half
      rintro _ ⟨x, hx, q, hq, rfl⟩
      have hx' := hconv_line x hx
      have hq1 : 0 ≤ q.1 * (ρ : ℝ) := mul_nonneg hq.1 (Rat.cast_nonneg.mpr hρ_pos.le)
      dsimp only [Prod.fst_add, Prod.snd_add]
      linarith [hq.2]
    rw [newtonEdgeSlope_def, hh₁_ψ]
    dsimp only
    split_ifs with hS
    · rw [Finset.max'_le_iff]
      intro s hs
      obtain ⟨k, hk, hs_img⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs_img
      have hkr : newtonDotCoeff f ψ k r ≠ 0 :=
        (mem_supportLtFinset_iff.mp (Finset.mem_filter.mp hr).1).1
      have hmem : ((k : ℝ), (r : ℝ)) ∈ newtonDiagram f ψ := ⟨k, r, rfl, hkr⟩
      have hlin := hline _ (hψ_poly hmem)
      dsimp only at hlin
      have hlin_q : h₁ ≤ r + (k : ℚ) * ρ := by exact_mod_cast hlin
      have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [div_le_iff₀ hk_pos]
      linarith
    · exact hρ_pos.le
  have hϕ_eq : ϕ = ψ + (-Δ) := by rw [hψ_eq]; ring
  have hnegΔ_pos : (0 : WithTop ℚ) < puiseuxOrder (-Δ) := by
    rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]; exact hΔ_pos
  have hnegΔ_ge : (ρ : WithTop ℚ) ≤ puiseuxOrder (-Δ) := by
    rw [puiseuxOrder_def, AddValuation.map_neg, ← puiseuxOrder_def]; exact hΔ_ge
  have hsub2 : newtonPolyhedron f ϕ ⊆ newtonPolyhedron f ψ := by
    rw [hϕ_eq]
    exact newtonPolyhedron_sliding_subset hf hf0 hψ_pos hψ_not_root hslope_ψ_le hnegΔ_pos hnegΔ_ge
  exact Subset.antisymm hsub1 hsub2

/-- **Lemma 2.2(ii) (`\label{lemma-sliding}`, line 171)**: if $\tan\theta_{E_1} = \rho$ and
$\mathcal{E}_{E_1}(c) = 0$, then $\mathrm{ord}\,f(\phi(y), y) < \mathrm{ord}\,f(\psi(y), y)$. -/
theorem lemma_sliding_part2 {f : ℝ → ℝ → ℝ} {m : ℕ} (hf : IsMiniRegularInX f m)
    (hf0 : f 0 0 = 0) {ϕ o_ρ : PuiseuxSeries} (hϕ_pos : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hϕ_not_root : substPuiseux f ϕ ≠ 0) {c : ℂ} {ρ : ℚ}
    (ho_gt : (ρ : WithTop ℚ) < puiseuxOrder o_ρ)
    (hρ_eq : newtonEdgeSlope f ϕ m = ρ) (hpoly_zero : (newtonEdgePoly f ϕ m).eval c = 0) :
    let ψ := ϕ + TauCeti.puiseuxField.single ℂ ρ c + o_ρ
    puiseuxOrder (substPuiseux f ϕ) < puiseuxOrder (substPuiseux f ψ) := by
  intro ψ
  obtain ⟨h₁, hh₁⟩ := exists_puiseuxOrder_eq_coe hϕ_not_root
  obtain ⟨hlt, hh₁_coeff⟩ :=
    puiseuxCoeff_substPuiseux_sliding_step hf hf0 hϕ_pos hh₁ hρ_eq.le ho_gt
  rw [hh₁, coe_lt_puiseuxOrder_iff]
  intro r hr
  rcases lt_or_eq_of_le hr with hrlt | rfl
  · exact hlt r hrlt
  · rw [hh₁_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hρ_eq h), hpoly_zero]

end Papers.arxiv_2603_15532
