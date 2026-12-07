module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Flimmel, "Void probabilities for
   perturbed lattices under mixing", arXiv:2610.24650, https://arxiv.org/abs/2610.24650.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24650.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set


/-!
# General Void-Probability Bound and Unions of Lattice Cubes

Formalizes Theorem 1 and Proposition 1 from Section 3
and Section 4 of Daniela Flimmel, *Void probabilities for perturbed lattices under mixing*
(`arXiv:2610.24650v1`):

- **General void-probability bound**: `generalVoidConst`, `generalVoidConst_pos`,
  `voidProb_le_of_good_sites_const`, and `voidProb_le_of_good_sites`.
- **Unions of lattice cubes**: `measurableSet_biUnion_latticeCube`,
  `volume_biUnion_latticeCube`, `cubeTightRadius`, `cubeVoidConst`, `cubeVoidConst_pos`,
  `voidProb_biUnion_latticeCube_le_of_marginal`, and `voidProb_biUnion_latticeCube_le`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `void_probabilities_v3__1_.tex` (`arXiv:2610.24650v1`):
  - Section 3 & Section 4: `generalVoidConst`,
    `voidProb_le_of_good_sites_const`, `voidProb_le_of_good_sites`.
  - Section 3 & Section 4: `measurableSet_biUnion_latticeCube`,
    `volume_biUnion_latticeCube`, `cubeTightRadius`, `cubeVoidConst`,
    `voidProb_biUnion_latticeCube_le_of_marginal`, `voidProb_biUnion_latticeCube_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2610_24650

/-! ### 1. General Void-Probability Bound -/

section GeneralBound

/-- Dimension-dependent constant `2 ^ (-(d + 1 : ℤ))` appearing in the general void-probability
bound for `d`-dimensional perturbed lattices. -/
def generalVoidConst (d : ℕ) : ℝ := (2 : ℝ) ^ (-(d + 1 : ℤ))

/-- Defining equation for `generalVoidConst`. -/
theorem generalVoidConst_def (d : ℕ) :
    generalVoidConst d = (2 : ℝ) ^ (-(d + 1 : ℤ)) := (rfl)

/-- Positivity of `generalVoidConst d` for every dimension `d : ℕ`. -/
theorem generalVoidConst_pos (d : ℕ) : 0 < generalVoidConst d := by
  rw [generalVoidConst_def]
  positivity

private lemma measureReal_le_one_of {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (hP : IsProbabilityMeasure P) (s : Set Ω) : P.real s ≤ 1 := by
  rw [Measure.real_def]
  have hle : P s ≤ P univ := measure_mono (subset_univ s)
  rw [measure_univ] at hle
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

private lemma measureReal_mono_of {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (hP : IsFiniteMeasure P) {s t : Set Ω} (hst : s ⊆ t) : P.real s ≤ P.real t := by
  rw [Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top P t) (measure_mono hst)

private def modResidue (d L : ℕ) (hL : 0 < L) (i : Fin d → ℤ) : Fin d → Fin L :=
  fun m ↦ ⟨(i m % (L : ℤ)).toNat, by
    have hL_pos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL
    have h1 : 0 ≤ i m % (L : ℤ) := Int.emod_nonneg (i m) hL_pos.ne'
    have h2 : i m % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos (i m) hL_pos
    omega⟩

private lemma emod_eq_of_modResidue_eq {d L : ℕ} {hL : 0 < L} {i j : Fin d → ℤ}
    (h : modResidue d L hL i = modResidue d L hL j) (m : Fin d) :
    (i m : ℤ) % (L : ℤ) = (j m : ℤ) % (L : ℤ) := by
  have hL_ne : (L : ℤ) ≠ 0 := (Int.natCast_pos.mpr hL).ne'
  have h1 : 0 ≤ i m % (L : ℤ) := Int.emod_nonneg (i m) hL_ne
  have h2 : 0 ≤ j m % (L : ℤ) := Int.emod_nonneg (j m) hL_ne
  have hm : (i m % (L : ℤ)).toNat = (j m % (L : ℤ)).toNat :=
    congrArg Fin.val (congrFun h m)
  omega

private lemma exists_modResidue_fiber {d L M : ℕ} (hL : 0 < L) (hM : 1 ≤ M)
    (S : Finset (Fin d → ℤ)) (hScard : S.card = M) :
    ∃ c : Fin d → Fin L,
      1 ≤ (S.filter (fun i ↦ modResidue d L hL i = c)).card ∧
      M ≤ (S.filter (fun i ↦ modResidue d L hL i = c)).card * L ^ d := by
  classical
  let fiber : (Fin d → Fin L) → Finset (Fin d → ℤ) :=
    fun c ↦ S.filter (fun i ↦ modResidue d L hL i = c)
  have hcov : S ⊆ Finset.univ.biUnion fiber := fun i hi ↦
    Finset.mem_biUnion.mpr ⟨modResidue d L hL i, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hsum_ge : M ≤ ∑ c : Fin d → Fin L, (fiber c).card := by
    rw [← hScard]
    exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hne : (Finset.univ : Finset (Fin d → Fin L)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hL⟩, Finset.mem_univ _⟩
  have hex : ∃ c ∈ (Finset.univ : Finset (Fin d → Fin L)), M ≤ (fiber c).card * L ^ d := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ c : Fin d → Fin L, (fiber c).card * L ^ d <
        ∑ _ : Fin d → Fin L, M :=
      Finset.sum_lt_sum_of_nonempty hne fun c hc ↦ hcon c hc
    have hcard_univ : (Finset.univ : Finset (Fin d → Fin L)).card = L ^ d := by
      simp [Fintype.card_fin]
    rw [← Finset.sum_mul, Finset.sum_const, hcard_univ, smul_eq_mul, mul_comm (L ^ d) M] at hlt
    exact absurd (Nat.mul_le_mul_right (L ^ d) hsum_ge) (not_le_of_gt hlt)
  obtain ⟨c, _, hc⟩ := hex
  refine ⟨c, Nat.pos_of_ne_zero fun h0 ↦ ?_, hc⟩
  change (fiber c).card = 0 at h0
  change M ≤ (fiber c).card * L ^ d at hc
  rw [h0, zero_mul] at hc
  omega

private lemma separated_sites_params {d M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 1 ≤ r) :
    let L := Nat.ceil r
    let N := max 1 (M / L ^ d)
    0 < L ∧ r ≤ (L : ℝ) ∧ (L : ℝ) ≤ 2 * r ∧ 1 ≤ N ∧
      generalVoidConst d * (M : ℝ) / r ^ d ≤ (N : ℝ) ∧
      (N : ℝ) - 1 ≤ (M : ℝ) / r ^ d := by
  intro L N
  have hr_pos : 0 < r := by linarith
  have hL_pos : 0 < L := Nat.ceil_pos.mpr hr_pos
  have hrL : r ≤ (L : ℝ) := Nat.le_ceil r
  have hL2r : (L : ℝ) ≤ 2 * r := by
    have hlt : (L : ℝ) < r + 1 := Nat.ceil_lt_add_one hr_pos.le
    linarith
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hLd_pos : 0 < L ^ d := pow_pos hL_pos d
  have hLd_real_pos : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  have hrd_pos : (0 : ℝ) < r ^ d := by positivity
  have hlow : generalVoidConst d * (M : ℝ) / r ^ d ≤ (N : ℝ) := by
    have hM_lt : M < (M / L ^ d + 1) * L ^ d :=
      (Nat.lt_div_mul_add hLd_pos).trans_eq (by ring)
    have hM_real : (M : ℝ) < (((M / L ^ d : ℕ) : ℝ) + 1) * (L : ℝ) ^ d := by
      exact_mod_cast hM_lt
    have hdiv_lt : (M : ℝ) / (L : ℝ) ^ d < ((M / L ^ d : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ hLd_real_pos).mpr hM_real
    have hq_le : ((M / L ^ d : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 1 (M / L ^ d)
    have h1_le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hdiv_le_2N : (M : ℝ) / (2 * (L : ℝ) ^ d) ≤ (N : ℝ) := by
      have hlt2 : (M : ℝ) / (L : ℝ) ^ d < 2 * (N : ℝ) := by linarith
      rw [div_lt_iff₀ hLd_real_pos] at hlt2
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hden_le : 2 * (L : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1 : ℤ) * r ^ d := by
      have hpow : (L : ℝ) ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (by positivity) hL2r d
      rw [mul_pow] at hpow
      have hzpow : (2 : ℝ) ^ (d + 1 : ℤ) = 2 * (2 : ℝ) ^ d := by
        rw [add_comm, zpow_add₀ (by norm_num), zpow_one, zpow_natCast]
      calc 2 * (L : ℝ) ^ d
          ≤ 2 * ((2 : ℝ) ^ d * r ^ d) := by linarith [hpow]
        _ = (2 * (2 : ℝ) ^ d) * r ^ d := by ring
        _ = (2 : ℝ) ^ (d + 1 : ℤ) * r ^ d := by rw [← hzpow]
    have hconst_eq : generalVoidConst d * (M : ℝ) / r ^ d =
        (M : ℝ) / ((2 : ℝ) ^ (d + 1 : ℤ) * r ^ d) := by
      rw [generalVoidConst_def, zpow_neg, inv_eq_one_div]
      ring
    rw [hconst_eq]
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by positivity) hden_le).trans
      hdiv_le_2N
  have hhigh : (N : ℝ) - 1 ≤ (M : ℝ) / r ^ d := by
    by_cases hq : M / L ^ d = 0
    · have hNeq : N = 1 := by simp [N, hq]
      rw [hNeq]
      simp only [Nat.cast_one, sub_self]
      positivity
    · have hq_pos : 1 ≤ M / L ^ d := Nat.pos_of_ne_zero hq
      have hNeq : N = M / L ^ d := max_eq_right hq_pos
      rw [hNeq]
      have hdiv1 : ((M / L ^ d : ℕ) : ℝ) ≤ (M : ℝ) / ((L ^ d : ℕ) : ℝ) :=
        Nat.cast_div_le
      rw [Nat.cast_pow] at hdiv1
      have hpow_le : r ^ d ≤ (L : ℝ) ^ d := pow_le_pow_left₀ hr_pos.le hrL d
      have hdiv2 : (M : ℝ) / (L : ℝ) ^ d ≤ (M : ℝ) / r ^ d :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg M) hrd_pos hpow_le
      linarith
  exact ⟨hL_pos, hrL, hL2r, hN1, hlow, hhigh⟩

private lemma measureReal_iInter_separated_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d N : ℕ} (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d))
    (hN : 1 ≤ N) (ι : Fin N → (Fin d → ℤ)) {r : ℝ}
    (hsep : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ →
      r ≤ dist (TauCeti.latticePoint (ι k₁)) (TauCeti.latticePoint (ι k₂)))
    (E : Fin N → Set Ω)
    (hE_meas : ∀ k : Fin N, @MeasurableSet Ω (fieldSubSigma p {ι k}) (E k)) :
    P.real (⋂ k : Fin N, E k) ≤
      (∏ k : Fin N, P.real (E k)) + ((N : ℝ) - 1) * fieldAlpha d P p 1 ⊤ r := by
  let E' : ℕ → Set Ω := fun k ↦ if hk : k < N then E ⟨k, hk⟩ else Set.univ
  let prefixInter : ℕ → Set Ω := fun k ↦ ⋂ l ∈ Finset.range k, E' l
  have hind : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      P.real (prefixInter k) ≤
        (∏ l ∈ Finset.range k, P.real (E' l)) + ((k - 1 : ℕ) : ℝ) * fieldAlpha d P p 1 ⊤ r := by
    intro k
    induction k with
    | zero =>
      intro hk1 _
      omega
    | succ k ih =>
      intro _ hkN
      cases k with
      | zero =>
        have hp1 : prefixInter 1 = E' 0 := by
          simp [prefixInter]
        rw [hp1, Finset.prod_range_one]
        simp
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hmN : m + 1 ≤ N := by omega
        have hIH := ih hm1 hmN
        have hsplit : prefixInter (m + 2) = E' (m + 1) ∩ prefixInter (m + 1) := by
          ext ω
          simp only [prefixInter, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
          refine ⟨fun h ↦ ⟨h (m + 1) (Nat.lt_succ_self _),
              fun l hl ↦ h l (Nat.lt_succ_of_lt hl)⟩, fun ⟨h1, h2⟩ l hl ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
          · exact h2 l hlt
          · exact h1
        let k_fin : Fin N := ⟨m + 1, hkN⟩
        have hEk_eq : E' (m + 1) = E k_fin := by
          dsimp only [E']
          split_ifs with h
          · rfl
          · exact absurd hkN h
        let A : Set (Fin d → ℤ) := {ι k_fin}
        let B : Set (Fin d → ℤ) :=
          {i : Fin d → ℤ | ∃ l : Fin (m + 1), ι ⟨l.1, l.2.trans hkN⟩ = i}
        have hA_meas : @MeasurableSet Ω (fieldSubSigma p A) (E' (m + 1)) := by
          rw [hEk_eq]
          exact hE_meas k_fin
        have hB_meas : @MeasurableSet Ω (fieldSubSigma p B) (prefixInter (m + 1)) := by
          have hpi : prefixInter (m + 1) = ⋂ l : Fin (m + 1), E ⟨l.1, l.2.trans hkN⟩ := by
            ext ω
            simp only [prefixInter, Set.mem_iInter, Finset.mem_range]
            exact ⟨fun h l ↦ by simpa [E', l.2.trans hkN] using h l.1 l.2,
              fun h l hl ↦ by simpa [E', hl.trans hkN] using h ⟨l, hl⟩⟩
          rw [hpi]
          refine @MeasurableSet.iInter Ω (Fin (m + 1)) (fieldSubSigma p B) inferInstance
            (fun l ↦ E ⟨l.1, l.2.trans hkN⟩) fun l ↦ ?_
          have hl_mem : ι ⟨l.1, l.2.trans hkN⟩ ∈ B := ⟨l, rfl⟩
          exact fieldSubSigma_mono p (Set.singleton_subset_iff.mpr hl_mem) _
            (hE_meas ⟨l.1, l.2.trans hkN⟩)
        have hmix1 : P.real (E' (m + 1) ∩ prefixInter (m + 1)) -
            P.real (E' (m + 1)) * P.real (prefixInter (m + 1)) ≤
            ProbabilityTheory.alphaMixing (fieldSubSigma p A) (fieldSubSigma p B) P :=
          (le_abs_self _).trans (ProbabilityTheory.le_alphaMixing hA_meas hB_meas)
        have hmix2 : ProbabilityTheory.alphaMixing (fieldSubSigma p A) (fieldSubSigma p B) P ≤
            fieldAlpha d P p 1 ⊤ r := by
          refine alphaMixing_fieldSubSigma_le_fieldAlpha P p ?_ le_top ?_
          · simp [A]
          · rw [ofReal_le_latticeSetEDist_iff]
            rintro i hi j ⟨l, rfl⟩
            rw [Set.mem_singleton_iff] at hi
            subst hi
            have hne : (⟨l.1, l.2.trans hkN⟩ : Fin N) ≠ k_fin :=
              Fin.ne_of_lt l.2
            rw [dist_comm]
            exact hsep ⟨l.1, l.2.trans hkN⟩ k_fin hne
        have hmix : P.real (prefixInter (m + 2)) ≤
            P.real (E' (m + 1)) * P.real (prefixInter (m + 1)) + fieldAlpha d P p 1 ⊤ r := by
          rw [hsplit]
          linarith
        have hEk_nonneg : 0 ≤ P.real (E' (m + 1)) := ENNReal.toReal_nonneg
        have hEk_le_one : P.real (E' (m + 1)) ≤ 1 := measureReal_le_one_of P hP _
        have hα_nonneg : 0 ≤ fieldAlpha d P p 1 ⊤ r := fieldAlpha_nonneg d P p 1 ⊤ r
        have hmul_IH : P.real (E' (m + 1)) * P.real (prefixInter (m + 1)) ≤
            P.real (E' (m + 1)) * ((∏ l ∈ Finset.range (m + 1), P.real (E' l)) +
              (((m + 1 - 1 : ℕ) : ℝ)) * fieldAlpha d P p 1 ⊤ r) :=
          mul_le_mul_of_nonneg_left hIH hEk_nonneg
        have hprod_eq : P.real (E' (m + 1)) * (∏ l ∈ Finset.range (m + 1), P.real (E' l)) =
            ∏ l ∈ Finset.range (m + 2), P.real (E' l) := by
          rw [mul_comm, ← Finset.prod_range_succ (fun l ↦ P.real (E' l)) (m + 1)]
        have htail_le : P.real (E' (m + 1)) *
            (((m + 1 - 1 : ℕ) : ℝ) * fieldAlpha d P p 1 ⊤ r) ≤
            (((m + 1 - 1 : ℕ) : ℝ) * fieldAlpha d P p 1 ⊤ r) :=
          mul_le_of_le_one_left (by positivity) hEk_le_one
        have hcast_eq : (((m + 1 - 1 : ℕ) : ℝ) + 1) = ((m + 2 - 1 : ℕ) : ℝ) := by
          norm_num
        calc P.real (prefixInter (m + 2))
            ≤ P.real (E' (m + 1)) * P.real (prefixInter (m + 1)) + fieldAlpha d P p 1 ⊤ r := hmix
          _ ≤ (∏ l ∈ Finset.range (m + 2), P.real (E' l)) +
              (((m + 1 - 1 : ℕ) : ℝ) * fieldAlpha d P p 1 ⊤ r) + fieldAlpha d P p 1 ⊤ r := by
                linarith [hmul_IH, hprod_eq, htail_le]
          _ = (∏ l ∈ Finset.range (m + 2), P.real (E' l)) +
              ((m + 2 - 1 : ℕ) : ℝ) * fieldAlpha d P p 1 ⊤ r := by
                rw [← hcast_eq]
                ring
  have hmain := hind N hN le_rfl
  have hinter_eq : prefixInter N = ⋂ k : Fin N, E k := by
    ext ω
    simp only [prefixInter, Set.mem_iInter, Finset.mem_range]
    exact ⟨fun h k ↦ by simpa [E', k.isLt] using h k.1 k.isLt,
      fun h l hl ↦ by simpa [E', hl] using h ⟨l, hl⟩⟩
  have hprod_eq : (∏ l ∈ Finset.range N, P.real (E' l)) = ∏ k : Fin N, P.real (E k) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ P.real (E' k))]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [E', k.isLt]
  have hsub_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hinter_eq, hprod_eq, hsub_eq] at hmain
  exact hmain

private lemma condVoidProb_le_of_good_sites {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBm : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ} (hM_pos : 1 ≤ M)
    {r : ℝ} (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin d))
    (hGu : (M : ℝ≥0∞) ≤ {i : Fin d → ℤ | ε ≤ hitProb d P p i u B}.encard) :
    P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} ≤
      Real.exp (-generalVoidConst d * ε * (M : ℝ) / r ^ d) +
        ((M : ℝ) / r ^ d) * fieldAlpha d P p 1 ⊤ r := by
  have hprob : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  have hGu' : (M : ℕ∞) ≤ {i : Fin d → ℤ | ε ≤ hitProb d P p i u B}.encard := by
    exact_mod_cast hGu
  obtain ⟨t_set, ht_sub, ht_enc⟩ := Set.exists_subset_encard_eq hGu'
  have ht_fin : t_set.Finite := Set.finite_of_encard_eq_coe ht_enc
  let S : Finset (Fin d → ℤ) := ht_fin.toFinset
  have hSG : (S : Set (Fin d → ℤ)) ⊆ {i : Fin d → ℤ | ε ≤ hitProb d P p i u B} := by
    simpa [S, ht_fin.coe_toFinset] using ht_sub
  have hScard : S.card = M := by
    rw [← ENat.natCast_inj, ← Set.encard_coe_eq_coe_finsetCard, ht_fin.coe_toFinset, ht_enc]
  obtain ⟨hL_pos, hrL, _, hN1, hlow, hhigh⟩ := separated_sites_params (d := d) hM_pos hr
  set L : ℕ := Nat.ceil r
  set N : ℕ := max 1 (M / L ^ d)
  obtain ⟨c, _, hc_card⟩ := exists_modResidue_fiber hL_pos hM_pos S hScard
  let S_c : Finset (Fin d → ℤ) := S.filter (fun i ↦ modResidue d L hL_pos i = c)
  have hN_le_Sc : N ≤ S_c.card := by
    refine max_le ?_ (Nat.div_le_of_le_mul (hc_card.trans_eq (mul_comm _ _)))
    by_contra h0
    have hzero : S_c.card = 0 := by omega
    rw [hzero, zero_mul] at hc_card
    omega
  obtain ⟨T, hT_sub, hTcard⟩ := Finset.exists_subset_card_eq hN_le_Sc
  let e : T ≃ Fin N := T.equivFinOfCardEq hTcard
  let ι : Fin N → (Fin d → ℤ) := fun k ↦ (e.symm k).1
  have hι_mem : ∀ k : Fin N, ι k ∈ S := fun k ↦
    (Finset.mem_filter.mp (hT_sub (e.symm k).2)).1
  have hι_mod : ∀ k : Fin N, modResidue d L hL_pos (ι k) = c := fun k ↦
    (Finset.mem_filter.mp (hT_sub (e.symm k).2)).2
  have hι_inj : Function.Injective ι := Subtype.coe_injective.comp e.symm.injective
  have hsep : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ →
      r ≤ dist (TauCeti.latticePoint (ι k₁)) (TauCeti.latticePoint (ι k₂)) := by
    intro k₁ k₂ hne
    have hne' : ι k₁ ≠ ι k₂ := hι_inj.ne hne
    have hmod : ∀ m, (ι k₁ m : ℤ) % (L : ℤ) = (ι k₂ m : ℤ) % (L : ℤ) :=
      emod_eq_of_modResidue_eq ((hι_mod k₁).trans (hι_mod k₂).symm)
    exact hrL.trans (le_dist_latticePoint_of_mod_eq hne' hmod)
  let E : Fin N → Set Ω := fun k ↦ {ω | TauCeti.latticePoint (ι k) + p (ι k) ω + u ∉ B}
  have hE_meas : ∀ k : Fin N, @MeasurableSet Ω (fieldSubSigma p {ι k}) (E k) := by
    intro k
    have hp_meas : Measurable[fieldSubSigma p {ι k}] (p (ι k)) :=
      measurable_fieldSubSigma_of_mem p (Set.mem_singleton (ι k))
    exact hBm.compl.preimage ((measurable_const.add hp_meas).add measurable_const)
  have hvoid_sub : {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} ⊆ ⋂ k : Fin N, E k :=
    fun ω hω ↦ Set.mem_iInter.mpr fun k ↦ hω (ι k)
  have hle_iInter : P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} ≤
      P.real (⋂ k : Fin N, E k) :=
    measureReal_mono_of P inferInstance hvoid_sub
  have hmix := measureReal_iInter_separated_le P hprob p hN1 ι hsep E hE_meas
  have hEk_le : ∀ k : Fin N, P.real (E k) ≤ Real.exp (-ε) := by
    intro k
    rw [measureReal_notMem_eq_one_sub_hitProb P p (ι k)
      (hΞ.isStationaryField.measurable_eval (ι k)) u hBm]
    have hhit : ε ≤ hitProb d P p (ι k) u B := hSG (hι_mem k)
    exact (sub_le_sub_left hhit 1).trans (Real.one_sub_le_exp_neg ε)
  have hprod_le : (∏ k : Fin N, P.real (E k)) ≤
      Real.exp (-generalVoidConst d * ε * (M : ℝ) / r ^ d) := by
    have hprod_pow : ∀ s : Finset (Fin N),
        (∏ k ∈ s, P.real (E k)) ≤ (Real.exp (-ε)) ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hEk_le a) ih (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
          (Real.exp_pos (-ε)).le
    have h1 := hprod_pow Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hmul : generalVoidConst d * (M : ℝ) / r ^ d * ε ≤ (N : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hlow hε.le
    have heq1 : (N : ℝ) * -ε = -((N : ℝ) * ε) := by ring
    have heq2 : -generalVoidConst d * ε * (M : ℝ) / r ^ d =
        -(generalVoidConst d * (M : ℝ) / r ^ d * ε) := by ring
    rw [heq1, heq2]
    exact neg_le_neg hmul
  have htail_le : ((N : ℝ) - 1) * fieldAlpha d P p 1 ⊤ r ≤
      ((M : ℝ) / r ^ d) * fieldAlpha d P p 1 ⊤ r :=
    mul_le_mul_of_nonneg_right hhigh (fieldAlpha_nonneg d P p 1 ⊤ r)
  linarith

/-- Explicit-constant general void-probability bound: for any perturbed lattice `(p, U)` on
`(Ω, P)`, measurable observation set `B ⊆ ℝ^d`, threshold `ε > 0`, and integer `M` such that at
least `M` lattice sites have hitting probability `≥ ε` uniformly over shifts `u ∈ [0, 1)^d`,
`ℙ(Ξ(B) = 0) ≤ exp(-generalVoidConst d * ε * M / r^d) + (M / r^d) α_{1, ∞}(r)` for all
`r ≥ 1`. -/
theorem voidProb_le_of_good_sites_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBm : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : ∀ u ∈ ProbabilityTheory.halfOpenUnitCube d,
      (M : ℝ≥0∞) ≤ {i : Fin d → ℤ | ε ≤ hitProb d P p i u B}.encard)
    {r : ℝ} (hr : 1 ≤ r) :
    voidProbField d P p U B ≤
      Real.exp (-generalVoidConst d * ε * (M : ℝ) / r ^ d) +
        ((M : ℝ) / r ^ d) * fieldAlpha d P p 1 ⊤ r := by
  have hprob : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.exp_zero, add_zero]
    exact voidProbField_le_one d P p U B
  · have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
    rw [voidProbField_eq_integral hΞ hBm]
    set C : ℝ := Real.exp (-generalVoidConst d * ε * (M : ℝ) / r ^ d) +
      ((M : ℝ) / r ^ d) * fieldAlpha d P p 1 ⊤ r
    let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
      volume.restrict (ProbabilityTheory.halfOpenUnitCube d)
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, ProbabilityTheory.volume_halfOpenUnitCube]⟩
    have hint : Integrable (fun u ↦ P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B}) μ :=
      integrableOn_voidProb_cond hΞ hBm
    have hae : ∀ᵐ u ∂μ, P.real {ω | ∀ i, TauCeti.latticePoint i + p i ω + u ∉ B} ≤ C :=
      ae_restrict_of_forall_mem (ProbabilityTheory.measurableSet_halfOpenUnitCube d)
        fun u hu ↦ condVoidProb_le_of_good_sites hΞ hBm hε hM_pos hr u (hM u hu)
    have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ C) μ :=
      integrable_const C
    have hmono := integral_mono_ae hint hint_const hae
    simpa [integral_const, Measure.real_def] using hmono

/-- General void-probability bound: for any perturbed lattice `(p, U)` on `(Ω, P)`, bounded
measurable observation set `B ⊆ ℝ^d`, threshold `ε > 0`, and integer `M` such that at least `M`
lattice sites have hitting probability `≥ ε` uniformly over shifts `u ∈ [0, 1)^d`, there exists
`c > 0` depending only on `d` such that `ℙ(Ξ(B) = 0) ≤ exp(-c ε M / r^d) + (M / r^d) α_{1, ∞}(r)`
for all `r ≥ 1`. -/
theorem voidProb_le_of_good_sites {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : ∀ u ∈ ProbabilityTheory.halfOpenUnitCube d,
      (M : ℝ≥0∞) ≤ {i : Fin d → ℤ | ε ≤ hitProb d P p i u B}.encard) :
    ∃ c > 0, ∀ r : ℝ, 1 ≤ r →
      voidProbField d P p U B ≤
        Real.exp (-c * ε * (M : ℝ) / r ^ d) +
          ((M : ℝ) / r ^ d) * fieldAlpha d P p 1 ⊤ r := by
  obtain ⟨R_B, hB_sub⟩ := ProbabilityTheory.exists_subset_halfOpenCube_of_isBounded hBb
  have hB_eq : B ∩ ProbabilityTheory.halfOpenCube d R_B = B :=
    Set.inter_eq_self_of_subset_left hB_sub
  refine ⟨generalVoidConst d, generalVoidConst_pos d, fun r hr ↦ ?_⟩
  rw [← hB_eq]
  refine voidProb_le_of_good_sites_const hΞ
    (hBm.inter (ProbabilityTheory.measurableSet_halfOpenCube d R_B)) hε ?_ hr
  intro u hu
  simpa only [hB_eq] using hM u hu

end GeneralBound

/-! ### 2. Void-Probability Bound for Unions of Lattice Cubes -/

section LatticeCubeUnions

/-- Measurability of any finite union of unit lattice cells `latticeCube d k`. -/
theorem measurableSet_biUnion_latticeCube (d : ℕ) (I : Finset (Fin d → ℤ)) :
    MeasurableSet (⋃ k ∈ I, ProbabilityTheory.latticeCube d k) :=
  MeasurableSet.biUnion I.countable_toSet fun k _ ↦ ProbabilityTheory.measurableSet_latticeCube d k

/-- Lebesgue volume of any finite union of distinct unit lattice cells `latticeCube d k` equals
the cardinality `I.card`. -/
theorem volume_biUnion_latticeCube (d : ℕ) (I : Finset (Fin d → ℤ)) :
    (volume (⋃ k ∈ I, ProbabilityTheory.latticeCube d k)).toReal = (I.card : ℝ) := by
  have hvol : volume (⋃ k ∈ I, ProbabilityTheory.latticeCube d k) = (I.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset
      ((ProbabilityTheory.pairwise_disjoint_latticeCube d).pairwiseDisjoint (I : Set (Fin d → ℤ)))
      fun k _ ↦ ProbabilityTheory.measurableSet_latticeCube d k]
    simp
  rw [hvol, ENNReal.toReal_natCast]

private lemma iUnion_closedCube_eq_univ (d : ℕ) :
    (⋃ n : ℕ, ProbabilityTheory.closedCube d n) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine ⟨n, ProbabilityTheory.mem_closedCube.mpr fun i ↦ ?_⟩
  have habs : |x i| ≤ (n : ℝ) :=
    (PiLp.norm_apply_le x i).trans (by simpa [Real.norm_eq_abs] using hn.le)
  exact abs_le.mp habs

private lemma exists_closedCube_measure_ge_half (d : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ R : ℕ, (1 / 2 : ℝ≥0∞) ≤ μ (ProbabilityTheory.closedCube d R) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ μ (ProbabilityTheory.closedCube d n))
      Filter.atTop (nhds (1 : ℝ≥0∞)) := by
    have h1 := MeasureTheory.tendsto_measure_iUnion_atTop
      (ProbabilityTheory.monotone_closedCube d) (μ := μ)
    rwa [iUnion_closedCube_eq_univ d, measure_univ] at h1
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  exact (htend.eventually (Ici_mem_nhds hlt)).exists

/-- Smallest integer radius `R : ℕ` such that the centered closed cube `[-R, R]^d` captures at
least `1 / 2` of the mass of `μ`, defaulting to `0` when no such `R` exists. -/
def cubeTightRadius (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical
  exact if h : ∃ R : ℕ, (1 / 2 : ℝ≥0∞) ≤ μ (ProbabilityTheory.closedCube d R) then
    Nat.find h
  else 0

/-- Defining equation for `cubeTightRadius`. -/
theorem cubeTightRadius_def (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    cubeTightRadius d μ = by
      classical
      exact if h : ∃ R : ℕ, (1 / 2 : ℝ≥0∞) ≤ μ (ProbabilityTheory.closedCube d R) then
        Nat.find h
      else 0 := (rfl)

private lemma half_le_measureReal_closedCube_cubeTightRadius (d : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    (1 / 2 : ℝ) ≤ μ.real (ProbabilityTheory.closedCube d (cubeTightRadius d μ)) := by
  classical
  have hex := exists_closedCube_measure_ge_half d μ
  have hspec : (1 / 2 : ℝ≥0∞) ≤ μ (ProbabilityTheory.closedCube d (cubeTightRadius d μ)) := by
    rw [cubeTightRadius_def]
    split_ifs
    exact Nat.find_spec hex
  rw [Measure.real_def]
  have hle := ENNReal.toReal_mono (measure_ne_top μ _) hspec
  simpa using hle

/-- Positive constant depending only on the dimension `d` and marginal law `μ` of `p_0` in the
void-probability bound for unions of lattice cubes. -/
def cubeVoidConst (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  generalVoidConst d / (2 * (2 * (cubeTightRadius d μ : ℝ) + 1) ^ d)

/-- Defining equation for `cubeVoidConst`. -/
theorem cubeVoidConst_def (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    cubeVoidConst d μ =
      generalVoidConst d / (2 * (2 * (cubeTightRadius d μ : ℝ) + 1) ^ d) := (rfl)

/-- Positivity of `cubeVoidConst d μ` for every dimension `d` and measure `μ`. -/
theorem cubeVoidConst_pos (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    0 < cubeVoidConst d μ := by
  rw [cubeVoidConst_def]
  have hc := generalVoidConst_pos d
  positivity

private lemma closedCube_subset_biUnion_preimage_latticeCube (d R : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ ProbabilityTheory.halfOpenUnitCube d) :
    ProbabilityTheory.closedCube d R ⊆
      ⋃ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)),
        (fun x ↦ x + u) ⁻¹' ProbabilityTheory.latticeCube d j := by
  rw [ProbabilityTheory.mem_halfOpenUnitCube] at hu
  intro x hx
  rw [ProbabilityTheory.mem_closedCube] at hx
  let j : Fin d → ℤ := fun m ↦ ⌊x m + u m⌋
  refine Set.mem_iUnion₂.mpr
    ⟨j, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun m ↦ Finset.mem_Icc.mpr ?_), ?_⟩
  · have hxm := hx m
    have hum := hu m
    refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
    have hlt : ⌊x m + u m⌋ < (R : ℤ) + 1 :=
      Int.floor_lt.mpr (by push_cast; linarith)
    exact Int.lt_add_one_iff.mp hlt
  · rw [Set.mem_preimage, ProbabilityTheory.mem_latticeCube]
    intro m
    simp only [PiLp.add_apply, j]
    exact ⟨Int.floor_le (x m + u m), Int.lt_floor_add_one (x m + u m)⟩

private lemma exists_shifted_latticeCube_hit_ge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hΞ : IsPerturbedLattice d P p U)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ ProbabilityTheory.halfOpenUnitCube d) :
    let R := cubeTightRadius d (P.map (p 0))
    let ε₀ : ℝ := 1 / (2 * (2 * (R : ℝ) + 1) ^ d)
    ∃ j₀ : Fin d → ℤ, ε₀ ≤ P.real {ω | p 0 ω + u ∈ ProbabilityTheory.latticeCube d j₀} := by
  intro R ε₀
  have hprob : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  have hp0 : Measurable (p 0) := hΞ.isStationaryField.measurable_eval 0
  set μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := P.map (p 0)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply hp0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hhalf : (1 / 2 : ℝ) ≤ μ₀.real (ProbabilityTheory.closedCube d R) :=
    half_le_measureReal_closedCube_cubeTightRadius d μ₀
  let J : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hJcard : J.card = (2 * R + 1) ^ d := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 by omega]
  have hJne : J.Nonempty := Finset.card_pos.mp (by rw [hJcard]; positivity)
  have hcov := closedCube_subset_biUnion_preimage_latticeCube d R hu
  have hmeas_pre : ∀ j : Fin d → ℤ,
      MeasurableSet ((fun x ↦ x + u) ⁻¹' ProbabilityTheory.latticeCube d j) := fun j ↦
    (ProbabilityTheory.measurableSet_latticeCube d j).preimage (measurable_add_const u)
  have hsum_ge : (1 / 2 : ℝ) ≤
      ∑ j ∈ J, μ₀.real ((fun x ↦ x + u) ⁻¹' ProbabilityTheory.latticeCube d j) := by
    have hle_enn : μ₀ (ProbabilityTheory.closedCube d R) ≤
        ∑ j ∈ J, μ₀ ((fun x ↦ x + u) ⁻¹' ProbabilityTheory.latticeCube d j) :=
      (measure_mono hcov).trans (measure_biUnion_finset_le J _)
    have hle_real := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μ₀ _) hle_enn
    rw [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ₀ _)] at hle_real
    exact hhalf.trans hle_real
  have hex : ∃ j ∈ J, ε₀ ≤ μ₀.real ((fun x ↦ x + u) ⁻¹' ProbabilityTheory.latticeCube d j) := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ j ∈ J, μ₀.real ((fun x ↦ x + u) ⁻¹' ProbabilityTheory.latticeCube d j) <
        ∑ _ ∈ J, ε₀ :=
      Finset.sum_lt_sum_of_nonempty hJne fun j hj ↦ hcon j hj
    have hsum_ε : (∑ _ ∈ J, ε₀) = 1 / 2 := by
      rw [Finset.sum_const, hJcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul]
      have hden : (2 * (R : ℝ) + 1) ^ d ≠ 0 := by positivity
      dsimp only [ε₀]
      field_simp [hden]
      ring
    linarith
  obtain ⟨j₀, _, hj₀⟩ := hex
  refine ⟨j₀, ?_⟩
  have hmap : μ₀.real ((fun x ↦ x + u) ⁻¹' ProbabilityTheory.latticeCube d j₀) =
      P.real {ω | p 0 ω + u ∈ ProbabilityTheory.latticeCube d j₀} := by
    simp only [Measure.real_def, μ₀]
    rw [Measure.map_apply hp0 (hmeas_pre j₀)]
    rfl
  exact hmap ▸ hj₀

/-- Marginal-law explicit-constant void-probability bound for unions of lattice cubes: for any
perturbed lattice `(p, U)` on `(Ω, P)` and any finite union `B = ⋃ k ∈ I, (k + [0, 1)^d)` of unit
lattice cubes,
`ℙ(Ξ(B) = 0) ≤ exp(-cubeVoidConst d (P.map (p 0)) * |B| / r^d) + (|B| / r^d) α_{1, ∞}(r)`
for all `r ≥ 1`. -/
theorem voidProb_biUnion_latticeCube_le_of_marginal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U) (I : Finset (Fin d → ℤ)) {r : ℝ} (hr : 1 ≤ r) :
    let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
    voidProbField d P p U B ≤
      Real.exp (-cubeVoidConst d (P.map (p 0)) * (volume B).toReal / r ^ d) +
        ((volume B).toReal / r ^ d) * fieldAlpha d P p 1 ⊤ r := by
  intro B
  have hprob : IsProbabilityMeasure P := hΞ.isProbabilityMeasure
  let R : ℕ := cubeTightRadius d (P.map (p 0))
  let ε₀ : ℝ := 1 / (2 * (2 * (R : ℝ) + 1) ^ d)
  have hε₀ : 0 < ε₀ := by positivity
  have hM : ∀ u ∈ ProbabilityTheory.halfOpenUnitCube d,
      (I.card : ℝ≥0∞) ≤ {i : Fin d → ℤ | ε₀ ≤ hitProb d P p i u B}.encard := by
    intro u hu
    obtain ⟨j₀, hj₀⟩ := exists_shifted_latticeCube_hit_ge hΞ hu
    have hsub : (I.image (· - j₀) : Set (Fin d → ℤ)) ⊆
        {i : Fin d → ℤ | ε₀ ≤ hitProb d P p i u B} := by
      rintro i hi
      rw [Finset.mem_coe, Finset.mem_image] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      have hhit_eq : hitProb d P p (k - j₀) u (ProbabilityTheory.latticeCube d k) =
          P.real {ω | p 0 ω + u ∈ ProbabilityTheory.latticeCube d j₀} := by
        rw [hitProb_def]
        have hid := hΞ.isStationaryField.identDistrib_eval (k - j₀) 0
        have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) |
            TauCeti.latticePoint (k - j₀) + y + u ∈ ProbabilityTheory.latticeCube d k} :=
          (ProbabilityTheory.measurableSet_latticeCube d k).preimage
            ((measurable_const.add measurable_id).add measurable_const)
        have h1 : P.real {ω | TauCeti.latticePoint (k - j₀) + p (k - j₀) ω + u ∈
              ProbabilityTheory.latticeCube d k} =
            P.real {ω | TauCeti.latticePoint (k - j₀) + p 0 ω + u ∈
              ProbabilityTheory.latticeCube d k} := by
          simp only [Measure.real_def]
          exact congrArg ENNReal.toReal (hid.measure_mem_eq hmeas_set)
        rw [h1]
        refine congrArg P.real (Set.ext fun ω ↦ ?_)
        simp only [Set.mem_ofPred_eq, ProbabilityTheory.mem_latticeCube, PiLp.add_apply,
          TauCeti.latticePoint_apply, Pi.sub_apply, Int.cast_sub]
        constructor <;> intro h m <;> have hm := h m <;> constructor <;> linarith
      have hmono : hitProb d P p (k - j₀) u (ProbabilityTheory.latticeCube d k) ≤
          hitProb d P p (k - j₀) u B :=
        hitProb_mono d P p (k - j₀) u (Set.subset_biUnion_of_mem hk)
      exact hj₀.trans (hhit_eq.symm.trans_le hmono)
    have hcard_eq : (I.image (· - j₀)).card = I.card :=
      Finset.card_image_of_injective I fun _ _ h ↦ sub_left_inj.mp h
    have henc : ((I.image (· - j₀) : Set (Fin d → ℤ))).encard = (I.card : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, hcard_eq]
    exact_mod_cast (henc ▸ Set.encard_le_encard hsub)
  have hbound := voidProb_le_of_good_sites_const hΞ
    (measurableSet_biUnion_latticeCube d I) hε₀ hM hr
  have hvol : (I.card : ℝ) = (volume B).toReal :=
    (volume_biUnion_latticeCube d I).symm
  have hconst : generalVoidConst d * ε₀ = cubeVoidConst d (P.map (p 0)) := by
    dsimp only [ε₀, R]
    rw [cubeVoidConst_def]
    ring
  rw [hvol, neg_mul, hconst] at hbound
  simpa [B, mul_assoc] using hbound

/-- Void-probability bound for unions of lattice cubes: for any perturbed lattice `(p, U)` on
`(Ω, P)`, there exists a constant `c > 0` depending only on the dimension `d` and the marginal
law of `p_0` such that for every nonempty finite subset `I ⊂ ℤ^d` and
`B = ⋃ k ∈ I, (k + [0, 1)^d)`, `ℙ(Ξ(B) = 0) ≤ exp(-c |B| / r^d) + (|B| / r^d) α_{1, ∞}(r)`
for all `r ≥ 1`. -/
theorem voidProb_biUnion_latticeCube_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hΞ : IsPerturbedLattice d P p U) :
    ∃ c > 0, ∀ (I : Finset (Fin d → ℤ)), I.Nonempty →
      let B := ⋃ k ∈ I, ProbabilityTheory.latticeCube d k
      ∀ r : ℝ, 1 ≤ r →
        voidProbField d P p U B ≤
          Real.exp (-c * (volume B).toReal / r ^ d) +
            ((volume B).toReal / r ^ d) * fieldAlpha d P p 1 ⊤ r := by
  refine ⟨cubeVoidConst d (P.map (p 0)), cubeVoidConst_pos d (P.map (p 0)), ?_⟩
  intro I hI B r hr
  exact voidProb_biUnion_latticeCube_le_of_marginal hΞ I hr

end LatticeCubeUnions

end Papers.arxiv_2610_24650
