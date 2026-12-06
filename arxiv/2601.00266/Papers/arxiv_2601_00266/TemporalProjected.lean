module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.Errata
public import Papers.arxiv_2601_00266.ScroogeMomentProperties
public import Papers.arxiv_2601_00266.UniformPhaseDesign

import Mathlib.Analysis.Convex.Integral
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScroogeApprox
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# No-Resonance Criteria, Repaired App. D.2 Random-Phase Projected Bounds, and `deltaBeta`

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Sec. III.B.2 l.519–521, App. D.2
l.2045–2119): no-resonance monotonicity and geometric spectrum criterion, general
probability-measure projected-ensemble trace-norm bounds, repaired App. D.2 random-phase
projected-ensemble bounds and Markov concentration, and exact `deltaBeta` fluctuation identities
(continued with late-time `T → ∞` temporal projected convergence and non-vacuity witness in
`TemporalProjectedConvergence.lean`).

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. III.B.2
(Proposition 1, lines 519–521) and App. D.2 (lines 2045–2119).

## Formalization Notes
Repairs App. D.2 (`main_v8.tex` l.2070–2085) by retaining the Hilbert–Schmidt proxy variance
term (see `Errata.lean` and `README.md`).
-/

public section
noncomputable section

open MeasureTheory Metric Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Papers.arxiv_2601_00266

/-! ### 1. No-resonance monotonicity and base-`b` geometric spectrum criterion -/

section NoResonance

private lemma exists_perm_of_map_eq {α : Type*} {l : ℕ} {I J : Fin l → α}
    (hmap : (Finset.univ : Finset (Fin l)).val.map I = Finset.univ.val.map J) :
    ∃ π : Equiv.Perm (Fin l), (fun r ↦ I (π r)) = J := by
  classical
  have hcard (a : α) :
      Fintype.card {r : Fin l // J r = a} = Fintype.card {r : Fin l // I r = a} := by
    have hc := congrArg (Multiset.count a) hmap
    simp only [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map] at hc
    simpa only [Fintype.card_subtype, Finset.card_def, Finset.filter_val, Function.comp_def,
      eq_comm] using hc.symm
  let f : ∀ a : α, {r : Fin l // J r = a} ≃ {r : Fin l // I r = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcard a)
  exact ⟨((Equiv.sigmaFiberEquiv J).symm.trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv I), funext fun r ↦ (f (J r) ⟨r, rfl⟩).2⟩

/-- Monotonicity of the `m`-th no-resonance condition down to any order `l ≤ m`. -/
theorem HasNoResonanceCondition.of_le {d : Type*} {E : d → ℝ} {l m : ℕ} (hlm : l ≤ m)
    (hNR : HasNoResonanceCondition E m) : HasNoResonanceCondition E l := by
  classical
  rw [hasNoResonanceCondition_def] at hNR ⊢
  intro I J
  refine ⟨fun hsum ↦ ?_, fun ⟨π, hπ⟩ ↦ by rw [← hπ]; exact (Equiv.sum_comp π _).symm⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨1, Subsingleton.elim _ _⟩
  · let d₀ : d := I ⟨0, hl⟩
    let e : Fin l ⊕ Fin (m - l) ≃ Fin m :=
      (finSumFinEquiv (m := l) (n := m - l)).trans (finCongr (Nat.add_sub_of_le hlm))
    let I' : Fin m → d := fun t ↦ Sum.elim I (fun _ ↦ d₀) (e.symm t)
    let J' : Fin m → d := fun t ↦ Sum.elim J (fun _ ↦ d₀) (e.symm t)
    have hsum' : ∑ t : Fin m, E (I' t) = ∑ t : Fin m, E (J' t) := by
      rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
      simp only [I', J', Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [hsum]
    obtain ⟨π', hπ'⟩ := (hNR I' J').mp hsum'
    have hmap' : (Finset.univ : Finset (Fin m)).val.map I' = Finset.univ.val.map J' := by
      have h1 : (Finset.univ : Finset (Fin m)).val = Finset.univ.val.map π' :=
        congrArg Finset.val (Finset.univ_map_equiv_to_embedding π').symm
      rw [← hπ']
      conv_lhs => rw [h1, Multiset.map_map]
      rfl
    have hsplit (K : Fin l → d) :
        (Finset.univ : Finset (Fin m)).val.map (fun t ↦ Sum.elim K (fun _ ↦ d₀) (e.symm t)) =
          Finset.univ.val.map K + Multiset.replicate (m - l) d₀ := by
      have h1 : (Finset.univ : Finset (Fin m)).val = Finset.univ.val.map e :=
        congrArg Finset.val (Finset.univ_map_equiv_to_embedding e).symm
      rw [h1, Multiset.map_map]; simp only [Function.comp_def, Equiv.symm_apply_apply]
      have h2 : (Finset.univ : Finset (Fin l ⊕ Fin (m - l))).val =
          Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := by
        have hl : (Finset.univ.val.map (Sum.inl : Fin l → Fin l ⊕ Fin (m - l))).Nodup :=
          Finset.univ.nodup.map Sum.inl_injective
        have hr : (Finset.univ.val.map (Sum.inr : Fin (m - l) → Fin l ⊕ Fin (m - l))).Nodup :=
          Finset.univ.nodup.map Sum.inr_injective
        ext x
        rw [Multiset.count_add, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)]
        rcases x with i | j
        · rw [Multiset.count_eq_one_of_mem hl (Multiset.mem_map_of_mem _ (Finset.mem_univ i)),
            Multiset.count_eq_zero_of_notMem (by simp)]
        · rw [Multiset.count_eq_zero_of_notMem (by simp),
            Multiset.count_eq_one_of_mem hr (Multiset.mem_map_of_mem _ (Finset.mem_univ j))]
      rw [h2, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      congr 1; rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
    rw [hsplit I, hsplit J] at hmap'
    exact exists_perm_of_map_eq (add_right_cancel hmap')

private lemma multiset_pow_sum_eq_imp {b : ℕ} :
    ∀ N : ℕ, ∀ s t : Multiset ℕ, s.card < b → t.card < b →
      (s.map (b ^ ·)).sum = N → (t.map (b ^ ·)).sum = N → s = t
  | N, s, t, hs, ht, hNs, hNt => by
    rcases le_or_gt b 1 with hb1 | hb2
    · exact (Multiset.card_eq_zero.mp (by omega)).trans (Multiset.card_eq_zero.mp (by omega)).symm
    · have hmod (u : Multiset ℕ) (hu : u.card < b) :
          (u.map (b ^ ·)).sum % b = u.count 0 ∧
          (u.map (b ^ ·)).sum =
            (((u.filter (· ≠ 0)).map (· - 1)).map (b ^ ·)).sum * b + u.count 0 := by
        have hdecomp : u = Multiset.replicate (u.count 0) 0 + u.filter (· ≠ 0) := by
          ext x; by_cases hx : x = 0 <;> simp [Multiset.count_add, Multiset.mem_replicate, hx]
        have hsum_eq : (u.map (b ^ ·)).sum =
            (((u.filter (· ≠ 0)).map (· - 1)).map (b ^ ·)).sum * b + u.count 0 := by
          conv_lhs => rw [hdecomp]
          rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
            pow_zero, smul_eq_mul, mul_one, add_comm]
          congr 1; rw [← Multiset.sum_map_mul_right, Multiset.map_map]
          refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx ↦ ?_)
          have hx0 : x ≠ 0 := (Multiset.mem_filter.mp hx).2
          dsimp only [Function.comp_apply]
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        refine ⟨?_, hsum_eq⟩
        rw [hsum_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt ((Multiset.count_le_card 0 u).trans_lt hu)]
      have hm_s := hmod s hs; have hm_t := hmod t ht
      have hc0 : s.count 0 = t.count 0 := by rw [← hm_s.1, hNs, ← hNt, hm_t.1]
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · have hzero (u : Multiset ℕ) (hsu : (u.map (b ^ ·)).sum = 0) : u = 0 := by
          by_contra hu0; obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hu0
          have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (b ^ ·) hx)
          have : 0 < b ^ x := pow_pos (by omega) x; omega
        exact (hzero s hNs).trans (hzero t hNt).symm
      · let s' := (s.filter (· ≠ 0)).map (· - 1)
        let t' := (t.filter (· ≠ 0)).map (· - 1)
        let N' := (s'.map (b ^ ·)).sum
        have hs_eq : N = N' * b + s.count 0 := hNs.symm.trans hm_s.2
        have ht_eq : N = (t'.map (b ^ ·)).sum * b + t.count 0 := hNt.symm.trans hm_t.2
        have hNt' : (t'.map (b ^ ·)).sum = N' := by
          have h1 : N' * b + s.count 0 = (t'.map (b ^ ·)).sum * b + t.count 0 :=
            hs_eq.symm.trans ht_eq
          rw [hc0] at h1
          exact (mul_right_cancel₀ (by omega) (add_right_cancel h1)).symm
        have hlt : N' < N := by
          rcases Nat.eq_zero_or_pos N' with h0 | h0 <;> nlinarith [hs_eq, hNpos, hb2]
        have hst' := multiset_pow_sum_eq_imp N' s' t'
          (by simpa [s'] using (Multiset.card_le_card (Multiset.filter_le _ _)).trans_lt hs)
          (by simpa [t'] using (Multiset.card_le_card (Multiset.filter_le _ _)).trans_lt ht)
          rfl hNt'
        have hrec (u : Multiset ℕ) : u = Multiset.replicate (u.count 0) 0 +
            ((u.filter (· ≠ 0)).map (· - 1)).map (· + 1) := by
          have hmf : (u.filter (· ≠ 0)).map ((· + 1) ∘ (· - 1)) = u.filter (· ≠ 0) :=
            (Multiset.map_congr rfl fun x hx ↦ by
              have hx0 : x ≠ 0 := (Multiset.mem_filter.mp hx).2; dsimp; omega).trans
              (Multiset.map_id _)
          rw [Multiset.map_map, hmf]
          ext x; by_cases hx : x = 0 <;> simp [Multiset.count_add, Multiset.mem_replicate, hx]
        rw [hrec s, hrec t, hc0]
        exact congrArg (Multiset.replicate (t.count 0) 0 + ·) (congrArg (Multiset.map (· + 1)) hst')
  termination_by N _ _ => N
  decreasing_by exact hlt

/-- Base-`b` geometric spectrum `E p = b⁻¹ ^ idx p` satisfies the `k`-th no-resonance condition
whenever `k < b` and `idx : d → ℕ` is injective. -/
theorem hasNoResonanceCondition_pow_of_lt {d : Type*} {k b : ℕ} (hkb : k < b)
    {idx : d → ℕ} (hidx : Function.Injective idx) :
    HasNoResonanceCondition (fun p ↦ ((b : ℝ)⁻¹) ^ idx p) k := by
  rw [hasNoResonanceCondition_def]
  intro I J
  refine ⟨fun hsum ↦ ?_, fun ⟨π, hπ⟩ ↦ by rw [← hπ]; exact (Equiv.sum_comp π _).symm⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, Subsingleton.elim _ _⟩
  · have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    let M : ℕ :=
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun r ↦ max (idx (I r)) (idx (J r))
    have hMI (r) : idx (I r) ≤ M :=
      (le_max_left _ _).trans
        (Finset.le_sup' (fun r ↦ max (idx (I r)) (idx (J r))) (Finset.mem_univ r))
    have hMJ (r) : idx (J r) ≤ M :=
      (le_max_right _ _).trans
        (Finset.le_sup' (fun r ↦ max (idx (I r)) (idx (J r))) (Finset.mem_univ r))
    have hmul : ∑ r : Fin k, (b : ℝ) ^ M * ((b : ℝ)⁻¹) ^ idx (I r) =
        ∑ r : Fin k, (b : ℝ) ^ M * ((b : ℝ)⁻¹) ^ idx (J r) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
    have hrew (K : Fin k → d) (hMK : ∀ r, idx (K r) ≤ M) :
        ∑ r : Fin k, (b : ℝ) ^ M * ((b : ℝ)⁻¹) ^ idx (K r) =
          (((∑ r : Fin k, b ^ (M - idx (K r)) : ℕ) : ℝ)) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hb_pos.ne'), ← Nat.cast_pow,
        ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (hMK r)]
    rw [hrew I hMI, hrew J hMJ] at hmul
    have hnat : ∑ r : Fin k, b ^ (M - idx (I r)) = ∑ r : Fin k, b ^ (M - idx (J r)) := by
      exact_mod_cast hmul
    let sI := (Finset.univ : Finset (Fin k)).val.map (fun r ↦ M - idx (I r))
    let sJ := (Finset.univ : Finset (Fin k)).val.map (fun r ↦ M - idx (J r))
    have hsJ : (sJ.map (b ^ ·)).sum = (sI.map (b ^ ·)).sum := by
      simpa [sI, sJ, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using
        hnat.symm
    have hms := multiset_pow_sum_eq_imp (sI.map (b ^ ·)).sum sI sJ
      (by simpa [sI] using hkb) (by simpa [sJ] using hkb) rfl hsJ
    have hsub (K : Fin k → d) (hMK : ∀ r, idx (K r) ≤ M) :
        ((Finset.univ : Finset (Fin k)).val.map (fun r ↦ M - idx (K r))).map (M - ·) =
          Finset.univ.val.map (idx ∘ K) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      have := hMK r; dsimp; omega
    have hidx_map : (Finset.univ : Finset (Fin k)).val.map (idx ∘ I) =
        Finset.univ.val.map (idx ∘ J) := by
      rw [← hsub I hMI, ← hsub J hMJ]; exact congrArg (Multiset.map (M - ·)) hms
    have hmap : (Finset.univ : Finset (Fin k)).val.map I = Finset.univ.val.map J := by
      classical
      ext a
      have hc := congrArg (Multiset.count (idx a)) hidx_map
      simp only [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
        Function.comp_apply, hidx.eq_iff] at hc
      simpa only [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
        Function.comp_apply] using hc
    exact exists_perm_of_map_eq hmap

end NoResonance

/-! ### 2. Shared helpers and repaired App. D.2 random-phase projected bounds -/

section SharedHelpers

/-- Unitary multiplication preserves the squared `ℓ²` norm of any state vector. -/
theorem norm_sq_unitary_mulVec {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (ψ : d → ℂ) :
    ∑ p : d, ‖U.1.mulVec ψ p‖ ^ 2 = ∑ p : d, ‖ψ p‖ ^ 2 := by
  have hdot : dotProduct (star (U.1.mulVec ψ)) (U.1.mulVec ψ) = dotProduct (star ψ) ψ := by
    calc dotProduct (star (U.1.mulVec ψ)) (U.1.mulVec ψ)
        = dotProduct (star ψ ᵥ* (U.1ᴴ * U.1)) ψ := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      _ = dotProduct (star ψ) ψ := by
          rw [show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.vecMul_one]
  have hsum (v : d → ℂ) : ((∑ p : d, ‖v p‖ ^ 2 : ℝ) : ℂ) = dotProduct (star v) v := by
    rw [Complex.ofReal_sum, dotProduct]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.star_apply, Complex.ofReal_pow, ← Complex.mul_conj' (v p), ← Complex.star_def, mul_comm]
  exact Complex.ofReal_injective (by rw [hsum, hsum, hdot])

/-- Random-phase vectors in an arbitrary unitary eigenbasis `U` preserve unit `ℓ²` norm. -/
theorem norm_sq_unitary_randomPhase {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) {ψ₀ : d → ℂ} (hψ₀ : ∑ p : d, ‖ψ₀ p‖ ^ 2 = 1)
    (θ : d → sphere (0 : ℂ) 1) :
    ∑ p : d, ‖U.1.mulVec (randomPhaseVec ψ₀ θ) p‖ ^ 2 = 1 := by
  rw [norm_sq_unitary_mulVec, norm_sq_randomPhaseVec, hψ₀]

/-- Unitary time-evolved vectors in an arbitrary unitary eigenbasis `U` preserve unit `ℓ²` norm. -/
theorem norm_sq_unitary_timeEvolved {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (E : d → ℝ) {ψ₀ : d → ℂ} (hψ₀ : ∑ p : d, ‖ψ₀ p‖ ^ 2 = 1)
    (t : ℝ) :
    ∑ p : d, ‖U.1.mulVec (timeEvolvedVec E ψ₀ t) p‖ ^ 2 = 1 := by
  rw [norm_sq_unitary_mulVec, norm_sq_timeEvolvedVec, hψ₀]

private lemma isDensityMatrix_diagonal_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) {ψ₀ : d → ℂ} (hψ₀ : ∑ p : d, ‖ψ₀ p‖ ^ 2 = 1) :
    (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ).IsDensityMatrix := by
  have hdiag : (diagonalEnsemble ψ₀).IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_diagonalEnsemble ψ₀, by
      rw [trace_diagonalEnsemble]; exact (isDensityMatrix_pureStateProjector hψ₀).trace⟩
  refine Matrix.isDensityMatrix_iff.mpr ⟨hdiag.posSemidef.mul_mul_conjTranspose_same U.1, ?_⟩
  rw [Matrix.trace_mul_cycle, show U.1ᴴ * U.1 = 1 from Matrix.mem_unitaryGroup_iff'.mp U.2,
    Matrix.one_mul, hdiag.trace]

private lemma norm_entry_le_one_of_unit {d : Type*} [Fintype d] {ψ : d → ℂ}
    (hnorm : ∑ p : d, ‖ψ p‖ ^ 2 = 1) (p : d) : ‖ψ p‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, ← hnorm]
    exact Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖ψ q‖) (Finset.mem_univ p)

private lemma traceNorm_projectedMoment_le_one {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] {ψ : dA × dB → ℂ} (hnorm : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) : traceNorm (projectedMoment ψ k) ≤ 1 := by
  rw [traceNorm_of_posSemidef (posSemidef_projectedMoment ψ k), projectedMoment_def,
    Matrix.trace_sum, Complex.re_sum]
  have hterm (zB : dB) : ((((projOutcomeProb ψ zB : ℂ) ^ (1 - (k : ℤ))) •
      tensorPower k (condBlockProjector ψ zB)).trace).re = projOutcomeProb ψ zB := by
    rw [Matrix.trace_smul, trace_tensorPower, trace_condBlockProjector, smul_eq_mul,
      ← Complex.ofReal_zpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases eq_or_ne (projOutcomeProb ψ zB) 0 with h0 | hne
    · rw [h0, zero_pow (by omega), mul_zero]
    · rw [← zpow_natCast, ← zpow_add₀ hne, show 1 - (k : ℤ) + (k : ℤ) = 1 by omega, zpow_one]
  simp_rw [hterm]; rw [sum_projOutcomeProb, hnorm]

private lemma measurable_projectedMoment_entry {Ω dA dB : Type*} [MeasurableSpace Ω] [Fintype dA]
    [Fintype dB] {Ψ : Ω → dA × dB → ℂ} (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p))
    {k : ℕ} (hk : 1 ≤ k) (I J : Fin k → dA) :
    Measurable (fun ω ↦ projectedMoment (Ψ ω) k I J) := by
  have hzpow (r : ℝ) : ((r : ℂ) ^ (1 - (k : ℤ))) = (((r ^ (k - 1))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 : ℤ) - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, ← Complex.ofReal_zpow,
      zpow_neg, zpow_natCast]
  simp_rw [projectedMoment_apply, hzpow, tensorPower_apply, condBlockProjector_apply]
  refine Finset.measurable_sum Finset.univ fun zB _ ↦ ?_
  have hp_meas : Measurable (fun ω ↦ projOutcomeProb (Ψ ω) zB) := by
    simp_rw [projOutcomeProb_def]
    exact Finset.measurable_sum Finset.univ fun iA _ ↦ ((hΨ_meas (iA, zB)).norm).pow_const 2
  exact (Complex.continuous_ofReal.measurable.comp ((hp_meas.pow_const (k - 1)).inv)).mul <|
    Finset.measurable_prod Finset.univ fun r _ ↦
      (hΨ_meas (I r, zB)).mul (continuous_star.measurable.comp (hΨ_meas (J r, zB)))

private lemma measurable_unnormalizedProjectedMoment_entry {Ω dA dB : Type*} [MeasurableSpace Ω]
    [Fintype dB] (q : dB → ℝ) {Ψ : Ω → dA × dB → ℂ}
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) (k : ℕ) (I J : Fin k → dA) :
    Measurable (fun ω ↦ unnormalizedProjectedMoment q (Ψ ω) k I J) := by
  simp_rw [unnormalizedProjectedMoment_apply, tensorPower_apply, condBlockProjector_apply]
  exact Finset.measurable_sum Finset.univ fun zB _ ↦ measurable_const.mul <|
    Finset.measurable_prod Finset.univ fun r _ ↦
      (hΨ_meas (I r, zB)).mul (continuous_star.measurable.comp (hΨ_meas (J r, zB)))

private lemma integrable_projOutcomeProb_pow_of_unit {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [Fintype dB] {Ψ : Ω → dA × dB → ℂ}
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) (l : ℕ) (zB : dB) :
    Integrable (fun ω ↦ projOutcomeProb (Ψ ω) zB ^ l) μ := by
  have hp_meas : Measurable (fun ω ↦ projOutcomeProb (Ψ ω) zB) := by
    simp_rw [projOutcomeProb_def]
    exact Finset.measurable_sum Finset.univ fun iA _ ↦ ((hΨ_meas (iA, zB)).norm).pow_const 2
  refine Integrable.of_bound (hp_meas.pow_const l).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hp_le : projOutcomeProb (Ψ ω) zB ≤ 1 := by
    rw [← hΨ_norm ω, ← sum_projOutcomeProb]
    exact Finset.single_le_sum (fun b _ ↦ projOutcomeProb_nonneg (Ψ ω) b) (Finset.mem_univ zB)
  rw [Real.norm_of_nonneg (pow_nonneg (projOutcomeProb_nonneg (Ψ ω) zB) l)]
  exact pow_le_one₀ (projOutcomeProb_nonneg (Ψ ω) zB) hp_le

private lemma integrable_hsNorm_sq_proxy_sub {Ω dA dB : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Fintype dB] {k : ℕ} (q : dB → ℝ)
    (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) {Ψ : Ω → dA × dB → ℂ}
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) :
    Integrable (fun ω ↦ hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M) ^ 2) μ ∧
      Integrable (fun ω ↦ hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - M)) μ := by
  set F : Ω → Matrix (Fin k → dA) (Fin k → dA) ℂ :=
    fun ω ↦ unnormalizedProjectedMoment q (Ψ ω) k - M
  have hhs_cont : Continuous (hsNorm : Matrix (Fin k → dA) (Fin k → dA) ℂ → ℝ) := by
    rw [show (hsNorm : Matrix (Fin k → dA) (Fin k → dA) ℂ → ℝ) =
        fun A ↦ Real.sqrt (∑ i, ∑ j, (star (A j i) * A j i).re) from funext fun A ↦ by
      rw [← Real.sqrt_sq (hsNorm_nonneg A), hsNorm_sq]
      congr 1; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ Complex.continuous_re.comp ?_)
    have hij : Continuous (fun A : Matrix (Fin k → dA) (Fin k → dA) ℂ ↦ A j i) :=
      (continuous_apply i).comp (continuous_apply j)
    exact (continuous_star.comp hij).mul hij
  have hhs_meas : AEStronglyMeasurable (fun ω ↦ hsNorm (F ω)) μ :=
    hhs_cont.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries fun I J ↦
      ((measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J).sub
        measurable_const).aestronglyMeasurable)
  set B : ℝ := ∑ zB : dB, ‖(q zB : ℂ) ^ (1 - (k : ℤ))‖ + 1
  have hF_ent (ω : Ω) (I J : Fin k → dA) : ‖F ω I J‖ ≤ B + ‖M I J‖ := by
    have h1 : ‖unnormalizedProjectedMoment q (Ψ ω) k I J‖ ≤ B := by
      rw [unnormalizedProjectedMoment_apply]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun zB _ ↦ ?_).trans (by dsimp [B]; linarith))
      rw [norm_mul, tensorPower_apply, norm_prod]
      refine mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_)
      rw [condBlockProjector_apply, norm_mul, norm_star]
      simpa using mul_le_mul (norm_entry_le_one_of_unit (hΨ_norm ω) (I r, zB))
        (norm_entry_le_one_of_unit (hΨ_norm ω) (J r, zB)) (norm_nonneg _) zero_le_one
    exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
  set C2 : ℝ := ∑ I : Fin k → dA, ∑ J : Fin k → dA, (B + ‖M J I‖) ^ 2
  have hsq_le (ω : Ω) : hsNorm (F ω) ^ 2 ≤ C2 := by
    rw [hsNorm_sq]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun I _ ↦ Finset.sum_le_sum fun J _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF_ent ω J I) 2
  refine ⟨Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable hhs_meas) C2
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le ω),
    Integrable.of_bound hhs_meas (Real.sqrt C2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hsNorm_nonneg _), ← Real.sqrt_sq (hsNorm_nonneg _)]
      exact Real.sqrt_le_sqrt (hsq_le ω))⟩

/-- Integrability of `traceNorm (projectedMoment (Ψ ω) k - M)` for any normalized measurable
bipartite state family `Ψ`. -/
theorem integrable_traceNorm_projected_sub_const {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Fintype dB] {k : ℕ}
    (M : Matrix (Fin k → dA) (Fin k → dA) ℂ) {Ψ : Ω → dA × dB → ℂ} (hk : 1 ≤ k)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) :
    Integrable (fun ω ↦ traceNorm (projectedMoment (Ψ ω) k - M)) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ traceNorm (projectedMoment (Ψ ω) k - M)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
      fun I J ↦ ((measurable_projectedMoment_entry hΨ_meas hk I J).sub
        measurable_const).aestronglyMeasurable)
  refine Integrable.of_bound hm (1 + traceNorm M) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
  have htri := traceNorm_sub_le (projectedMoment (Ψ ω) k) 0 M
  simp only [sub_zero, zero_sub, traceNorm_neg] at htri
  linarith [traceNorm_projectedMoment_le_one (hΨ_norm ω) hk]

/-- Continuity of each coordinate of `U.1.mulVec (randomPhaseVec ψ₀ θ)` on the phase torus. -/
theorem randomPhase_coord_continuous {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (ψ₀ : d → ℂ) (p : d) :
    Continuous (fun θ : d → sphere (0 : ℂ) 1 ↦ U.1.mulVec (randomPhaseVec ψ₀ θ) p) := by
  simp only [Matrix.mulVec, dotProduct, randomPhaseVec_apply]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply j)))

/-- Continuity of each coordinate of `U.1.mulVec (timeEvolvedVec E ψ₀ t)` in time `t : ℝ`. -/
theorem timeEvolved_coord_continuous {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (E : d → ℝ) (ψ₀ : d → ℂ) (p : d) :
    Continuous (fun t : ℝ ↦ U.1.mulVec (timeEvolvedVec E ψ₀ t) p) := by
  simp only [Matrix.mulVec, dotProduct, timeEvolvedVec_apply]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).mul
      continuous_const)

/-- Exact entrywise formula for the diagonal-ensemble reduced diagonal weight
`((U * diagonalEnsemble ψ₀ * Uᴴ).partialTraceLeft z z).re`. -/
theorem partialTraceLeft_re_unitary_diagonalEnsemble_eq {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (U : Matrix (dA × dB) (dA × dB) ℂ)
    (ψ₀ : dA × dB → ℂ) (z : dB) :
    ((U * diagonalEnsemble ψ₀ * Uᴴ).partialTraceLeft z z).re =
      ∑ iA : dA, ∑ j : dA × dB, ‖U (iA, z) j * ψ₀ j‖ ^ 2 := by
  rw [Matrix.partialTraceLeft_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun iA _ ↦ ?_
  simp only [Matrix.mul_apply, diagonalEnsemble_def, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : U (iA, z) j * (‖ψ₀ j‖ ^ 2 : ℂ) * star (U (iA, z) j) =
      (‖U (iA, z) j * ψ₀ j‖ ^ 2 : ℂ) := by
    calc U (iA, z) j * (‖ψ₀ j‖ ^ 2 : ℂ) * star (U (iA, z) j)
        = (‖ψ₀ j‖ ^ 2 : ℂ) * (U (iA, z) j * (starRingEnd ℂ) (U (iA, z) j)) := by
            rw [Complex.star_def]; ring
      _ = (‖ψ₀ j‖ ^ 2 : ℂ) * ((‖U (iA, z) j‖ : ℂ) ^ 2) := by rw [Complex.mul_conj']
      _ = (‖U (iA, z) j * ψ₀ j‖ ^ 2 : ℂ) := by rw [norm_mul]; push_cast; ring
  rw [hmul, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- If `Re⟨z | (U diag(|ψ₀|²) Uᴴ)_B | z⟩ = 0`, then `U (iA, z) j * ψ₀ j = 0` for all `iA, j`. -/
theorem unitary_mul_eq_zero_of_partialTraceLeft_re_eq_zero {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (U : Matrix (dA × dB) (dA × dB) ℂ)
    {ψ₀ : dA × dB → ℂ} {z : dB}
    (hz : ((U * diagonalEnsemble ψ₀ * Uᴴ).partialTraceLeft z z).re = 0)
    (iA : dA) (j : dA × dB) : U (iA, z) j * ψ₀ j = 0 := by
  rw [partialTraceLeft_re_unitary_diagonalEnsemble_eq] at hz
  have hi : ∑ j : dA × dB, ‖U (iA, z) j * ψ₀ j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _).mp hz iA (Finset.mem_univ iA)
  have hj : ‖U (iA, z) j * ψ₀ j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- Zero reduced weight implies `projOutcomeProb (U *ᵥ randomPhaseVec ψ₀ θ) z = 0` everywhere. -/
theorem projOutcomeProb_randomPhase_eq_zero_of_partialTraceLeft_re_eq_zero {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (U : Matrix (dA × dB) (dA × dB) ℂ) {ψ₀ : dA × dB → ℂ} {z : dB}
    (hz : ((U * diagonalEnsemble ψ₀ * Uᴴ).partialTraceLeft z z).re = 0)
    (θ : dA × dB → sphere (0 : ℂ) 1) :
    projOutcomeProb (U.mulVec (randomPhaseVec ψ₀ θ)) z = 0 := by
  rw [projOutcomeProb_def]
  refine Finset.sum_eq_zero fun iA _ ↦ ?_
  have hcoord : U.mulVec (randomPhaseVec ψ₀ θ) (iA, z) = 0 := by
    simp only [Matrix.mulVec, dotProduct, randomPhaseVec_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 := unitary_mul_eq_zero_of_partialTraceLeft_re_eq_zero U hz iA j
    have hnorm0 : ‖U (iA, z) j‖ * ‖ψ₀ j‖ = 0 := by rw [← norm_mul, h0, norm_zero]
    rcases mul_eq_zero.mp hnorm0 with hU | hψ
    · rw [norm_eq_zero.mp hU, zero_mul]
    · rw [hψ, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [hcoord, norm_zero, zero_pow (by norm_num)]

/-- Zero reduced weight implies `projOutcomeProb (U *ᵥ timeEvolvedVec E ψ₀ t) z = 0` everywhere. -/
theorem projOutcomeProb_timeEvolved_eq_zero_of_partialTraceLeft_re_eq_zero {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (U : Matrix (dA × dB) (dA × dB) ℂ) (E : dA × dB → ℝ) {ψ₀ : dA × dB → ℂ} {z : dB}
    (hz : ((U * diagonalEnsemble ψ₀ * Uᴴ).partialTraceLeft z z).re = 0) (t : ℝ) :
    projOutcomeProb (U.mulVec (timeEvolvedVec E ψ₀ t)) z = 0 := by
  rw [projOutcomeProb_def]
  refine Finset.sum_eq_zero fun iA _ ↦ ?_
  have hcoord : U.mulVec (timeEvolvedVec E ψ₀ t) (iA, z) = 0 := by
    simp only [Matrix.mulVec, dotProduct, timeEvolvedVec_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc U (iA, z) j * (Complex.exp (-(Complex.I * (E j : ℂ) * (t : ℂ))) * ψ₀ j)
        = (U (iA, z) j * ψ₀ j) * Complex.exp (-(Complex.I * (E j : ℂ) * (t : ℂ))) := by ring
      _ = 0 := by rw [unitary_mul_eq_zero_of_partialTraceLeft_re_eq_zero U hz iA j, zero_mul]
  rw [hcoord, norm_zero, zero_pow (by norm_num)]

/-- General probability-measure projected-ensemble trace-norm bound around
`generalizedScroogeMoment σDiag k` in terms of outcome-probability moments and proxy variance. -/
theorem integral_traceNorm_sub_generalizedScrooge_le {Ω dA dB : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype dA] [DecidableEq dA] [Fintype dB]
    (σDiag : Matrix (dA × dB) (dA × dB) ℂ) {q : dB → ℝ} (hq : ∀ z, 0 ≤ q z)
    {Ψ : Ω → dA × dB → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hzero : ∀ z, q z = 0 → ∀ᵐ ω ∂μ, projOutcomeProb (Ψ ω) z = 0)
    (hΨ_norm : ∀ ω, ∑ p : dA × dB, ‖Ψ ω p‖ ^ 2 = 1)
    (hΨ_meas : ∀ p : dA × dB, Measurable (fun ω ↦ Ψ ω p)) :
    let S := generalizedScroogeMoment σDiag k
    ∫ ω, traceNorm (projectedMoment (Ψ ω) k - S) ∂μ ≤
      (∑ zB ∈ Finset.univ.filter (fun z ↦ 0 < q z),
        Real.sqrt (∫ ω, projOutcomeProb (Ψ ω) zB ^ 2 ∂μ) *
          Real.sqrt (1 - 2 / q zB ^ (k - 1) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (k - 1) ∂μ) +
            1 / q zB ^ (2 * k - 2) * (∫ ω, projOutcomeProb (Ψ ω) zB ^ (2 * k - 2) ∂μ))) +
      Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
        ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ^ 2 ∂μ) := by
  set S := generalizedScroogeMoment σDiag k
  have hint_hs := integrable_hsNorm_sq_proxy_sub (μ := μ) q S hΨ_norm hΨ_meas
  have hint_PS := integrable_traceNorm_projected_sub_const (μ := μ) S hk hΨ_norm hΨ_meas
  have hsym (ω) : Matrix.symSubspaceProj dA k * (unnormalizedProjectedMoment q (Ψ ω) k - S) =
      unnormalizedProjectedMoment q (Ψ ω) k - S := by
    rw [Matrix.mul_sub, symSubspaceProj_mul_unnormalizedProjectedMoment,
      symSubspaceProj_mul_generalizedScroogeMoment]
  have hint_YS : Integrable (fun ω ↦ traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - S)) μ :=
    Integrable.mono' (hint_hs.2.const_mul _)
      (continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
        fun I J ↦ ((measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J).sub
          measurable_const).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
        exact traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (hsym ω))
  have hmeas_PY : AEStronglyMeasurable (fun ω ↦
      traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k)) μ :=
    continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries
      fun I J ↦ ((measurable_projectedMoment_entry hΨ_meas hk I J).sub
        (measurable_unnormalizedProjectedMoment_entry q hΨ_meas k I J)).aestronglyMeasurable)
  have hint_PY : Integrable (fun ω ↦
      traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k)) μ :=
    Integrable.mono' (hint_PS.add hint_YS) hmeas_PY (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
      have htri := traceNorm_sub_le (projectedMoment (Ψ ω) k) S
        (unnormalizedProjectedMoment q (Ψ ω) k)
      rwa [traceNorm_sub_comm S] at htri)
  have htri : ∫ ω, traceNorm (projectedMoment (Ψ ω) k - S) ∂μ ≤
      (∫ ω, traceNorm (projectedMoment (Ψ ω) k - unnormalizedProjectedMoment q (Ψ ω) k) ∂μ) +
      ∫ ω, traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ∂μ := by
    rw [← integral_add hint_PY hint_YS]
    exact integral_mono hint_PS (hint_PY.add hint_YS) fun ω ↦
      traceNorm_sub_le (projectedMoment (Ψ ω) k) (unnormalizedProjectedMoment q (Ψ ω) k) S
  have hnorm :=
    integral_traceNorm_projectedMoment_sub_unnormalized_le_of_nonneg hq hk hzero hmeas_PY
      (integrable_projOutcomeProb_pow_of_unit hΨ_norm hΨ_meas 2)
      (integrable_projOutcomeProb_pow_of_unit hΨ_norm hΨ_meas (2 * k - 2))
  have hvar : ∫ ω, traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ∂μ ≤
      Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
        ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ^ 2 ∂μ) := by
    calc ∫ ω, traceNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ∂μ
        ≤ ∫ ω, Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) *
            hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ∂μ :=
          integral_mono hint_YS (hint_hs.2.const_mul _) fun ω ↦
            traceNorm_le_sqrt_symSubspaceDim_mul_hsNorm (hsym ω)
      _ = Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) *
            ∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ∂μ := integral_const_mul _ _
      _ ≤ Real.sqrt (Matrix.symSubspaceDim (Fintype.card dA) k) *
            Real.sqrt (∫ ω, hsNorm (unnormalizedProjectedMoment q (Ψ ω) k - S) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left
            (integral_le_sqrt_integral_sq hint_hs.2.aestronglyMeasurable hint_hs.1)
            (Real.sqrt_nonneg _)
      _ = _ := (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
  exact htri.trans (add_le_add hnorm hvar)

end SharedHelpers

/-! ### 2. Repaired App. D.2 random-phase projected-ensemble bounds and `deltaBeta` identities -/

section RandomPhaseProjected
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]

/-- Exact random-phase expectation of the conditional outcome probability `p(z)`:
`E_θ[p_z(θ)] = Re ⟨z | σ_B | z⟩`. -/
theorem integral_randomPhase_projOutcomeProb_one [DecidableEq dB]
    (U : Matrix.unitaryGroup (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ) (z : dB) :
    ∫ θ, projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z ∂phaseTorusMeasure (dA × dB) =
      ((U.1 * diagonalEnsemble ψ₀ * U.1ᴴ).partialTraceLeft z z).re := by
  let μRP := phaseTorusMeasure (dA × dB)
  have hcont (iA : dA) : Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
      pureStateProjector (U.1.mulVec (randomPhaseVec ψ₀ θ)) (iA, z) (iA, z)) := by
    simp_rw [pureStateProjector_apply]
    exact (randomPhase_coord_continuous U ψ₀ (iA, z)).mul
      (continuous_star.comp (randomPhase_coord_continuous U ψ₀ (iA, z)))
  have hint (iA : dA) : Integrable (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
      pureStateProjector (U.1.mulVec (randomPhaseVec ψ₀ θ)) (iA, z) (iA, z)) μRP :=
    (hcont iA).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC : ∫ θ, ((projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z : ℝ) : ℂ) ∂μRP =
      ∑ iA : dA, ensembleMoment μRP (fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)) 1
        (fun _ ↦ (iA, z)) (fun _ ↦ (iA, z)) := by
    have hpt (θ) : ((projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z : ℝ) : ℂ) =
        ∑ iA : dA, pureStateProjector (U.1.mulVec (randomPhaseVec ψ₀ θ)) (iA, z) (iA, z) := by
      rw [projOutcomeProb_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun iA _ ↦ ?_
      rw [pureStateProjector_apply, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    simp_rw [hpt, integral_finsetSum Finset.univ fun iA _ ↦ hint iA]
    refine Finset.sum_congr rfl fun iA _ ↦ ?_
    simp [ensembleMoment_apply, tensorPower_apply]
  have hRP1 (k l : dA × dB) :
      randomPhaseMoment ψ₀ 1 (fun _ ↦ k) (fun _ ↦ l) =
        if k = l then (‖ψ₀ k‖ ^ 2 : ℂ) else 0 := by
    rw [randomPhaseMoment_apply, Fin.prod_univ_one]
    have hbal : (∀ a : dA × dB, (Finset.univ.filter fun _ : Fin 1 ↦ k = a).card =
        (Finset.univ.filter fun _ : Fin 1 ↦ l = a).card) ↔ k = l := by
      refine ⟨fun h ↦ ?_, fun h a ↦ by rw [h]⟩
      have hk := h k
      simp only [Finset.univ_unique, Finset.filter_singleton, ↓reduceIte,
        Finset.card_singleton] at hk
      by_cases hlk : l = k
      · exact hlk.symm
      · simp [hlk] at hk
    rw [if_congr hbal rfl rfl]
  have hRHS : ∑ iA : dA,
      (tensorPower 1 U.1 * randomPhaseMoment ψ₀ 1 * tensorPower 1 U.1ᴴ)
        (fun _ ↦ (iA, z)) (fun _ ↦ (iA, z)) =
      (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ).partialTraceLeft z z := by
    let eSymm : (dA × dB) ≃ (Fin 1 → dA × dB) :=
      ⟨fun x _ ↦ x, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩
    rw [Matrix.partialTraceLeft_apply]
    refine Finset.sum_congr rfl fun iA _ ↦ ?_
    simp only [Matrix.mul_apply, tensorPower_apply, Fin.prod_univ_one, Matrix.conjTranspose_apply,
      diagonalEnsemble_def, Matrix.diagonal_apply]
    rw [← Equiv.sum_comp eSymm]
    simp_rw [← Equiv.sum_comp eSymm]
    simp only [eSymm, Equiv.coe_fn_mk, hRP1, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [ensembleMoment_unitary_randomPhaseVec U ψ₀ 1, hRHS] at hC
  have hre := congrArg Complex.re hC
  dsimp only [μRP] at hre
  rwa [integral_complex_ofReal, Complex.ofReal_re] at hre

private lemma proxy_norm_sub_unnorm_le_of_moments {σDiag : Matrix (dA × dB) (dA × dB) ℂ}
    {q : dB → ℝ} (hq : ∀ z, 0 ≤ q z) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σDiag z) ≤ 1)
    {M2 Mk1 M2k2 : dB → ℝ}
    (hM2 : ∀ z, 0 < q z → M2 z ≤ q z ^ 2 * (1 + hsNorm (normalizedCondMixedBlock σDiag z) ^ 2 /
      (1 - hsNorm (normalizedCondMixedBlock σDiag z))))
    (hMk1 : ∀ z, 0 < q z → q z ^ (k - 1) ≤ Mk1 z)
    (hM2k2 : ∀ z, 0 < q z → M2k2 z ≤ q z ^ (2 * k - 2) *
      (1 + (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm (normalizedCondMixedBlock σDiag z) ^ 2 /
        (1 - (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm (normalizedCondMixedBlock σDiag z)))) :
    ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < q z), Real.sqrt (M2 z) *
        Real.sqrt (1 - 2 / q z ^ (k - 1) * Mk1 z + 1 / q z ^ (2 * k - 2) * M2k2 z) ≤
      2 * Real.sqrt 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) := by
  calc ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < q z), Real.sqrt (M2 z) *
          Real.sqrt (1 - 2 / q z ^ (k - 1) * Mk1 z + 1 / q z ^ (2 * k - 2) * M2k2 z)
      ≤ ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < q z),
          2 * Real.sqrt 2 * (k : ℝ) * (q z * hsNorm (normalizedCondMixedBlock σDiag z)) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have hqz : 0 < q z := (Finset.mem_filter.mp hz).2
        set σhat := normalizedCondMixedBlock σDiag z
        have hhs_nn : 0 ≤ hsNorm σhat := hsNorm_nonneg σhat
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hhs_le4 : hsNorm σhat ≤ 1 / 4 := by
          have := hsmall z; nlinarith [show (1 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith]
        have hM2_le : M2 z ≤ 2 * q z ^ 2 := by
          have hnum : hsNorm σhat ^ 2 / (1 - hsNorm σhat) ≤ 1 := by
            rw [div_le_one (by linarith)]; nlinarith
          have := hM2 z hqz; nlinarith [sq_nonneg (q z)]
        have hsqrt1 : Real.sqrt (M2 z) ≤ Real.sqrt 2 * q z := by
          calc Real.sqrt (M2 z) ≤ Real.sqrt (2 * q z ^ 2) := Real.sqrt_le_sqrt hM2_le
            _ = Real.sqrt 2 * q z := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hqz.le]
        have hch_le : (Nat.choose (2 * k - 2) 2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
          have hnat : 2 * Nat.choose (2 * k - 2) 2 ≤ 4 * k ^ 2 := by
            rw [Nat.choose_two_right]
            have h1 := mul_comm 2 ((2 * k - 2) * (2 * k - 2 - 1) / 2) ▸
              Nat.div_mul_le_self ((2 * k - 2) * (2 * k - 2 - 1)) 2
            have h2 :=
              Nat.mul_le_mul (by omega : 2 * k - 2 ≤ 2 * k) (by omega : 2 * k - 2 - 1 ≤ 2 * k)
            linarith
          exact_mod_cast (by omega : Nat.choose (2 * k - 2) 2 ≤ 2 * k ^ 2)
        have hch_half : (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σhat ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_right hch_le hhs_nn; linarith [hsmall z]
        have hrad2 : 1 - 2 / q z ^ (k - 1) * Mk1 z + 1 / q z ^ (2 * k - 2) * M2k2 z ≤
            (2 * (k : ℝ) * hsNorm σhat) ^ 2 := by
          have hqpow1 : 0 < q z ^ (k - 1) := pow_pos hqz _
          have hqpow2 : 0 < q z ^ (2 * k - 2) := pow_pos hqz _
          have hmid : 2 ≤ 2 / q z ^ (k - 1) * Mk1 z := by
            have := mul_le_mul_of_nonneg_left (hMk1 z hqz) (by positivity : 0 ≤ 2 / q z ^ (k - 1))
            rwa [div_mul_cancel₀ _ hqpow1.ne'] at this
          have hhi : 1 / q z ^ (2 * k - 2) * M2k2 z ≤
              1 + (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σhat ^ 2 /
                (1 - (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σhat) := by
            have := mul_le_mul_of_nonneg_left (hM2k2 z hqz)
              (by positivity : 0 ≤ 1 / q z ^ (2 * k - 2))
            rwa [← mul_assoc, one_div_mul_cancel hqpow2.ne', one_mul] at this
          have hdiv : (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σhat ^ 2 /
              (1 - (Nat.choose (2 * k - 2) 2 : ℝ) * hsNorm σhat) ≤
              4 * (k : ℝ) ^ 2 * hsNorm σhat ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            have := mul_le_mul_of_nonneg_right hch_le (sq_nonneg (hsNorm σhat))
            nlinarith [sq_nonneg ((k : ℝ) * hsNorm σhat)]
          linarith [show (2 * (k : ℝ) * hsNorm σhat) ^ 2 = 4 * (k : ℝ) ^ 2 * hsNorm σhat ^ 2 by
            ring]
        have hsqrt2 : Real.sqrt (1 - 2 / q z ^ (k - 1) * Mk1 z + 1 / q z ^ (2 * k - 2) * M2k2 z) ≤
            2 * (k : ℝ) * hsNorm σhat :=
          (Real.sqrt_le_sqrt hrad2).trans_eq (Real.sqrt_sq (by positivity))
        calc Real.sqrt (M2 z) *
              Real.sqrt (1 - 2 / q z ^ (k - 1) * Mk1 z + 1 / q z ^ (2 * k - 2) * M2k2 z)
            ≤ (Real.sqrt 2 * q z) * (2 * (k : ℝ) * hsNorm σhat) :=
              mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _)
                (mul_nonneg (Real.sqrt_nonneg _) hqz.le)
          _ = 2 * Real.sqrt 2 * (k : ℝ) * (q z * hsNorm σhat) := by ring
    _ ≤ ∑ z : dB, 2 * Real.sqrt 2 * (k : ℝ) * (q z * hsNorm (normalizedCondMixedBlock σDiag z)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦
          mul_nonneg (by positivity) (mul_nonneg (hq z) (hsNorm_nonneg _))
    _ = 2 * Real.sqrt 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) := by
        rw [← Finset.mul_sum]

private lemma randomPhase_projOutcomeProb_moment_ub [DecidableEq dB]
    (U : Matrix.unitaryGroup (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ)
    (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) (z : dB)
    (hq : 0 < ((U.1 * diagonalEnsemble ψ₀ * U.1ᴴ).partialTraceLeft z z).re) (l : ℕ)
    (hl : (Nat.choose l 2 : ℝ) *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) < 1) :
    ∫ θ, projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z ^ l
        ∂phaseTorusMeasure (dA × dB) ≤
      ((U.1 * diagonalEnsemble ψ₀ * U.1ᴴ).partialTraceLeft z z).re ^ l *
        (1 + (Nat.choose l 2 : ℝ) *
          hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ^ 2 /
          (1 - (Nat.choose l 2 : ℝ) *
            hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z))) := by
  set σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  set qz : ℝ := (σDiag.partialTraceLeft z z).re
  have hσ := isDensityMatrix_diagonal_conj_unitary U hψ₀
  have hdiag := partialTraceLeft_diag_nonneg hσ.posSemidef z
  have hcond_eq : condMixedBlock σDiag z = (qz : ℂ) • normalizedCondMixedBlock σDiag z := by
    have hqz : σDiag.partialTraceLeft z z = (qz : ℂ) := Complex.ext rfl hdiag.2
    have hne : σDiag.partialTraceLeft z z ≠ 0 := fun h0 ↦ by
      dsimp only [qz] at hq; rw [h0, Complex.zero_re] at hq; linarith
    rw [normalizedCondMixedBlock_def, ← hqz, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hpow_eq : ∑ π : Equiv.Perm (Fin l),
      ((Matrix.replicaPerm (d := dA) π * tensorPower l (condMixedBlock σDiag z)).trace).re =
      qz ^ l * ∑ π : Equiv.Perm (Fin l),
        ((Matrix.replicaPerm (d := dA) π *
          tensorPower l (normalizedCondMixedBlock σDiag z)).trace).re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hcond_eq, tensorPower_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  refine (integral_randomPhase_projOutcomeProb_pow_le U ψ₀ z l).trans ?_
  rw [hpow_eq]
  exact mul_le_mul_of_nonneg_left
    (sum_re_trace_replicaPerm_mul_tensorPower_le
      (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hq) l hl)
    (pow_nonneg hq.le l)

/-- Repaired App. D.2 moment-sum normalization bound over the random-phase ensemble. -/
theorem randomPhase_proxy_moment_sum_le [DecidableEq dB]
    (U : Matrix.unitaryGroup (dA × dB) ℂ) {ψ₀ : dA × dB → ℂ}
    (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    let μRP := phaseTorusMeasure (dA × dB)
    let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
    (∑ zB ∈ Finset.univ.filter (fun z ↦ 0 < q z),
      Real.sqrt (∫ θ, projOutcomeProb (Ψ θ) zB ^ 2 ∂μRP) *
        Real.sqrt (1 - 2 / q zB ^ (k - 1) * (∫ θ, projOutcomeProb (Ψ θ) zB ^ (k - 1) ∂μRP) +
          1 / q zB ^ (2 * k - 2) * (∫ θ, projOutcomeProb (Ψ θ) zB ^ (2 * k - 2) ∂μRP))) ≤
      2 * Real.sqrt 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) := by
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  have hσ_psd : σDiag.PosSemidef := (posSemidef_diagonalEnsemble ψ₀).mul_mul_conjTranspose_same U.1
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ_psd z).1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine proxy_norm_sub_unnorm_le_of_moments hq_nn hk hsmall
    (fun z hz ↦ by
      have h2 := randomPhase_projOutcomeProb_moment_ub U ψ₀ hψ₀ z hz 2 (by
        have := hsmall z; have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        rw [Nat.choose_two_right]; norm_num
        nlinarith [hsNorm_nonneg (normalizedCondMixedBlock σDiag z)])
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at h2
      exact h2)
    (fun z _ ↦ by
      have hm := fun p ↦ (randomPhase_coord_continuous U ψ₀ p).measurable
      have hp1 : Integrable (fun θ ↦ projOutcomeProb (Ψ θ) z) μRP := by
        simpa using
          integrable_projOutcomeProb_pow_of_unit (norm_sq_unitary_randomPhase U hψ₀) hm 1 z
      have hpk1 := integrable_projOutcomeProb_pow_of_unit (μ := μRP)
        (norm_sq_unitary_randomPhase U hψ₀) hm (k - 1) z
      have hj := (convexOn_pow (k - 1)).map_integral_le (μ := μRP)
        (continuous_pow (k - 1)).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun θ ↦ projOutcomeProb_nonneg (Ψ θ) z) hp1 hpk1
      dsimp only [Ψ, μRP] at hj ⊢
      rwa [integral_randomPhase_projOutcomeProb_one] at hj)
    (fun z hz ↦ randomPhase_projOutcomeProb_moment_ub U ψ₀ hψ₀ z hz (2 * k - 2) (by
      have hnat : 2 * Nat.choose (2 * k - 2) 2 ≤ 4 * k ^ 2 := by
        rw [Nat.choose_two_right]
        have h1 := mul_comm 2 ((2 * k - 2) * (2 * k - 2 - 1) / 2) ▸
          Nat.div_mul_le_self ((2 * k - 2) * (2 * k - 2 - 1)) 2
        have h2 := Nat.mul_le_mul (by omega : 2 * k - 2 ≤ 2 * k) (by omega : 2 * k - 2 - 1 ≤ 2 * k)
        linarith
      have hch : (Nat.choose (2 * k - 2) 2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
        exact_mod_cast (by omega : Nat.choose (2 * k - 2) 2 ≤ 2 * k ^ 2)
      have := mul_le_mul_of_nonneg_right hch (hsNorm_nonneg (normalizedCondMixedBlock σDiag z))
      linarith [hsmall z]))

/-- App. D.2 normalization bound comparing `projectedMoment` to `unnormalizedProjectedMoment`
under the random-phase ensemble (`main_v8.tex` l.2087–2109). -/
theorem randomPhase_projected_norm_sub_proxy_le [DecidableEq dB]
    (U : Matrix.unitaryGroup (dA × dB) ℂ) {ψ₀ : dA × dB → ℂ}
    (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    ∫ θ, traceNorm (projectedMoment (U.1.mulVec (randomPhaseVec ψ₀ θ)) k -
        unnormalizedProjectedMoment q (U.1.mulVec (randomPhaseVec ψ₀ θ)) k)
        ∂phaseTorusMeasure (dA × dB) ≤
      2 * Real.sqrt 2 * (k : ℝ) *
        ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) := by
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  have hσ_psd : σDiag.PosSemidef := (posSemidef_diagonalEnsemble ψ₀).mul_mul_conjTranspose_same U.1
  have hq_nn (z : dB) : 0 ≤ q z := (partialTraceLeft_diag_nonneg hσ_psd z).1
  have hzero (z : dB) (hz0 : q z = 0) : ∀ᵐ θ ∂μRP, projOutcomeProb (Ψ θ) z = 0 :=
    Filter.Eventually.of_forall fun θ ↦
      projOutcomeProb_randomPhase_eq_zero_of_partialTraceLeft_re_eq_zero U.1 hz0 θ
  have hm (p : dA × dB) : Measurable (fun θ ↦ Ψ θ p) :=
    (randomPhase_coord_continuous U ψ₀ p).measurable
  have hmeas : AEStronglyMeasurable (fun θ ↦
      traceNorm (projectedMoment (Ψ θ) k - unnormalizedProjectedMoment q (Ψ θ) k)) μRP :=
    continuous_traceNorm.comp_aestronglyMeasurable (aestronglyMeasurable_matrix_of_entries fun I J ↦
      ((measurable_projectedMoment_entry hm hk I J).sub
        (measurable_unnormalizedProjectedMoment_entry q hm k I J)).aestronglyMeasurable)
  exact (integral_traceNorm_projectedMoment_sub_unnormalized_le_of_nonneg hq_nn hk hzero hmeas
    (integrable_projOutcomeProb_pow_of_unit (norm_sq_unitary_randomPhase U hψ₀) hm 2)
    (integrable_projOutcomeProb_pow_of_unit (norm_sq_unitary_randomPhase U hψ₀) hm
      (2 * k - 2))).trans (randomPhase_proxy_moment_sum_le U hψ₀ hk hsmall)

/-- Repaired App. D.2 expected trace-norm bound for the projected ensemble of the random-phase
ensemble, retaining the Hilbert–Schmidt proxy variance term around `generalizedScroogeMoment`. -/
theorem randomPhase_projected_bound [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ)
    {ψ₀ : dA × dB → ℂ} (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    let μRP := phaseTorusMeasure (dA × dB)
    let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
    ∫ θ, traceNorm (projectedMoment (Ψ θ) k - generalizedScroogeMoment σDiag k) ∂μRP ≤
      2 * Real.sqrt 2 * (k : ℝ) * ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
      Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
        ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψ θ) k -
          generalizedScroogeMoment σDiag k) ^ 2 ∂μRP) := by
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  have hσ_psd : σDiag.PosSemidef := (posSemidef_diagonalEnsemble ψ₀).mul_mul_conjTranspose_same U.1
  have hq_nn (z : dB) : 0 ≤ (σDiag.partialTraceLeft z z).re :=
    (partialTraceLeft_diag_nonneg hσ_psd z).1
  have hzero (z : dB) (hz0 : (σDiag.partialTraceLeft z z).re = 0) :
      ∀ᵐ θ ∂phaseTorusMeasure (dA × dB),
        projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z = 0 :=
    Filter.Eventually.of_forall fun θ ↦
      projOutcomeProb_randomPhase_eq_zero_of_partialTraceLeft_re_eq_zero U.1 hz0 θ
  exact (integral_traceNorm_sub_generalizedScrooge_le σDiag hq_nn hk hzero
    (norm_sq_unitary_randomPhase U hψ₀)
    fun p ↦ (randomPhase_coord_continuous U ψ₀ p).measurable).trans
    (add_le_add (randomPhase_proxy_moment_sum_le U hψ₀ hk hsmall) le_rfl)

/-- Trace-distance corollary of `randomPhase_projected_bound`. -/
theorem randomPhase_projected_traceDist_bound [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ)
    {ψ₀ : dA × dB → ℂ} (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    let μRP := phaseTorusMeasure (dA × dB)
    let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
    ∫ θ, traceDist (projectedMoment (Ψ θ) k) (generalizedScroogeMoment σDiag k) ∂μRP ≤
      (1 / 2) * (2 * Real.sqrt 2 * (k : ℝ) *
          ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
        Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
          ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψ θ) k -
            generalizedScroogeMoment σDiag k) ^ 2 ∂μRP)) := by
  simp_rw [traceDist_def, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (randomPhase_projected_bound U hψ₀ hk hsmall) (by positivity)

/-- Markov concentration bound for the projected ensemble under the random-phase ensemble. -/
theorem randomPhase_projected_prob_bound [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ)
    {ψ₀ : dA × dB → ℂ} (hψ₀ : ∑ p : dA × dB, ‖ψ₀ p‖ ^ 2 = 1) {k : ℕ} (hk : 1 ≤ k)
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 *
      hsNorm (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    let μRP := phaseTorusMeasure (dA × dB)
    let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
    (μRP {θ | δ < traceDist (projectedMoment (Ψ θ) k) (generalizedScroogeMoment σDiag k)}).toReal ≤
      ((1 / 2) * (2 * Real.sqrt 2 * (k : ℝ) *
          ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) +
        Real.sqrt ((Matrix.symSubspaceDim (Fintype.card dA) k : ℝ) *
          ∫ θ, hsNorm (unnormalizedProjectedMoment q (Ψ θ) k -
            generalizedScroogeMoment σDiag k) ^ 2 ∂μRP))) / δ := by
  have hint : Integrable (fun θ ↦ traceDist
      (projectedMoment (U.1.mulVec (randomPhaseVec ψ₀ θ)) k)
      (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k))
      (phaseTorusMeasure (dA × dB)) := by
    simp_rw [traceDist_def]
    exact (integrable_traceNorm_projected_sub_const (μ := phaseTorusMeasure (dA × dB))
      (generalizedScroogeMoment (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) k) hk
      (norm_sq_unitary_randomPhase U hψ₀)
      fun p ↦ (randomPhase_coord_continuous U ψ₀ p).measurable).const_mul (1 / 2)
  exact (markov_traceDist_bound hint hδ).trans (div_le_div_of_nonneg_right
    (randomPhase_projected_traceDist_bound U hψ₀ hk hsmall) hδ.le)

/-- Trace-norm bound comparing `generalizedScroogeMoment σDiag k` to its unnormalized Scrooge
mixture (`arXiv:2601.00266v3`, App. D.2, `main_v8.tex` l.2112). -/
theorem traceNorm_generalizedScroogeMoment_sub_unnormalized_le
    {σDiag : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σDiag.PosSemidef) {k : ℕ}
    (hsmall : ∀ z : dB, 4 * (k : ℝ) ^ 2 * hsNorm (normalizedCondMixedBlock σDiag z) ≤ 1) :
    traceNorm (generalizedScroogeMoment σDiag k -
        ∑ z : dB, (σDiag.partialTraceLeft z z) •
          unnormalizedScroogeMoment (normalizedCondMixedBlock σDiag z) k) ≤
      2 * (k : ℝ) *
        ∑ z : dB, (σDiag.partialTraceLeft z z).re * hsNorm (normalizedCondMixedBlock σDiag z) := by
  rw [generalizedScroogeMoment_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (traceNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  have hz := partialTraceLeft_diag_nonneg hσ z
  rw [← smul_sub, traceNorm_smul,
    show σDiag.partialTraceLeft z z = ((σDiag.partialTraceLeft z z).re : ℂ) from
      Complex.ext rfl hz.2,
    Complex.norm_real, Real.norm_of_nonneg hz.1, Complex.ofReal_re]
  rcases eq_or_lt_of_le hz.1 with hz0 | hzpos
  · rw [← hz0, zero_mul, zero_mul, mul_zero]
  · have hsc := traceNorm_scroogeMoment_sub_unnormalized_le
      (isDensityMatrix_normalizedCondMixedBlock hσ hzpos) (hsmall z)
    nlinarith [hzpos]

/-- Nonnegativity of `deltaBeta` for any matrix `U` and state vector `ψ₀`. -/
theorem deltaBeta_nonneg [DecidableEq dB] (U : Matrix (dA × dB) (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ) :
    0 ≤ deltaBeta U ψ₀ := by
  rw [deltaBeta_def]
  refine Finset.sum_nonneg fun zB _ ↦ div_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg (norm_nonneg _) 4) (sq_nonneg _)) ?_
  exact (partialTraceLeft_diag_nonneg
    ((posSemidef_diagonalEnsemble ψ₀).mul_mul_conjTranspose_same U) zB).1

private lemma randomPhaseMoment_two_apply [DecidableEq dB] (ψ₀ : dA × dB → ℂ)
    (K L : Fin 2 → dA × dB) :
    randomPhaseMoment ψ₀ 2 K L =
      (if K 0 = L 0 ∧ K 1 = L 1 then (‖ψ₀ (K 0)‖ ^ 2 * ‖ψ₀ (K 1)‖ ^ 2 : ℂ) else 0) +
      (if K 0 = L 1 ∧ K 1 = L 0 then (‖ψ₀ (K 0)‖ ^ 2 * ‖ψ₀ (K 1)‖ ^ 2 : ℂ) else 0) -
      (if K 0 = K 1 ∧ K 0 = L 0 ∧ K 0 = L 1 then (‖ψ₀ (K 0)‖ ^ 4 : ℂ) else 0) := by
  have hbal : (∀ a : dA × dB, (Finset.univ.filter fun r : Fin 2 ↦ K r = a).card =
      (Finset.univ.filter fun r : Fin 2 ↦ L r = a).card) ↔
      (K 0 = L 0 ∧ K 1 = L 1) ∨ (K 0 = L 1 ∧ K 1 = L 0) := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hK0 := h (K 0); have hK1 := h (K 1)
      simp only [Finset.card_filter, Fin.sum_univ_two] at hK0 hK1
      by_cases h00 : K 0 = L 0
      · left; refine ⟨h00, ?_⟩
        simp only [h00] at hK1
        by_cases h10 : L 0 = K 1 <;> by_cases h11 : L 1 = K 1 <;> simp_all
      · right
        have h01 : K 0 = L 1 := by
          by_cases h01 : L 1 = K 0
          · exact h01.symm
          · simp [Ne.symm h00, h01] at hK0
        refine ⟨h01, ?_⟩
        simp only [← h01] at hK1
        by_cases h10 : L 0 = K 1 <;> simp_all
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) a <;>
        simp only [Finset.card_filter, Fin.sum_univ_two, h0, h1, add_comm]
  rw [randomPhaseMoment_apply, Fin.prod_univ_two, if_congr hbal rfl rfl]
  by_cases h1 : K 0 = L 0 ∧ K 1 = L 1
  · rcases h1 with ⟨h0, h1'⟩
    rw [h0, h1']
    by_cases h01 : L 0 = L 1
    · rw [h01]; simp; ring
    · simp [h01, Ne.symm h01]
  · by_cases h2 : K 0 = L 1 ∧ K 1 = L 0
    · rcases h2 with ⟨h0, h2'⟩
      rw [h0, h2']
      by_cases h01 : L 1 = L 0
      · exact absurd ⟨h0.trans h01, h2'.trans h01.symm⟩ h1
      · simp [h01, Ne.symm h01, mul_comm]
    · have h3 : ¬(K 0 = K 1 ∧ K 0 = L 0 ∧ K 0 = L 1) := fun h ↦
        h1 ⟨h.2.1, h.1.symm.trans h.2.2⟩
      simp [h1, h2, h3]

/-- Exact random-phase second moment of the conditional outcome probability `p(z)`:
`E_θ[p_z(θ)²] = (Re ⟨z|σ_B|z⟩)² + ‖σ_{A|z}‖₂² - ∑_j |ψ₀(j)|⁴ (∑_{i_A} |U_{(i_A,z),j}|²)²`. -/
theorem integral_randomPhase_projOutcomeProb_sq_eq [DecidableEq dB]
    (U : Matrix.unitaryGroup (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ) (z : dB) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    ∫ θ, projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z ^ 2
        ∂phaseTorusMeasure (dA × dB) =
      (σDiag.partialTraceLeft z z).re ^ 2 + hsNorm (condMixedBlock σDiag z) ^ 2 -
        ∑ j : dA × dB, ‖ψ₀ j‖ ^ 4 * (∑ iA : dA, ‖U.1 (iA, z) j‖ ^ 2) ^ 2 := by
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  have hcont (I : Fin 2 → dA) : Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
      (tensorPower 2 (pureStateProjector (Ψ θ))) (fun r ↦ (I r, z)) (fun r ↦ (I r, z))) := by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact continuous_finsetProd _ fun r _ ↦
      (randomPhase_coord_continuous U ψ₀ (I r, z)).mul
        (continuous_star.comp (randomPhase_coord_continuous U ψ₀ (I r, z)))
  have hint (I : Fin 2 → dA) : Integrable (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦
      (tensorPower 2 (pureStateProjector (Ψ θ)))
        (fun r ↦ (I r, z)) (fun r ↦ (I r, z))) μRP :=
    (hcont I).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC : ∫ θ, ((projOutcomeProb (Ψ θ) z ^ 2 : ℝ) : ℂ) ∂μRP =
      ∑ I : Fin 2 → dA, ensembleMoment μRP Ψ 2
        (fun r ↦ (I r, z)) (fun r ↦ (I r, z)) := by
    have hpt (θ) : ((projOutcomeProb (Ψ θ) z ^ 2 : ℝ) : ℂ) = ∑ I : Fin 2 → dA,
        (tensorPower 2 (pureStateProjector (Ψ θ))) (fun r ↦ (I r, z)) (fun r ↦ (I r, z)) := by
      rw [Complex.ofReal_pow, projOutcomeProb_def, Complex.ofReal_sum, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [tensorPower_apply]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [pureStateProjector_apply, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    simp_rw [hpt, integral_finsetSum Finset.univ fun I _ ↦ hint I, ensembleMoment_apply]
  let eA : (dA × dA) ≃ (Fin 2 → dA) :=
    ⟨fun p ↦ ![p.1, p.2], fun f ↦ (f 0, f 1), fun ⟨_, _⟩ ↦ rfl,
      fun f ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩
  let eAB : ((dA × dB) × (dA × dB)) ≃ (Fin 2 → dA × dB) :=
    ⟨fun p ↦ ![p.1, p.2], fun f ↦ (f 0, f 1), fun ⟨_, _⟩ ↦ rfl,
      fun f ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)⟩
  let u : dA → (dA × dB) → ℂ := fun a k ↦ U.1 (a, z) k
  have hRHS : ∑ I : Fin 2 → dA,
      (tensorPower 2 U.1 * randomPhaseMoment ψ₀ 2 * tensorPower 2 U.1ᴴ)
        (fun r ↦ (I r, z)) (fun r ↦ (I r, z)) =
      σDiag.partialTraceLeft z z ^ 2 + (condMixedBlock σDiag z * condMixedBlock σDiag z).trace -
        ∑ j : dA × dB, (‖ψ₀ j‖ ^ 4 : ℂ) * (∑ iA : dA, (‖u iA j‖ ^ 2 : ℂ)) ^ 2 := by
    rw [← Equiv.sum_comp eA]
    simp only [Matrix.mul_apply, tensorPower_apply, Fin.prod_univ_two, Matrix.conjTranspose_apply,
      eA, Equiv.coe_fn_mk]
    simp_rw [← Equiv.sum_comp eAB]
    simp only [eAB, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      randomPhaseMoment_two_apply]
    change (∑ p : dA × dA, ∑ q : (dA × dB) × (dA × dB), (∑ r : (dA × dB) × (dA × dB),
        u p.1 r.1 * u p.2 r.2 *
          ((if r.1 = q.1 ∧ r.2 = q.2 then (‖ψ₀ r.1‖ ^ 2 * ‖ψ₀ r.2‖ ^ 2 : ℂ) else 0) +
           (if r.1 = q.2 ∧ r.2 = q.1 then (‖ψ₀ r.1‖ ^ 2 * ‖ψ₀ r.2‖ ^ 2 : ℂ) else 0) -
           (if r.1 = r.2 ∧ r.1 = q.1 ∧ r.1 = q.2 then (‖ψ₀ r.1‖ ^ 4 : ℂ) else 0))) *
        (star (u p.1 q.1) * star (u p.2 q.2))) = _
    have hsum_term (a₀ a₁ : dA) (k₀ k₁ l₀ l₁ : dA × dB) :
        u a₀ k₀ * u a₁ k₁ *
          ((if k₀ = l₀ ∧ k₁ = l₁ then (‖ψ₀ k₀‖ ^ 2 * ‖ψ₀ k₁‖ ^ 2 : ℂ) else 0) +
           (if k₀ = l₁ ∧ k₁ = l₀ then (‖ψ₀ k₀‖ ^ 2 * ‖ψ₀ k₁‖ ^ 2 : ℂ) else 0) -
           (if k₀ = k₁ ∧ k₀ = l₀ ∧ k₀ = l₁ then (‖ψ₀ k₀‖ ^ 4 : ℂ) else 0)) *
          (star (u a₀ l₀) * star (u a₁ l₁)) =
        (if k₀ = l₀ ∧ k₁ = l₁ then u a₀ k₀ * u a₁ k₁ * (‖ψ₀ k₀‖ ^ 2 * ‖ψ₀ k₁‖ ^ 2 : ℂ) *
            (star (u a₀ l₀) * star (u a₁ l₁)) else 0) +
          (if k₀ = l₁ ∧ k₁ = l₀ then u a₀ k₀ * u a₁ k₁ * (‖ψ₀ k₀‖ ^ 2 * ‖ψ₀ k₁‖ ^ 2 : ℂ) *
            (star (u a₀ l₀) * star (u a₁ l₁)) else 0) -
          (if k₀ = k₁ ∧ k₀ = l₀ ∧ k₀ = l₁ then u a₀ k₀ * u a₁ k₁ * (‖ψ₀ k₀‖ ^ 4 : ℂ) *
            (star (u a₀ l₀) * star (u a₁ l₁)) else 0) := by
      split_ifs <;> ring
    simp_rw [Finset.sum_mul, hsum_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsig (a₀ a₁ : dA) : condMixedBlock σDiag z a₀ a₁ =
        ∑ k : dA × dB, u a₀ k * (‖ψ₀ k‖ ^ 2 : ℂ) * star (u a₁ k) := by
      simp only [σDiag, u, condMixedBlock_apply, Matrix.mul_apply, diagonalEnsemble_def,
        Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hsum_p (g : dA × dA → ℂ) :
        (∑ p : dA × dA, g p) = ∑ a₀ : dA, ∑ a₁ : dA, g (a₀, a₁) := Fintype.sum_prod_type g
    have hsum_q (g : (dA × dB) × (dA × dB) → ℂ) :
        (∑ q : (dA × dB) × (dA × dB), g q) = ∑ q₁ : dA × dB, ∑ q₂ : dA × dB, g (q₁, q₂) :=
      Fintype.sum_prod_type g
    have hT1 : (∑ p : dA × dA, ∑ q : (dA × dB) × (dA × dB), ∑ r : (dA × dB) × (dA × dB),
        if r.1 = q.1 ∧ r.2 = q.2 then u p.1 r.1 * u p.2 r.2 *
          (‖ψ₀ r.1‖ ^ 2 * ‖ψ₀ r.2‖ ^ 2 : ℂ) * (star (u p.1 q.1) * star (u p.2 q.2)) else 0) =
        σDiag.partialTraceLeft z z ^ 2 := by
      have hite (a₀ a₁ : dA) (q₁ q₂ : dA × dB) :
          (∑ r₁ : dA × dB, ∑ r₂ : dA × dB, if r₁ = q₁ ∧ r₂ = q₂ then
            u a₀ r₁ * u a₁ r₂ * (‖ψ₀ r₁‖ ^ 2 * ‖ψ₀ r₂‖ ^ 2 : ℂ) *
              (star (u a₀ q₁) * star (u a₁ q₂)) else 0) =
            (u a₀ q₁ * (‖ψ₀ q₁‖ ^ 2 : ℂ) * star (u a₀ q₁)) *
              (u a₁ q₂ * (‖ψ₀ q₂‖ ^ 2 : ℂ) * star (u a₁ q₂)) := by
        rw [Finset.sum_eq_single q₁ (fun r₁ _ hr₁ ↦ Finset.sum_eq_zero fun r₂ _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hr₁)
          (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single q₂ (fun r₂ _ hr₂ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hr₂)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]; ring
      rw [hsum_p]
      simp only [hsum_q, hite]
      rw [← trace_condMixedBlock, Matrix.trace, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
      simp only [Matrix.diag_apply, hsig, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hT2 : (∑ p : dA × dA, ∑ q : (dA × dB) × (dA × dB), ∑ r : (dA × dB) × (dA × dB),
        if r.1 = q.2 ∧ r.2 = q.1 then u p.1 r.1 * u p.2 r.2 *
          (‖ψ₀ r.1‖ ^ 2 * ‖ψ₀ r.2‖ ^ 2 : ℂ) * (star (u p.1 q.1) * star (u p.2 q.2)) else 0) =
        (condMixedBlock σDiag z * condMixedBlock σDiag z).trace := by
      have hite (a₀ a₁ : dA) (q₁ q₂ : dA × dB) :
          (∑ r₁ : dA × dB, ∑ r₂ : dA × dB, if r₁ = q₂ ∧ r₂ = q₁ then
            u a₀ r₁ * u a₁ r₂ * (‖ψ₀ r₁‖ ^ 2 * ‖ψ₀ r₂‖ ^ 2 : ℂ) *
              (star (u a₀ q₁) * star (u a₁ q₂)) else 0) =
            (u a₀ q₂ * (‖ψ₀ q₂‖ ^ 2 : ℂ) * star (u a₁ q₂)) *
              (u a₁ q₁ * (‖ψ₀ q₁‖ ^ 2 : ℂ) * star (u a₀ q₁)) := by
        rw [Finset.sum_eq_single q₂ (fun r₁ _ hr₁ ↦ Finset.sum_eq_zero fun r₂ _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hr₁)
          (fun h ↦ (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single q₁ (fun r₂ _ hr₂ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 hr₂)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h]; ring
      rw [hsum_p]
      simp only [hsum_q, hite]
      rw [Matrix.trace]; refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, hsig]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hT3 : (∑ p : dA × dA, ∑ q : (dA × dB) × (dA × dB), ∑ r : (dA × dB) × (dA × dB),
        if r.1 = r.2 ∧ r.1 = q.1 ∧ r.1 = q.2 then u p.1 r.1 * u p.2 r.2 *
          (‖ψ₀ r.1‖ ^ 4 : ℂ) * (star (u p.1 q.1) * star (u p.2 q.2)) else 0) =
        ∑ j : dA × dB, (‖ψ₀ j‖ ^ 4 : ℂ) * (∑ iA : dA, (‖u iA j‖ ^ 2 : ℂ)) ^ 2 := by
      have hite (a₀ a₁ : dA) (q₁ q₂ : dA × dB) :
          (∑ r₁ : dA × dB, ∑ r₂ : dA × dB, if r₁ = r₂ ∧ r₁ = q₁ ∧ r₁ = q₂ then
            u a₀ r₁ * u a₁ r₂ * (‖ψ₀ r₁‖ ^ 4 : ℂ) *
              (star (u a₀ q₁) * star (u a₁ q₂)) else 0) =
            if q₁ = q₂ then
              (‖ψ₀ q₁‖ ^ 4 : ℂ) * (u a₀ q₁ * star (u a₀ q₁)) *
                (u a₁ q₁ * star (u a₁ q₁)) else 0 := by
        split_ifs with hq
        · rw [Finset.sum_eq_single q₁ (fun r₁ _ hr₁ ↦ Finset.sum_eq_zero fun r₂ _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hr₁)
            (fun h ↦ (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single q₁ (fun r₂ _ hr₂ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hr₂)
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, hq⟩ h, ← hq]; ring
        · exact Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (h.2.1.symm.trans h.2.2) hq
      rw [hsum_p]
      simp only [hsum_q, hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset dA))
        (t := (Finset.univ : Finset (dA × dB)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq, Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
      simp only [Complex.star_def, Complex.mul_conj']
      ring
    rw [hT1, hT2, hT3]
  rw [ensembleMoment_unitary_randomPhaseVec U ψ₀ 2, hRHS] at hC
  have hre := congrArg Complex.re hC
  dsimp only [μRP] at hre
  rw [integral_complex_ofReal, Complex.ofReal_re] at hre
  have hσ_psd : σDiag.PosSemidef := (posSemidef_diagonalEnsemble ψ₀).mul_mul_conjTranspose_same U.1
  have hdiag := partialTraceLeft_diag_nonneg hσ_psd z
  have hq2 : (σDiag.partialTraceLeft z z ^ 2).re = (σDiag.partialTraceLeft z z).re ^ 2 := by
    rw [sq, Complex.mul_re, hdiag.2, mul_zero, sub_zero, sq]
  have hhs : (condMixedBlock σDiag z * condMixedBlock σDiag z).trace.re =
      hsNorm (condMixedBlock σDiag z) ^ 2 :=
    (hsNorm_sq_of_isHermitian (isHermitian_condMixedBlock hσ_psd.isHermitian z)).symm
  have hsum_re : (∑ j : dA × dB,
      (‖ψ₀ j‖ ^ 4 : ℂ) * (∑ iA : dA, (‖u iA j‖ ^ 2 : ℂ)) ^ 2).re =
      ∑ j : dA × dB, ‖ψ₀ j‖ ^ 4 * (∑ iA : dA, ‖U.1 (iA, z) j‖ ^ 2) ^ 2 := by
    simp only [u, ← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [Complex.sub_re, Complex.add_re, hq2, hhs, hsum_re] at hre
  exact hre

/-- Exact identity relating `deltaBeta U.1 ψ₀` to the random-phase probability fluctuations
and conditional-block Hilbert–Schmidt norms. -/
theorem deltaBeta_eq_sum_fluctuation [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ)
    (ψ₀ : dA × dB → ℂ) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    let μRP := phaseTorusMeasure (dA × dB)
    let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
    deltaBeta U.1 ψ₀ = ∑ z : dB, (hsNorm (condMixedBlock σDiag z) ^ 2 -
      ∫ θ, (projOutcomeProb (Ψ θ) z - q z) ^ 2 ∂μRP) / q z := by
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
  let μRP := phaseTorusMeasure (dA × dB)
  let Ψ := fun θ ↦ U.1.mulVec (randomPhaseVec ψ₀ θ)
  rw [deltaBeta_def]
  refine Finset.sum_congr rfl fun z _ ↦ congrArg (· / q z) ?_
  have hcont : Continuous (fun θ : dA × dB → sphere (0 : ℂ) 1 ↦ projOutcomeProb (Ψ θ) z) := by
    simp_rw [projOutcomeProb_def]
    exact continuous_finsetSum _ fun iA _ ↦
      ((randomPhase_coord_continuous U ψ₀ (iA, z)).norm).pow 2
  have hp1 : Integrable (fun θ ↦ projOutcomeProb (Ψ θ) z) μRP :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp2 : Integrable (fun θ ↦ projOutcomeProb (Ψ θ) z ^ 2) μRP :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp : ∫ θ, (projOutcomeProb (Ψ θ) z - q z) ^ 2 ∂μRP =
      (∫ θ, projOutcomeProb (Ψ θ) z ^ 2 ∂μRP) - q z ^ 2 := by
    rw [show (fun θ ↦ (projOutcomeProb (Ψ θ) z - q z) ^ 2) =
        fun θ ↦ projOutcomeProb (Ψ θ) z ^ 2 - 2 * q z * projOutcomeProb (Ψ θ) z + q z ^ 2 by
      funext θ; ring]
    rw [integral_sub_add_real hp2 (hp1.const_mul (2 * q z)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_randomPhase_projOutcomeProb_one]
    dsimp only [q, σDiag]; ring
  rw [hexp, integral_randomPhase_projOutcomeProb_sq_eq]
  ring

/-- Upper bound `deltaBeta U.1 ψ₀ ≤ ∑ z, q z * hsNorm (normalizedCondMixedBlock σDiag z) ^ 2`. -/
theorem deltaBeta_le_sum_hsNorm_sq [DecidableEq dB] (U : Matrix.unitaryGroup (dA × dB) ℂ)
    (ψ₀ : dA × dB → ℂ) :
    let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
    let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
    deltaBeta U.1 ψ₀ ≤ ∑ z : dB, q z * hsNorm (normalizedCondMixedBlock σDiag z) ^ 2 := by
  rw [deltaBeta_eq_sum_fluctuation]
  let σDiag := U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
  have hσ_psd : σDiag.PosSemidef := (posSemidef_diagonalEnsemble ψ₀).mul_mul_conjTranspose_same U.1
  let q : dB → ℝ := fun z ↦ (σDiag.partialTraceLeft z z).re
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hz := partialTraceLeft_diag_nonneg hσ_psd z
  have hfluc :
      0 ≤ ∫ θ, (projOutcomeProb (U.1.mulVec (randomPhaseVec ψ₀ θ)) z - q z) ^ 2
        ∂phaseTorusMeasure (dA × dB) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases hz.1.eq_or_lt with hq0 | hqpos
  · dsimp only [q, σDiag] at hq0 ⊢; rw [← hq0, div_zero, zero_mul]
  · refine (div_le_div_of_nonneg_right (sub_le_self _ hfluc) hqpos.le).trans_eq ?_
    have hqz : σDiag.partialTraceLeft z z = ((σDiag.partialTraceLeft z z).re : ℂ) :=
      Complex.ext rfl hz.2
    conv_rhs =>
      rw [normalizedCondMixedBlock_def, hqz, ← Complex.ofReal_inv, hsNorm_smul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hqpos.le), mul_pow, inv_pow]
    dsimp only [q, σDiag] at hqpos ⊢
    field_simp [hqpos.ne']

end RandomPhaseProjected

end Papers.arxiv_2601_00266
