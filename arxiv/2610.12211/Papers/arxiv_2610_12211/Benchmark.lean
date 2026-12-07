module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12211.Model

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Proposition 1: Local Benchmark $V_n$, Target-Only Optimality, and Verifier Garbling

Formalizes eqs. (1)–(2) and Proposition 1 (`prop:coverage`) of Section 2:
- `coverageVal f n w` ($V_n(w)$): weighted maximum coverage over `ListCand Y n`.
- `stopVal f w` and `Vg f G n w` ($V_n^G(w)$): backward-induction optimum for an arbitrary
  binary-input verification channel `G : DiscreteChannel Bool Bool`.
- `Proto.IsBlind`: protocols whose auxiliary call kernels do not depend on `Θ`.
- `prop1_upper_blind`, `prop1_upper`, `prop1_attain`, `prop1_best`, `Vg_exactVerifier_eq`,
  `Vg_le_Vn`, and the unique-answer top-$(n + 1)$ characterization `Vn_uniq_top`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

section LocalBenchmark

variable {Θ Y : Type*} [Fintype Θ] [Fintype Y]

/-- Weighted maximum coverage value $V_n(w) = \max_{L \in \mathcal{L}_n} \sum_\theta w_\theta
c_{\theta L}$ of eq. (1). -/
def coverageVal (f : Θ → Y → Bool) (n : ℕ) (w : Θ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun L : ListCand Y n ↦ ∑ θ : Θ, w θ * cov f θ L.val

lemma coverageVal_def (f : Θ → Y → Bool) (n : ℕ) (w : Θ → ℝ) :
    coverageVal f n w =
      Finset.univ.sup' Finset.univ_nonempty fun L : ListCand Y n ↦
        ∑ θ : Θ, w θ * cov f θ L.val := by rfl

lemma sum_cov_le_coverageVal (f : Θ → Y → Bool) (n : ℕ) (w : Θ → ℝ) (L : ListCand Y n) :
    ∑ θ : Θ, w θ * cov f θ L.val ≤ coverageVal f n w :=
  Finset.le_sup' (fun L' : ListCand Y n ↦ ∑ θ : Θ, w θ * cov f θ L'.val) (Finset.mem_univ L)

lemma exists_listCand_eq_coverageVal (f : Θ → Y → Bool) (n : ℕ) (w : Θ → ℝ) :
    ∃ L : ListCand Y n, ∑ θ : Θ, w θ * cov f θ L.val = coverageVal f n w := by
  obtain ⟨L, _, hL⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun L' : ListCand Y n ↦ ∑ θ : Θ, w θ * cov f θ L'.val)
  exact ⟨L, hL.symm⟩

lemma coverageVal_nonneg (f : Θ → Y → Bool) (n : ℕ) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    0 ≤ coverageVal f n w := by
  refine le_trans ?_ (sum_cov_le_coverageVal f n w default)
  exact Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hw θ) (cov_nonneg f θ _)

lemma coverageVal_le_sum (f : Θ → Y → Bool) (n : ℕ) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    coverageVal f n w ≤ ∑ θ : Θ, w θ := by
  rw [coverageVal_def]
  refine Finset.sup'_le _ _ fun L _ ↦ Finset.sum_le_sum fun θ _ ↦ ?_
  exact mul_le_of_le_one_right (hw θ) (cov_le_one f θ L.val)

lemma coverageVal_smul (f : Θ → Y → Bool) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (w : Θ → ℝ) :
    coverageVal f n (fun θ ↦ c * w θ) = c * coverageVal f n w := by
  obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal f n (fun θ ↦ c * w θ)
  obtain ⟨L', hL'⟩ := exists_listCand_eq_coverageVal f n w
  refine le_antisymm ?_ ?_
  · rw [← hL]
    have hmul : ∑ θ : Θ, c * w θ * cov f θ L.val = c * ∑ θ : Θ, w θ * cov f θ L.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (sum_cov_le_coverageVal f n w L) hc
  · rw [← hL']
    have hmul : c * ∑ θ : Θ, w θ * cov f θ L'.val = ∑ θ : Θ, c * w θ * cov f θ L'.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [hmul]
    exact sum_cov_le_coverageVal f n (fun θ ↦ c * w θ) L'

lemma coverageVal_mono_budget (f : Θ → Y → Bool) {m n : ℕ} (hmn : m ≤ n) (w : Θ → ℝ) :
    coverageVal f m w ≤ coverageVal f n w := by
  rw [coverageVal_def]
  refine Finset.sup'_le _ _ fun L _ ↦ ?_
  exact sum_cov_le_coverageVal f n w ⟨L.val, L.card_le.trans (by omega)⟩

lemma coverageVal_pos_of_pos (f : Θ → Y → Bool) (n : ℕ) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ)
    {θ₀ : Θ} (hw0 : 0 < w θ₀) (hacc : ∃ y, f θ₀ y = true) : 0 < coverageVal f n w := by
  obtain ⟨y, hy⟩ := hacc
  let L : ListCand Y n := ⟨{y}, by simp⟩
  have hcov : cov f θ₀ L.val = 1 := by simp [L, hy]
  have hterm : 0 < w θ₀ * cov f θ₀ L.val := by rw [hcov, mul_one]; exact hw0
  have hle : w θ₀ * cov f θ₀ L.val ≤ ∑ θ : Θ, w θ * cov f θ L.val :=
    Finset.single_le_sum (fun θ _ ↦ mul_nonneg (hw θ) (cov_nonneg f θ L.val)) (Finset.mem_univ θ₀)
  exact lt_of_lt_of_le hterm (hle.trans (sum_cov_le_coverageVal f n w L))

end LocalBenchmark

/-! ### Blind protocols and backward-induction optimal value `Vg` -/

section Blind

/-- A protocol is blind when every auxiliary call kernel is independent of the world `Θ`. -/
@[expose] def Proto.IsBlind {Θ Y Z : Type*} : Proto Θ Y Z → Prop
  | .stop _ => True
  | .verify _ next => IsBlind (next true) ∧ IsBlind (next false)
  | .call K next => (∀ θ θ', K θ = K θ') ∧ ∀ z, IsBlind (next z)
  | .rand _ next => ∀ z, IsBlind (next z)

lemma Proto.IsTargetOnly.isBlind {Θ Y Z : Type*} :
    ∀ {t : Proto Θ Y Z}, t.IsTargetOnly → t.IsBlind
  | .stop _, _ => trivial
  | .verify _ _, h => ⟨IsTargetOnly.isBlind h.1, IsTargetOnly.isBlind h.2⟩
  | .call _ _, h => h.elim
  | .rand _ _, h => fun z ↦ IsTargetOnly.isBlind (h z)

end Blind

section BellmanVg

variable {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]

/-- Best expected acceptance from stopping immediately without further verifications. -/
def stopVal (f : Θ → Y → Bool) (w : Θ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun y : Y ↦ ∑ θ : Θ, w θ * (if f θ y then 1 else 0)

lemma stopVal_def (f : Θ → Y → Bool) (w : Θ → ℝ) :
    stopVal f w =
      Finset.univ.sup' Finset.univ_nonempty fun y : Y ↦
        ∑ θ : Θ, w θ * (if f θ y then 1 else 0) := by rfl

lemma exists_stopVal (f : Θ → Y → Bool) (w : Θ → ℝ) :
    ∃ y : Y, ∑ θ : Θ, w θ * (if f θ y then 1 else 0) = stopVal f w := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun y' : Y ↦ ∑ θ : Θ, w θ * (if f θ y' then 1 else 0))
  exact ⟨y, hy.symm⟩

lemma stop_le_stopVal (f : Θ → Y → Bool) (w : Θ → ℝ) (y : Y) :
    ∑ θ : Θ, w θ * (if f θ y then 1 else 0) ≤ stopVal f w :=
  Finset.le_sup' (fun y' : Y ↦ ∑ θ : Θ, w θ * (if f θ y' then 1 else 0)) (Finset.mem_univ y)

lemma stopVal_nonneg (f : Θ → Y → Bool) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) : 0 ≤ stopVal f w := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  refine le_trans ?_ (stop_le_stopVal f w y₀)
  exact Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hw θ) (by split_ifs <;> norm_num)

lemma stopVal_smul (f : Θ → Y → Bool) {c : ℝ} (hc : 0 ≤ c) (w : Θ → ℝ) :
    stopVal f (fun θ ↦ c * w θ) = c * stopVal f w := by
  obtain ⟨y, hy⟩ := exists_stopVal f (fun θ ↦ c * w θ)
  obtain ⟨y', hy'⟩ := exists_stopVal f w
  refine le_antisymm ?_ ?_
  · rw [← hy]
    have hmul : ∑ θ : Θ, c * w θ * (if f θ y then (1 : ℝ) else 0) =
        c * ∑ θ : Θ, w θ * (if f θ y then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (stop_le_stopVal f w y) hc
  · rw [← hy']
    have hmul : c * ∑ θ : Θ, w θ * (if f θ y' then (1 : ℝ) else 0) =
        ∑ θ : Θ, c * w θ * (if f θ y' then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [hmul]
    exact stop_le_stopVal f (fun θ ↦ c * w θ) y'

/-- Backward-induction optimal target-only success mass $V_n^G(w)$ under verification kernel
`G : DiscreteChannel Bool Bool` and budget `n`. -/
def Vg (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) : ℕ → (Θ → ℝ) → ℝ
  | 0, w => stopVal f w
  | n + 1, w =>
      max (stopVal f w)
        (Finset.univ.sup' Finset.univ_nonempty fun y : Y ↦
          ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y) b).toReal)

lemma stopVal_le_Vg (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (w : Θ → ℝ) :
    ∀ n : ℕ, stopVal f w ≤ Vg f G n w
  | 0 => le_rfl
  | _ + 1 => le_max_left _ _

lemma Vg_nonneg (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) {w : Θ → ℝ}
    (hw : ∀ θ, 0 ≤ w θ) (n : ℕ) : 0 ≤ Vg f G n w :=
  (stopVal_nonneg f hw).trans (stopVal_le_Vg f G w n)

lemma verify_le_Vg (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) (w : Θ → ℝ) (n : ℕ) (y : Y) :
    ∑ b : Bool, Vg f G n (fun θ ↦ w θ * (G (f θ y) b).toReal) ≤ Vg f G (n + 1) w := by
  rw [Vg]
  exact le_trans (Finset.le_sup' (fun y' : Y ↦
    ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal) (Finset.mem_univ y))
    (le_max_right _ _)

lemma Vg_smul (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (n : ℕ) (w : Θ → ℝ), Vg f G n (fun θ ↦ c * w θ) = c * Vg f G n w
  | 0, w => stopVal_smul f hc w
  | n + 1, w => by
      rw [Vg, Vg, stopVal_smul f hc w, mul_max_of_nonneg _ _ hc]
      congr 1
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun y _ ↦ ?_
        have hstep : ∑ b : Bool, Vg f G n (fun θ ↦ c * w θ * (G (f θ y) b).toReal) =
            c * ∑ b : Bool, Vg f G n (fun θ ↦ w θ * (G (f θ y) b).toReal) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Vg_smul f G hc n]
          congr 1; funext θ; ring
        rw [hstep]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y' : Y ↦
          ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal) (Finset.mem_univ y)) hc
      · obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y' : Y ↦
          ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal)
        rw [hy]
        have hstep : c * ∑ b : Bool, Vg f G n (fun θ ↦ w θ * (G (f θ y) b).toReal) =
            ∑ b : Bool, Vg f G n (fun θ ↦ c * w θ * (G (f θ y) b).toReal) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Vg_smul f G hc n]
          congr 1; funext θ; ring
        rw [hstep]
        exact Finset.le_sup' (fun y' : Y ↦
          ∑ b : Bool, Vg f G n fun θ ↦ c * w θ * (G (f θ y') b).toReal) (Finset.mem_univ y)

lemma Vg_le_sum (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (n : ℕ) (w : Θ → ℝ), (∀ θ, 0 ≤ w θ) → Vg f G n w ≤ ∑ θ : Θ, w θ
  | 0, w, hw => by
      rw [Vg, stopVal]
      refine Finset.sup'_le _ _ fun y _ ↦ Finset.sum_le_sum fun θ _ ↦ ?_
      split_ifs <;> simp [hw θ]
  | n + 1, w, hw => by
      rw [Vg]
      refine max_le (Vg_le_sum f G 0 w hw) (Finset.sup'_le _ _ fun y _ ↦ ?_)
      calc
        ∑ b : Bool, Vg f G n (fun θ ↦ w θ * (G (f θ y) b).toReal)
            ≤ ∑ b : Bool, ∑ θ : Θ, w θ * (G (f θ y) b).toReal :=
              Finset.sum_le_sum fun b _ ↦
                Vg_le_sum f G n _ fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg
        _ = ∑ θ : Θ, w θ * ∑ b : Bool, (G (f θ y) b).toReal := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun θ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ θ : Θ, w θ := by
              refine Finset.sum_congr rfl fun θ _ ↦ by
                rw [PMF.sum_toReal_eq_one (G (f θ y)), mul_one]

private lemma sum_mul_sum_comm {α : Type*} [Fintype α] (w : Θ → ℝ) (g : Θ → α → ℝ) :
    ∑ θ : Θ, w θ * ∑ a : α, g θ a = ∑ a : α, ∑ θ : Θ, w θ * g θ a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.mul_sum _ _ _

/-- **Proposition 1 (blind / target-only converse for general `G`)**: any blind protocol has
stopped success mass at most `Vg f G n w`. -/
theorem prop1_upper_blind {Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (t : Proto Θ Y Z), t.IsBlind → ∀ (w : Θ → ℝ), (∀ θ, 0 ≤ w θ) → ∀ n : ℕ,
      ∑ θ : Θ, w θ * t.succ f G θ n ≤ Vg f G n w
  | .stop out, _, w, _, n => by
      simp only [Proto.succ_stop]
      exact (stop_le_stopVal f w out).trans (stopVal_le_Vg f G w n)
  | .verify y next, _, w, hw, 0 => by
      simp [Vg_nonneg f G hw 0]
  | .verify y next, hbl, w, hw, n + 1 => by
      simp only [Proto.succ_verify_succ]
      rw [sum_mul_sum_comm]
      refine le_trans ?_ (verify_le_Vg f G w n y)
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hb : (next b).IsBlind := by cases b <;> [exact hbl.2; exact hbl.1]
      have ih := prop1_upper_blind f G (next b) hb (fun θ ↦ w θ * (G (f θ y) b).toReal)
        (fun θ ↦ mul_nonneg (hw θ) ENNReal.toReal_nonneg) n
      refine le_trans (le_of_eq ?_) ih
      refine Finset.sum_congr rfl fun θ _ ↦ by ring
  | .call K next, hbl, w, hw, n => by
      rcases isEmpty_or_nonempty Θ with _ | ⟨⟨θ₀⟩⟩
      · simp [Vg_nonneg f G hw n]
      · simp only [Proto.succ_call]
        rw [sum_mul_sum_comm]
        calc
          ∑ z : Z, ∑ θ : Θ, w θ * ((K θ z).toReal * (next z).succ f G θ n)
              = ∑ z : Z, ∑ θ : Θ, ((K θ₀ z).toReal * w θ) * (next z).succ f G θ n := by
                  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
                  rw [hbl.1 θ θ₀]; ring
          _ ≤ ∑ z : Z, Vg f G n (fun θ ↦ (K θ₀ z).toReal * w θ) := by
                  refine Finset.sum_le_sum fun z _ ↦ prop1_upper_blind f G (next z) (hbl.2 z) _
                    (fun θ ↦ mul_nonneg ENNReal.toReal_nonneg (hw θ)) n
          _ = ∑ z : Z, (K θ₀ z).toReal * Vg f G n w := by
                  refine Finset.sum_congr rfl fun z _ ↦ Vg_smul f G ENNReal.toReal_nonneg n w
          _ = Vg f G n w := by
                  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (K θ₀), one_mul]
  | .rand μ next, hbl, w, hw, n => by
      simp only [Proto.succ_rand]
      rw [sum_mul_sum_comm]
      calc
        ∑ z : Z, ∑ θ : Θ, w θ * ((μ z).toReal * (next z).succ f G θ n)
            = ∑ z : Z, ∑ θ : Θ, ((μ z).toReal * w θ) * (next z).succ f G θ n := by
                refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun θ _ ↦ by ring
        _ ≤ ∑ z : Z, Vg f G n (fun θ ↦ (μ z).toReal * w θ) := by
                refine Finset.sum_le_sum fun z _ ↦ prop1_upper_blind f G (next z) (hbl z) _
                  (fun θ ↦ mul_nonneg ENNReal.toReal_nonneg (hw θ)) n
        _ = ∑ z : Z, (μ z).toReal * Vg f G n w := by
                refine Finset.sum_congr rfl fun z _ ↦ Vg_smul f G ENNReal.toReal_nonneg n w
        _ = Vg f G n w := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]

/-- Target-only specialization of `prop1_upper_blind` with prior `r : PMF Θ`. -/
theorem prop1_upper_blind_pmf {Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (r : PMF Θ) {t : Proto Θ Y Z} (ht : t.IsBlind) (n : ℕ) :
    t.pSucc f G r n ≤ Vg f G n (fun θ ↦ (r θ).toReal) :=
  prop1_upper_blind f G t ht (fun θ ↦ (r θ).toReal) (fun _ ↦ ENNReal.toReal_nonneg) n

/-- Optimal target-only protocol attaining `Vg f G n w` with `vdepth ≤ n`. -/
def bestTargetProto {Z : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ℕ → (Θ → ℝ) → Proto Θ Y Z
  | 0, w => .stop (Classical.choose (exists_stopVal f w))
  | n + 1, w =>
      let y0 := Classical.choose (exists_stopVal f w)
      let y1 := Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y' : Y ↦
        ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal))
      if stopVal f w ≥
          ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y1) b).toReal
      then .stop y0
      else .verify y1 fun b ↦ bestTargetProto f G n fun θ ↦ w θ * (G (f θ y1) b).toReal

lemma bestTargetProto_isTargetOnly {Z : Type*} (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    ∀ (n : ℕ) (w : Θ → ℝ), (bestTargetProto (Z := Z) f G n w).IsTargetOnly
  | 0, _ => trivial
  | n + 1, w => by
      rw [bestTargetProto]
      split_ifs
      · exact Proto.isTargetOnly_stop _
      · exact ⟨bestTargetProto_isTargetOnly f G n _, bestTargetProto_isTargetOnly f G n _⟩

lemma bestTargetProto_vdepth_le {Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (n : ℕ) (w : Θ → ℝ), (bestTargetProto (Z := Z) f G n w).vdepth ≤ n
  | 0, _ => le_rfl
  | n + 1, w => by
      rw [bestTargetProto]
      set y1 := Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y' : Y ↦
        ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal))
      split_ifs
      · simp
      · rw [Proto.vdepth_verify]
        have h1 := bestTargetProto_vdepth_le (Z := Z) f G n
          (fun θ ↦ w θ * (G (f θ y1) true).toReal)
        have h2 := bestTargetProto_vdepth_le (Z := Z) f G n
          (fun θ ↦ w θ * (G (f θ y1) false).toReal)
        omega

lemma bestTargetProto_succMass {Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (n : ℕ) (w : Θ → ℝ),
      ∑ θ : Θ, w θ * (bestTargetProto (Z := Z) f G n w).succ f G θ n = Vg f G n w
  | 0, w => by
      simp only [bestTargetProto, Proto.succ_stop, Vg]
      exact Classical.choose_spec (exists_stopVal f w)
  | n + 1, w => by
      rw [bestTargetProto]
      set y0 := Classical.choose (exists_stopVal f w)
      have hy0 : ∑ θ : Θ, w θ * (if f θ y0 then (1 : ℝ) else 0) = stopVal f w :=
        Classical.choose_spec (exists_stopVal f w)
      have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun y' : Y ↦ ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal))
      set y1 := Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y' : Y ↦
        ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal))
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun y' : Y ↦
          ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y') b).toReal) =
          ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y1) b).toReal := hspec.2
      rw [Vg]
      split_ifs with hstop
      · simp only [Proto.succ_stop, hy0, hsup, max_eq_left hstop]
      · push Not at hstop
        simp only [Proto.succ_verify_succ]
        rw [sum_mul_sum_comm]
        have hsum : (∑ b : Bool, ∑ θ : Θ, w θ * ((G (f θ y1) b).toReal *
            (bestTargetProto (Z := Z) f G n
              fun θ' ↦ w θ' * (G (f θ' y1) b).toReal).succ f G θ n)) =
            ∑ b : Bool, Vg f G n fun θ ↦ w θ * (G (f θ y1) b).toReal := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← bestTargetProto_succMass (Z := Z) f G n (fun θ ↦ w θ * (G (f θ y1) b).toReal)]
          refine Finset.sum_congr rfl fun θ _ ↦ by ring
        rw [hsum, hsup, max_eq_right hstop.le]

/-- **Proposition 8 (`V_n^G`)**: `Vg f G n r` is attained over target-only protocols with
`vdepth ≤ n`. -/
theorem prop8_VG {Z : Type*} [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool)
    (r : PMF Θ) (n : ℕ) :
    IsGreatest
      {x : ℝ | ∃ t : Proto Θ Y Z, t.IsTargetOnly ∧ t.vdepth ≤ n ∧ x = t.pSucc f G r n}
      (Vg f G n fun θ ↦ (r θ).toReal) := by
  refine ⟨⟨bestTargetProto f G n fun θ ↦ (r θ).toReal,
    bestTargetProto_isTargetOnly f G n _, bestTargetProto_vdepth_le f G n _,
    (bestTargetProto_succMass f G n _).symm⟩, ?_⟩
  rintro x ⟨t, ht, _, rfl⟩
  exact prop1_upper_blind_pmf f G r ht.isBlind n

end BellmanVg

/-! ### Exact verification (`V_n^G = V_n`), list protocol, and verifier garbling -/

section ExactAndGarbling

/-- Sequential target-only protocol verifying entries of `L` in turn and outputting the last
(defaulting to `d` when `L = []`). -/
@[expose] def listProto {Θ Y Z : Type*} (d : Y) : List Y → Proto Θ Y Z
  | [] => .stop d
  | [y] => .stop y
  | y :: y' :: rest => .verify y fun b ↦ if b then .stop y else listProto d (y' :: rest)

lemma listProto_isTargetOnly {Θ Y Z : Type*} (d : Y) :
    ∀ L : List Y, (listProto (Θ := Θ) (Z := Z) d L).IsTargetOnly
  | [] => trivial
  | [_] => trivial
  | _ :: y' :: rest => ⟨trivial, listProto_isTargetOnly d (y' :: rest)⟩

lemma listProto_vdepth_le {Θ Y Z : Type*} [Fintype Z] (d : Y) :
    ∀ L : List Y, (listProto (Θ := Θ) (Z := Z) d L).vdepth ≤ L.length - 1
  | [] => Nat.zero_le _
  | [_] => Nat.zero_le _
  | _ :: y' :: rest => by
      simp only [listProto, Proto.vdepth_verify, Proto.vdepth_stop, ite_true, ite_false,
        Bool.false_eq_true, List.length_cons]
      have ih := listProto_vdepth_le (Θ := Θ) (Z := Z) d (y' :: rest)
      simp only [List.length_cons] at ih
      omega

lemma listProto_qdepth {Θ Y Z : Type*} [Fintype Z] (d : Y) :
    ∀ L : List Y, (listProto (Θ := Θ) (Z := Z) d L).qdepth = 0
  | [] => rfl
  | [_] => rfl
  | _ :: y' :: rest => by
      simp [listProto, listProto_qdepth (Θ := Θ) (Z := Z) d (y' :: rest)]

lemma listProto_ecalls {Θ Y Z : Type*} [Fintype Z] (d : Y) (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (L : List Y) (θ : Θ), (listProto (Θ := Θ) (Z := Z) d L).ecalls f G θ = 0
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y' :: rest, θ => by
      simp [listProto, listProto_ecalls (Z := Z) d f G (y' :: rest) θ]

lemma listProto_baux {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (d : Y) (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ (L : List Y) (w : Θ → ℝ), (listProto (Θ := Θ) (Z := Z) d L).baux f G w = 0
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y' :: rest, w => by
      simp [listProto, listProto_baux (Z := Z) d f G (y' :: rest)]

private lemma listProto_succ_list_eq {Θ Y Z : Type*} [Fintype Z] (d : Y) (f : Θ → Y → Bool) :
    ∀ (L : List Y) (θ : Θ) (n : ℕ), L ≠ [] → L.length ≤ n + 1 →
      (listProto (Θ := Θ) (Z := Z) d L).succ f exactVerifier θ n =
        if ∃ y ∈ L, f θ y = true then 1 else 0
  | [], _, _, hne, _ => absurd rfl hne
  | [y], θ, _, _, _ => by
      simp [listProto]
  | _ :: _ :: _, _, 0, _, hlen => by simp at hlen
  | y :: y' :: rest, θ, n + 1, _, hlen => by
      simp only [listProto, Proto.succ_verify_succ, Fintype.sum_bool]
      have hlen' : (y' :: rest).length ≤ n + 1 := by simp only [List.length_cons] at hlen ⊢; omega
      by_cases hfy : f θ y = true
      · simp [hfy]
      · have hfyf : f θ y = false := Bool.eq_false_iff.mpr hfy
        simp only [hfyf, exactVerifier_apply, Bool.false_eq_true, ite_true, ite_false,
          zero_mul, one_mul, zero_add]
        rw [listProto_succ_list_eq (Z := Z) d f (y' :: rest) θ n (by simp) hlen']
        simp [hfy]

lemma listProto_succ_eq_cov {Θ Y Z : Type*} [Fintype Z] (d : Y) (f : Θ → Y → Bool) (L : Finset Y)
    (hne : L.Nonempty) (n : ℕ) (hlen : L.card ≤ n + 1) (θ : Θ) :
    (listProto (Θ := Θ) (Z := Z) d L.toList).succ f exactVerifier θ n = cov f θ L := by
  have hl_ne : L.toList ≠ [] := by
    intro h
    obtain ⟨y, hy⟩ := hne
    have hmem : y ∈ L.toList := Finset.mem_toList.mpr hy
    simp [h] at hmem
  have hl_len : L.toList.length ≤ n + 1 := by simpa [Finset.length_toList] using hlen
  rw [listProto_succ_list_eq (Z := Z) d f L.toList θ n hl_ne hl_len, cov_def]
  by_cases hc1 : ∃ y ∈ L.toList, f θ y = true
  · have ⟨y, hy, hfy⟩ := hc1
    have hc2 : Covers f θ L := ⟨y, Finset.mem_toList.mp hy, hfy⟩
    simp only [hc1, hc2, ite_true]
  · have hc2 : ¬ Covers f θ L := fun ⟨y, hy, hfy⟩ ↦ hc1 ⟨y, Finset.mem_toList.mpr hy, hfy⟩
    simp only [hc1, hc2, ite_false]

lemma cov_le_listProto_succ {Θ Y Z : Type*} [Fintype Z] (d : Y) (f : Θ → Y → Bool) (L : Finset Y)
    (n : ℕ) (hlen : L.card ≤ n + 1) (θ : Θ) :
    cov f θ L ≤ (listProto (Θ := Θ) (Z := Z) d L.toList).succ f exactVerifier θ n := by
  by_cases hne : L.Nonempty
  · rw [listProto_succ_eq_cov (Z := Z) d f L hne n hlen θ]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, cov_empty]
    exact Proto.succ_nonneg f exactVerifier _ θ n

private lemma succMass_le_coverageVal_of_targetOnly {Θ Y Z : Type*} [Fintype Θ] [Fintype Y]
    [Fintype Z] (f : Θ → Y → Bool) :
    ∀ (t : Proto Θ Y Z), t.IsTargetOnly → ∀ (n : ℕ) (w : Θ → ℝ), (∀ θ, 0 ≤ w θ) →
      ∑ θ : Θ, w θ * t.succ f exactVerifier θ n ≤ coverageVal f n w
  | .stop out, _, n, w, _ => by
      simp only [Proto.succ_stop]
      let L : ListCand Y n := ⟨{out}, by simp⟩
      have hcov : ∀ θ : Θ, (if f θ out then (1 : ℝ) else 0) = cov f θ L.val := fun θ ↦ by
        simp [L]
      simp_rw [hcov]
      exact sum_cov_le_coverageVal f n w L
  | .verify y next, _, 0, w, hw => by
      simp only [Proto.succ_verify_zero]
      simpa using coverageVal_nonneg f 0 hw
  | .verify y next, ht, n + 1, w, hw => by
      classical
      let wFalse : Θ → ℝ := fun θ ↦ if f θ y then 0 else w θ
      have hwFalse : ∀ θ, 0 ≤ wFalse θ := fun θ ↦ by dsimp [wFalse]; split_ifs <;> simp [hw θ]
      obtain ⟨L', hL'⟩ := exists_listCand_eq_coverageVal f n wFalse
      have ih := succMass_le_coverageVal_of_targetOnly f (next false) ht.2 n wFalse hwFalse
      let L : ListCand Y (n + 1) :=
        ⟨insert y L'.val, (Finset.card_insert_le y L'.val).trans (by have := L'.card_le; omega)⟩
      have hterm : ∀ θ : Θ, w θ * (Proto.verify y next).succ f exactVerifier θ (n + 1) ≤
          (if f θ y = true then w θ else 0) +
            wFalse θ * (next false).succ f exactVerifier θ n := fun θ ↦ by
        simp only [Proto.succ_verify_succ, Fintype.sum_bool]
        by_cases hfy : f θ y = true
        · simp only [hfy, exactVerifier_apply, ite_true, ite_false, Bool.true_eq_false,
            one_mul, zero_mul, add_zero, wFalse]
          exact mul_le_of_le_one_right (hw θ) (Proto.succ_le_one f exactVerifier (next true) θ n)
        · have hfyf : f θ y = false := Bool.eq_false_iff.mpr hfy
          simp [hfyf, wFalse]
      have hsplit : ∑ θ : Θ, w θ * (Proto.verify y next).succ f exactVerifier θ (n + 1) ≤
          (∑ θ : Θ, if f θ y = true then w θ else 0) +
            ∑ θ : Θ, wFalse θ * (next false).succ f exactVerifier θ n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun θ _ ↦ hterm θ
      have hcomb : (∑ θ : Θ, if f θ y = true then w θ else 0) + ∑ θ : Θ, wFalse θ * cov f θ L'.val =
          ∑ θ : Θ, w θ * cov f θ L.val := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        by_cases hfy : f θ y = true
        · have hcovL : cov f θ L.val = 1 :=
            cov_of_covers ⟨y, Finset.mem_insert_self y L'.val, hfy⟩
          simp [hfy, wFalse, hcovL]
        · have hcovL : cov f θ L.val = cov f θ L'.val := by
            by_cases hc2 : Covers f θ L'.val
            · have ⟨y', hy', hfy'⟩ := hc2
              have hc1 : Covers f θ L.val := ⟨y', Finset.mem_insert_of_mem hy', hfy'⟩
              simp only [cov_def, hc1, hc2, ite_true]
            · have hc1 : ¬ Covers f θ L.val := by
                rintro ⟨y'', hy'', hfy''⟩
                rcases Finset.mem_insert.mp hy'' with rfl | hy'
                · exact hfy hfy''
                · exact hc2 ⟨y'', hy', hfy''⟩
              simp only [cov_def, hc1, hc2, ite_false]
          simp [hfy, wFalse, hcovL]
      calc
        ∑ θ : Θ, w θ * (Proto.verify y next).succ f exactVerifier θ (n + 1)
            ≤ (∑ θ : Θ, if f θ y = true then w θ else 0) +
                ∑ θ : Θ, wFalse θ * (next false).succ f exactVerifier θ n := hsplit
        _ ≤ (∑ θ : Θ, if f θ y = true then w θ else 0) + ∑ θ : Θ, wFalse θ * cov f θ L'.val := by
              linarith [ih, hL']
        _ = ∑ θ : Θ, w θ * cov f θ L.val := hcomb
        _ ≤ coverageVal f (n + 1) w := sum_cov_le_coverageVal f (n + 1) w L
  | .call _ _, ht, _, _, _ => ht.elim
  | .rand μ next, ht, n, w, hw => by
      simp only [Proto.succ_rand]
      rw [sum_mul_sum_comm]
      calc
        ∑ z : Z, ∑ θ : Θ, w θ * ((μ z).toReal * (next z).succ f exactVerifier θ n)
            = ∑ z : Z, (μ z).toReal * ∑ θ : Θ, w θ * (next z).succ f exactVerifier θ n := by
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun θ _ ↦ by ring
        _ ≤ ∑ z : Z, (μ z).toReal * coverageVal f n w :=
                Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                  (succMass_le_coverageVal_of_targetOnly f (next z) (ht z) n w hw)
                  ENNReal.toReal_nonneg
        _ = coverageVal f n w := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one μ, one_mul]

/-- Exact verification target-only Bellman value coincides with `coverageVal`:
$V_n^{\text{exact}}(w) = V_n(w)$. -/
theorem Vg_exactVerifier_eq {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y]
    (f : Θ → Y → Bool) (n : ℕ) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    Vg f exactVerifier n w = coverageVal f n w := by
  refine le_antisymm ?_ ?_
  · rw [← bestTargetProto_succMass (Z := PUnit.{1}) f exactVerifier n w]
    exact succMass_le_coverageVal_of_targetOnly f _ (bestTargetProto_isTargetOnly f _ n w) n w hw
  · obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal f n w
    rw [← hL]
    have hle : ∑ θ : Θ, w θ * cov f θ L.val ≤
        ∑ θ : Θ, w θ * (listProto (Θ := Θ) (Z := PUnit.{1})
          (Classical.arbitrary Y) L.val.toList).succ f exactVerifier θ n :=
      Finset.sum_le_sum fun θ _ ↦
        mul_le_mul_of_nonneg_left (cov_le_listProto_succ _ f L.val n L.card_le θ) (hw θ)
    exact hle.trans (prop1_upper_blind f exactVerifier _
      ((listProto_isTargetOnly (Θ := Θ) (Z := PUnit.{1}) _ _).isBlind) w hw n)

/-- **Proposition 1 (converse, eq. (2))**: under exact verification, every target-only (or blind)
protocol obeys $\sum_\theta r_\theta \mathbb{P}(\mathrm{acc} = 1, N \le n \mid \theta) \le
V_n(r)$. -/
theorem prop1_upper {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    (f : Θ → Y → Bool) (r : PMF Θ) {t : Proto Θ Y Z} (ht : t.IsBlind) (n : ℕ) :
    t.pSucc f exactVerifier r n ≤ coverageVal f n fun θ ↦ (r θ).toReal :=
  (prop1_upper_blind_pmf f exactVerifier r ht n).trans_eq
    (Vg_exactVerifier_eq f n fun _ ↦ ENNReal.toReal_nonneg)

/-- **Proposition 1 (achievability and optimality)**: under exact verification, some target-only
protocol with `vdepth ≤ n` attains `V_n(r)`, making `V_n(r)` the greatest target-only value. -/
theorem prop1_attain {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    (f : Θ → Y → Bool) (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (n : ℕ) :
    ∃ t : Proto Θ Y Z, t.IsTargetOnly ∧ t.vdepth ≤ n ∧ t.qdepth = 0 ∧
      ∑ θ : Θ, w θ * t.succ f exactVerifier θ n = coverageVal f n w ∧
      ∑ θ : Θ, w θ * t.acc f exactVerifier θ = coverageVal f n w := by
  obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal f n w
  by_cases hne : L.val.Nonempty
  · have hv : (listProto (Θ := Θ) (Z := Z) (Classical.arbitrary Y) L.val.toList).vdepth ≤ n :=
      (listProto_vdepth_le _ _).trans (by
        rw [Finset.length_toList]; have hle := L.card_le; omega)
    refine ⟨listProto (Classical.arbitrary Y) L.val.toList,
      listProto_isTargetOnly _ _, hv, listProto_qdepth _ _, ?_, ?_⟩
    · simp_rw [listProto_succ_eq_cov _ f L.val hne n L.card_le, hL]
    · simp_rw [← Proto.succ_eq_acc_of_vdepth_le f exactVerifier hv,
        listProto_succ_eq_cov _ f L.val hne n L.card_le, hL]
  · have hL0 : L.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hcov0 : coverageVal f n w = 0 := by rw [← hL, hL0]; simp
    let y₀ := Classical.arbitrary Y
    let L₁ : ListCand Y n := ⟨{y₀}, by simp⟩
    have hzero_acc : ∀ θ, w θ ≠ 0 → f θ y₀ = false := fun θ hwθ ↦ by
      by_contra htrue
      have hfy0 : f θ y₀ = true := Bool.eq_true_of_not_eq_false htrue
      have hpos : 0 < w θ * cov f θ L₁.val := by
        have hwpos : 0 < w θ := lt_of_le_of_ne (hw θ) hwθ.symm
        simp [L₁, hfy0, hwpos]
      have hle : w θ * cov f θ L₁.val ≤ coverageVal f n w :=
        (Finset.single_le_sum (fun θ' _ ↦ mul_nonneg (hw θ') (cov_nonneg f θ' L₁.val))
          (Finset.mem_univ θ)).trans (sum_cov_le_coverageVal f n w L₁)
      linarith
    refine ⟨.stop y₀, trivial, Nat.zero_le _, rfl, ?_, ?_⟩
    · rw [hcov0]
      refine Finset.sum_eq_zero fun θ _ ↦ ?_
      by_cases hwθ : w θ = 0
      · simp [hwθ]
      · simp [hzero_acc θ hwθ]
    · rw [hcov0]
      refine Finset.sum_eq_zero fun θ _ ↦ ?_
      by_cases hwθ : w θ = 0
      · simp [hwθ]
      · simp [hzero_acc θ hwθ]

theorem prop1_best {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] [Fintype Z]
    (f : Θ → Y → Bool) (r : PMF Θ) (n : ℕ) :
    IsGreatest
      {x : ℝ | ∃ t : Proto Θ Y Z, t.IsTargetOnly ∧ t.vdepth ≤ n ∧ x = t.pSucc f exactVerifier r n}
      (coverageVal f n fun θ ↦ (r θ).toReal) := by
  have h8 := prop8_VG (Z := Z) f exactVerifier r n
  rwa [Vg_exactVerifier_eq f n fun _ ↦ ENNReal.toReal_nonneg] at h8

/-- Simulate a noisy-verifier protocol on `PUnit.{1}` randomness using an exact verifier and
`.rand (G a)` coin flips. -/
def garbleSim {Θ Y : Type*} (y₀ : Y) (G : DiscreteChannel Bool Bool) :
    Proto Θ Y PUnit.{1} → Proto Θ Y Bool
  | .stop out => .stop out
  | .verify y next => .verify y fun a ↦ .rand (G a) fun b ↦ garbleSim y₀ G (next b)
  | .call _ _ => .stop y₀
  | .rand _ next => garbleSim y₀ G (next PUnit.unit)

private lemma garbleSim_isTargetOnly {Θ Y : Type*} (y₀ : Y) (G : DiscreteChannel Bool Bool) :
    ∀ {t : Proto Θ Y PUnit.{1}}, t.IsTargetOnly → (garbleSim y₀ G t).IsTargetOnly
  | .stop _, _ => trivial
  | .verify _ _, h => by
      simp only [garbleSim, Proto.isTargetOnly_verify, Proto.isTargetOnly_rand]
      refine ⟨fun b ↦ garbleSim_isTargetOnly y₀ G (by cases b <;> [exact h.2; exact h.1]),
       fun b ↦ garbleSim_isTargetOnly y₀ G (by cases b <;> [exact h.2; exact h.1])⟩
  | .call _ _, h => h.elim
  | .rand _ _, h => by
      simp only [garbleSim]
      exact garbleSim_isTargetOnly y₀ G (h PUnit.unit)

private lemma garbleSim_succ {Θ Y : Type*} (y₀ : Y) (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) :
    ∀ {t : Proto Θ Y PUnit.{1}}, t.IsTargetOnly → ∀ (θ : Θ) (n : ℕ),
      (garbleSim y₀ G t).succ f exactVerifier θ n = t.succ f G θ n
  | .stop _, _, _, _ => rfl
  | .verify _ _, _, _, 0 => rfl
  | .verify y next, ht, θ, n + 1 => by
      simp only [garbleSim, Proto.succ_verify_succ, Fintype.sum_bool]
      by_cases hfy : f θ y = true
      · simp only [hfy, Proto.succ_rand, Fintype.sum_bool]
        rw [garbleSim_succ y₀ f G ht.1 θ n, garbleSim_succ y₀ f G ht.2 θ n]
        simp [exactVerifier_apply]
      · have hfyf : f θ y = false := Bool.eq_false_iff.mpr hfy
        simp only [hfyf, Proto.succ_rand, Fintype.sum_bool]
        rw [garbleSim_succ y₀ f G ht.1 θ n, garbleSim_succ y₀ f G ht.2 θ n]
        simp [exactVerifier_apply]
  | .call _ _, ht, _, _ => ht.elim
  | .rand μ next, ht, θ, n => by
      simp only [garbleSim, Proto.succ_rand]
      have hsum : (μ PUnit.unit).toReal = 1 := by simpa using PMF.sum_toReal_eq_one μ
      rw [Fintype.sum_unique, hsum, one_mul, garbleSim_succ y₀ f G (ht PUnit.unit) θ n]

/-- **Verifier garbling** (Proposition 8): replacing the exact verifier with any noisy channel `G`
cannot increase the optimal target-only success mass, $V_n^G(w) \le V_n(w)$. -/
theorem Vg_le_Vn {Θ Y : Type*} [Fintype Θ] [Fintype Y] [Nonempty Y] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (n : ℕ) {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) :
    Vg f G n w ≤ coverageVal f n w := by
  let t : Proto Θ Y PUnit.{1} := bestTargetProto f G n w
  have ht : t.IsTargetOnly := bestTargetProto_isTargetOnly f G n w
  let t' : Proto Θ Y Bool := garbleSim (Classical.arbitrary Y) G t
  have ht' : t'.IsTargetOnly := garbleSim_isTargetOnly (Classical.arbitrary Y) G ht
  rw [← bestTargetProto_succMass (Z := PUnit.{1}) f G n w]
  have hmass :
      ∑ θ : Θ, w θ * t.succ f G θ n = ∑ θ : Θ, w θ * t'.succ f exactVerifier θ n := by
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [garbleSim_succ (Classical.arbitrary Y) f G ht θ n]
  rw [hmass]
  exact succMass_le_coverageVal_of_targetOnly f t' ht' n w hw

end ExactAndGarbling

/-! ### Unique answers: top-$(n+1)$ characterization -/

section UniqueAnswers

/-- Unique-answer acceptance predicate $f_\theta(y) = \mathbf{1}\{\theta = y\}$ on $Y = \Theta$. -/
@[expose] def uniqAcc {Θ : Type*} [DecidableEq Θ] (θ y : Θ) : Bool := decide (θ = y)

lemma uniqAcc_def {Θ : Type*} [DecidableEq Θ] (θ y : Θ) :
    uniqAcc θ y = decide (θ = y) := by rfl

@[simp] lemma uniqAcc_eq_true {Θ : Type*} [DecidableEq Θ] (θ y : Θ) :
    uniqAcc θ y = true ↔ θ = y := by
  simp [uniqAcc]

lemma cov_uniqAcc {Θ : Type*} [DecidableEq Θ] (θ : Θ) (L : Finset Θ) :
    cov uniqAcc θ L = if θ ∈ L then 1 else 0 := by
  by_cases hθ : θ ∈ L
  · have hc : Covers uniqAcc θ L := ⟨θ, hθ, (uniqAcc_eq_true θ θ).mpr rfl⟩
    simp only [cov_of_covers hc, hθ, ite_true]
  · have nhc : ¬ Covers uniqAcc θ L := by
      rintro ⟨y, hy, heq⟩
      rw [uniqAcc_eq_true] at heq
      exact hθ (heq ▸ hy)
    simp only [cov_of_not_covers nhc, hθ, ite_false]

/-- For unique answers, $V_n(r)$ equals the total weight of the $\min(n + 1, |\Theta|)$
highest-weight worlds. -/
theorem Vn_uniq_top {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (n : ℕ) (r : Θ → ℝ)
    (hr : ∀ θ, 0 ≤ r θ) :
    ∃ L : ListCand Θ n, L.val.card = min (n + 1) (Fintype.card Θ) ∧
      (∀ θ ∈ L.val, ∀ θ' ∉ L.val, r θ' ≤ r θ) ∧
      coverageVal uniqAcc n r = ∑ θ ∈ L.val, r θ := by
  classical
  let e : Fin (Fintype.card Θ) ≃ Θ := (Fintype.equivFin Θ).symm
  let rFin : Fin (Fintype.card Θ) → ℝ := fun i ↦ r (e i)
  let σ := Tuple.sort (fun i ↦ -rFin i)
  have hσ_anti : Antitone (rFin ∘ σ) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun i ↦ -rFin i) hij
    dsimp [Function.comp] at hm ⊢
    linarith
  let m := min (n + 1) (Fintype.card Θ)
  let SFin : Finset (Fin (Fintype.card Θ)) :=
    Finset.univ.filter fun i : Fin (Fintype.card Θ) ↦ i.val < m
  let LFin : Finset Θ := SFin.image (fun i ↦ e (σ i))
  have hinj : Function.Injective (fun i ↦ e (σ i)) := e.injective.comp σ.injective
  have hcard : LFin.card = m := by
    rw [Finset.card_image_of_injective _ hinj]
    have hm_le : m ≤ Fintype.card Θ := min_le_right _ _
    let g : Fin m → SFin := fun i ↦
      ⟨⟨i.val, lt_of_lt_of_le i.isLt hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦
      Fin.ext (congrArg (fun x ↦ x.1.val) h)
    have hg_surj : Function.Surjective g := fun ⟨⟨k, _⟩, hkS⟩ ↦
      ⟨⟨k, (Finset.mem_filter.mp hkS).2⟩, rfl⟩
    simpa using (Fintype.card_of_bijective ⟨hg_inj, hg_surj⟩).symm
  let L : ListCand Θ n := ⟨LFin, hcard ▸ min_le_left _ _⟩
  have htop : ∀ θ ∈ L.val, ∀ θ' ∉ L.val, r θ' ≤ r θ := by
    intro θ hθ θ' hθ'
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hθ
    have hi_lt : i.val < m := (Finset.mem_filter.mp hiS).2
    let i' : Fin (Fintype.card Θ) := σ.symm (e.symm θ')
    have hi'_ge : m ≤ i'.val := by
      by_contra hlt
      push Not at hlt
      exact hθ' (Finset.mem_image.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by
        simp [i']⟩)
    have hle : i.val ≤ i'.val := hi_lt.le.trans hi'_ge
    simpa [rFin, i'] using hσ_anti (show i ≤ i' from hle)
  have hval : coverageVal uniqAcc n r = ∑ θ ∈ L.val, r θ := by
    have hsumL : ∑ θ : Θ, r θ * cov uniqAcc θ L.val = ∑ θ ∈ L.val, r θ := by
      simp_rw [cov_uniqAcc, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext θ; simp) fun _ _ ↦ rfl
    refine le_antisymm ?_ (hsumL ▸ sum_cov_le_coverageVal uniqAcc n r L)
    rw [coverageVal_def]
    refine Finset.sup'_le _ _ fun M _ ↦ ?_
    have hsumM : ∑ θ : Θ, r θ * cov uniqAcc θ M.val = ∑ θ ∈ M.val, r θ := by
      simp_rw [cov_uniqAcc, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext θ; simp) fun _ _ ↦ rfl
    rw [hsumM]
    -- Compare `M.val` and `L.val`: every element of `M.val \ L.val` is ≤ every element of
    -- `L.val \ M.val`, and `|(M \ L)| ≤ |(L \ M)|` because `|M| ≤ n + 1` and `|L| = min (n+1) |Θ|`.
    have hcard_diff : (M.val \ L.val).card ≤ (L.val \ M.val).card := by
      have hM_le : M.val.card ≤ L.val.card := by
        rw [hcard]
        exact le_min M.card_le (Finset.card_le_univ _)
      have h1 := Finset.card_sdiff_add_card_inter M.val L.val
      have h2 := Finset.card_sdiff_add_card_inter L.val M.val
      rw [Finset.inter_comm] at h2
      omega
    have hsplit : ∀ A B : Finset Θ, ∑ θ ∈ A, r θ = (∑ θ ∈ A \ B, r θ) + ∑ θ ∈ A ∩ B, r θ := by
      intro A B
      have h := Finset.sum_sdiff (f := r) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
      rw [Finset.sdiff_inter_self_left] at h
      exact h.symm
    rw [hsplit M.val L.val, hsplit L.val M.val, Finset.inter_comm L.val M.val]
    have hdiff_le : ∑ θ ∈ M.val \ L.val, r θ ≤ ∑ θ ∈ L.val \ M.val, r θ := by
      by_cases hne : (M.val \ L.val).Nonempty
      · have hne' : (L.val \ M.val).Nonempty := Finset.card_pos.mp
          (lt_of_lt_of_le (Finset.card_pos.mpr hne) hcard_diff)
        let maxOut := (M.val \ L.val).sup' hne r
        have hle_out : ∀ θ ∈ M.val \ L.val, r θ ≤ maxOut := fun θ hθ ↦
          Finset.le_sup' r hθ
        have hmaxOut_mem : ∃ θ₀ ∈ M.val \ L.val, r θ₀ = maxOut := by
          obtain ⟨θ₀, hθ₀, heq⟩ := Finset.exists_mem_eq_sup' hne r
          exact ⟨θ₀, hθ₀, heq.symm⟩
        obtain ⟨θ₀, hθ₀, hθ₀_eq⟩ := hmaxOut_mem
        have hmin_in : ∀ θ ∈ L.val \ M.val, maxOut ≤ r θ := fun θ hθ ↦ by
          rw [← hθ₀_eq]
          exact htop θ (Finset.mem_sdiff.mp hθ).1 θ₀ (Finset.mem_sdiff.mp hθ₀).2
        have hmaxOut_nn : 0 ≤ maxOut := (hr θ₀).trans_eq hθ₀_eq
        calc
          ∑ θ ∈ M.val \ L.val, r θ ≤ ∑ _θ ∈ M.val \ L.val, maxOut :=
            Finset.sum_le_sum fun θ hθ ↦ hle_out θ hθ
          _ = (M.val \ L.val).card • maxOut := Finset.sum_const _
          _ ≤ (L.val \ M.val).card • maxOut := by
            rw [nsmul_eq_mul, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) hmaxOut_nn
          _ = ∑ _θ ∈ L.val \ M.val, maxOut := (Finset.sum_const _).symm
          _ ≤ ∑ θ ∈ L.val \ M.val, r θ := Finset.sum_le_sum fun θ hθ ↦ hmin_in θ hθ
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Finset.sum_nonneg fun θ _ ↦ hr θ
    linarith
  exact ⟨L, hcard, htop, hval⟩

end UniqueAnswers

end Papers.arxiv_2610_12211

end

