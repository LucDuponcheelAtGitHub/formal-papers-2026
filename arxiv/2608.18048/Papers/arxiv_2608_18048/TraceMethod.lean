module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.KikuchiMatrices
import Papers.arxiv_2608_18048.ReadKChernoff
import Mathlib.Probability.Independence.Integration

/-!
# Unified Rademacher Closed-Walk Trace Method for $2$-XOR and Kikuchi Matrices

This module proves the Rademacher closed-walk expected-trace bounds and Markov operator-norm
inequalities used to establish all three spectral-certificate existence results of
`arXiv:2608.18048v1` under standard Lean axioms:

1. **Rademacher product expectation** (`integral_prod_rademacher_eq_ite`): for mutually
   independent Rademacher variables `b : E → Ω → ℝ`, the expectation of `∏ i, b (f i)` is `1` if
   every fiber cardinality is even and `0` otherwise.
2. **Single-clause ($2$-XOR) closed-walk trace bound** (`expected_trace_bound_single`,
   `expected_trace_bound_single_half`): bounds
   $\mathbb{E}[\mathrm{tr}(W^\ell)] \le |V| \cdot (2 C)^\ell$ for matrices whose entries are
   weighted sums of single Rademacher signs (used in Lemma 4.12).
3. **Pair-clause (Kikuchi) 3-class closed-walk trace bound** (`expected_trace_bound_pair`):
   classifies each step into 0, 1, or 2 fresh clauses, proves $m_2 \le m_0$ for every closed walk
   with even clause multiplicities, and bounds
   $\mathbb{E}[\mathrm{tr}(W^\ell)] \le |V| \cdot (3 C)^\ell$ (used unconditionally in both
   Lemma 4.8 and Fact A.1).
4. **Markov operator-norm tail bound** (`measureReal_norm_ge_le_of_expected_trace`): combines
   `norm_pow_two_mul_le_trace_pow` with Markov's inequality.

## Main declarations

- `integral_prod_rademacher_eq_ite`.
- `singleStepMatrix`, `expected_trace_bound_single_half`, `expected_trace_bound_single`.
- `pairStepMatrix`, `expected_trace_bound_pair`.
- `measureReal_norm_ge_le_of_expected_trace`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Section 4.3, proof of Lemma 4.8 (lines 657–670).
  - Section 4.3, proof of Lemma 4.12 (lines 675–685).
  - Appendix A, Fact A.1 (lines 699–701, `[AOW15, Lemma A.5]`).
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Rademacher Product Expectation and Markov Trace-to-Norm Inequality -/

private lemma integral_rademacher_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X rademacherMeasure P) (m : ℕ) :
    ∫ ω, X ω ^ m ∂P = if Even m then 1 else 0 := by
  have hpow : Measurable (fun t : ℝ ↦ t ^ m) := measurable_id.pow_const m
  rw [show (fun ω ↦ X ω ^ m) = (fun t : ℝ ↦ t ^ m) ∘ X from rfl,
    hX.integral_comp hpow.aestronglyMeasurable, integral_rademacherMeasure]
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm, hm.neg_one_pow]; norm_num
  · have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    simp [hnot, hm.neg_one_pow]

/-- For mutually independent Rademacher random variables `b : E → Ω → ℝ` and any finite index
function `f : ι → E`, the expectation `∫ ω, ∏ i, b (f i) ω ∂P` equals `1` if every element of `E`
occurs an even number of times in `f`, and `0` otherwise. -/
theorem integral_prod_rademacher_eq_ite {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype E]
    [DecidableEq E] [Fintype ι] {P : Measure Ω} {b : E → Ω → ℝ}
    (hIndep : iIndepFun b P) (hLaw : ∀ e : E, HasLaw (b e) rademacherMeasure P)
    (f : ι → E) :
    (∫ ω, ∏ i : ι, b (f i) ω ∂P) =
      if ∀ e : E, Even (Finset.univ.filter fun i : ι ↦ f i = e).card then 1 else 0 := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hfactor : ∀ ω : Ω, (∏ i : ι, b (f i) ω) =
      ∏ e : E, b e ω ^ (Finset.univ.filter fun i : ι ↦ f i = e).card := fun ω ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun i _ ↦ Finset.mem_univ (f i))]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    calc (∏ i ∈ Finset.univ.filter (fun i : ι ↦ f i = e), b (f i) ω)
        = ∏ _i ∈ Finset.univ.filter (fun i : ι ↦ f i = e), b e ω :=
          Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = b e ω ^ (Finset.univ.filter fun i : ι ↦ f i = e).card := Finset.prod_const _
  simp_rw [hfactor]
  have hind_pow : iIndepFun (fun (e : E) (ω : Ω) ↦
      b e ω ^ (Finset.univ.filter fun i : ι ↦ f i = e).card) P :=
    hIndep.comp (fun e t ↦ t ^ (Finset.univ.filter fun i : ι ↦ f i = e).card)
      (fun e ↦ measurable_id.pow_const _)
  have hmeas_pow : ∀ e : E, AEStronglyMeasurable
      (fun ω ↦ b e ω ^ (Finset.univ.filter fun i : ι ↦ f i = e).card) P := fun e ↦
    ((measurable_id.pow_const _).comp_aemeasurable (hLaw e).aemeasurable).aestronglyMeasurable
  rw [ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral hind_pow hmeas_pow]
  simp_rw [integral_rademacher_pow (hLaw _)]
  by_cases hall : ∀ e : E, Even (Finset.univ.filter fun i : ι ↦ f i = e).card
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨e₀, he₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])

/-- Markov operator-norm tail bound from an even-power expected trace bound on a symmetric random
matrix `Γ`. -/
theorem measureReal_norm_ge_le_of_expected_trace {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P] {Γ : Ω → Matrix V V ℝ}
    (hSymm : ∀ ω, (Γ ω).IsSymm)
    {r : ℕ} (hr : 1 ≤ r) {B t : ℝ} (ht : 0 < t)
    (hInt : Integrable (fun ω ↦ Matrix.trace (Γ ω ^ (2 * r))) P)
    (hTr : ∫ ω, Matrix.trace (Γ ω ^ (2 * r)) ∂P ≤ B) :
    P.real {ω | t ≤ ‖Γ ω‖} ≤ B / t ^ (2 * r) := by
  have htr_nn : 0 ≤ᵐ[P] fun ω ↦ Matrix.trace (Γ ω ^ (2 * r)) :=
    Filter.Eventually.of_forall fun ω ↦ trace_pow_two_mul_nonneg (hSymm ω) r
  have hsub : {ω | t ≤ ‖Γ ω‖} ⊆ {ω | t ^ (2 * r) ≤ Matrix.trace (Γ ω ^ (2 * r))} := by
    intro ω hω
    calc t ^ (2 * r) ≤ ‖Γ ω‖ ^ (2 * r) := pow_le_pow_left₀ ht.le hω (2 * r)
      _ ≤ Matrix.trace (Γ ω ^ (2 * r)) := norm_pow_two_mul_le_trace_pow (hSymm ω) hr
  have hmarkov := mul_meas_ge_le_integral_of_nonneg htr_nn hInt (t ^ (2 * r))
  have hpos : 0 < t ^ (2 * r) := pow_pos ht (2 * r)
  have hle : t ^ (2 * r) * P.real {ω | t ≤ ‖Γ ω‖} ≤ B :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans (hmarkov.trans hTr)
  exact (le_div_iff₀' hpos).mpr hle

/-- Integrability of `Matrix.trace (M ω ^ m)` when the entries of `M` are a.e. bounded by a
constant `C`. -/
theorem integrable_trace_pow_of_ae_bound {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Matrix V V ℝ}
    (hMeas : ∀ u v : V, AEMeasurable (fun ω ↦ M ω u v) P)
    {C : ℝ} (hC : 0 ≤ C) (hBdd : ∀ u v : V, ∀ᵐ ω ∂P, |M ω u v| ≤ C) (m : ℕ) :
    Integrable (fun ω ↦ Matrix.trace (M ω ^ m)) P := by
  have hentry : ∀ (k : ℕ) (u v : V),
      AEMeasurable (fun ω ↦ (M ω ^ k) u v) P ∧
        ∀ᵐ ω ∂P, |(M ω ^ k) u v| ≤ ((Fintype.card V : ℝ) * C) ^ k := by
    intro k
    induction k with
    | zero =>
      intro u v
      refine ⟨aemeasurable_const, Filter.Eventually.of_forall fun _ ↦ ?_⟩
      by_cases h : u = v <;> simp [h]
    | succ k ih =>
      intro u v
      have hmeas_uv : AEMeasurable (fun ω ↦ (M ω ^ (k + 1)) u v) P := by
        simp_rw [pow_succ, Matrix.mul_apply]
        have hsum := Finset.aemeasurable_sum (Finset.univ : Finset V) fun w _ ↦
          (ih u w).1.mul (hMeas w v)
        convert hsum using 1; ext ω; simp
      refine ⟨hmeas_uv, ?_⟩
      filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset V)).mpr
          fun w _ ↦ (ih u w).2,
        (Filter.eventually_all_finset (Finset.univ : Finset V)).mpr fun w _ ↦ hBdd w v]
        with ω h1 h2
      rw [pow_succ, Matrix.mul_apply]
      calc |∑ w : V, (M ω ^ k) u w * M ω w v|
          ≤ ∑ w : V, |(M ω ^ k) u w * M ω w v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w : V, ((Fintype.card V : ℝ) * C) ^ k * C :=
            Finset.sum_le_sum fun w _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (h1 w (Finset.mem_univ w)) (h2 w (Finset.mem_univ w))
                (abs_nonneg _) (by positivity)
        _ = (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) * C) ^ k * C) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card V : ℝ) * C) ^ (k + 1) := by rw [pow_succ]; ring
  have htr_meas : AEMeasurable (fun ω ↦ Matrix.trace (M ω ^ m)) P := by
    simp_rw [Matrix.trace, Matrix.diag]
    have hsum := Finset.aemeasurable_sum (Finset.univ : Finset V) fun u _ ↦ (hentry m u u).1
    convert hsum using 1; ext ω; simp
  have htr_bdd : ∀ᵐ ω ∂P, ‖Matrix.trace (M ω ^ m)‖ ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * C) ^ m := by
    filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset V)).mpr fun u _ ↦
      (hentry m u u).2] with ω hω
    rw [Real.norm_eq_abs, Matrix.trace]
    calc |∑ u : V, (M ω ^ m) u u|
        ≤ ∑ u : V, |(M ω ^ m) u u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, ((Fintype.card V : ℝ) * C) ^ m :=
          Finset.sum_le_sum fun u _ ↦ hω u (Finset.mem_univ u)
      _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * C) ^ m := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact Integrable.of_bound htr_meas.aestronglyMeasurable _ htr_bdd

/-! ### 2. Closed-Walk Trace Expansion Helpers -/

private def walkVertex {V A : Type*} (next : V → A → V) (u₀ : V) :
    ∀ {ℓ : ℕ}, (Fin ℓ → A) → Fin (ℓ + 1) → V
  | 0, _, _ => u₀
  | _ + 1, a, i =>
      Fin.cases u₀ (fun j ↦ next (walkVertex next u₀ (fun k ↦ a k.castSucc) j) (a j)) i

private lemma walkVertex_zero {V A : Type*} (next : V → A → V) (u₀ : V) {ℓ : ℕ}
    (a : Fin ℓ → A) : walkVertex next u₀ a 0 = u₀ := by
  cases ℓ <;> rfl

private lemma walkVertex_castSucc {V A : Type*} (next : V → A → V) (u₀ : V) :
    ∀ {ℓ : ℕ} (a : Fin (ℓ + 1) → A) (i : Fin (ℓ + 1)),
      walkVertex next u₀ (fun k ↦ a k.castSucc) i = walkVertex next u₀ a i.castSucc
  | 0, _, i => by
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0; rfl
  | _ + 1, a, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [Fin.castSucc_succ]
      change next (walkVertex next u₀ (fun k ↦ a k.castSucc.castSucc) j) (a j.castSucc) =
        next (walkVertex next u₀ (fun k ↦ a k.castSucc) j.castSucc) (a j.castSucc)
      congr 1
      exact walkVertex_castSucc next u₀ (fun k ↦ a k.castSucc) j

private lemma walkVertex_succ {V A : Type*} (next : V → A → V) (u₀ : V) {ℓ : ℕ}
    (a : Fin ℓ → A) (j : Fin ℓ) :
    walkVertex next u₀ a j.succ = next (walkVertex next u₀ a j.castSucc) (a j) := by
  cases ℓ with
  | zero => exact Fin.elim0 j
  | succ _ =>
    change next (walkVertex next u₀ (fun k ↦ a k.castSucc) j) (a j) =
      next (walkVertex next u₀ a j.castSucc) (a j)
    rw [walkVertex_castSucc]

private lemma walkVertex_eq_of_lt {V A : Type*} (next : V → A → V) (u₀ : V) {ℓ : ℕ}
    (f₁ f₂ : Fin ℓ → A) : ∀ (m : ℕ) (hm : m ≤ ℓ),
    (∀ r : Fin ℓ, r.1 < m → f₁ r = f₂ r) →
    walkVertex next u₀ f₁ ⟨m, by omega⟩ = walkVertex next u₀ f₂ ⟨m, by omega⟩
  | 0, _, _ => by simp [walkVertex_zero]
  | m + 1, hm, hagree => by
    have h1 := walkVertex_succ next u₀ f₁ ⟨m, by omega⟩
    have h2 := walkVertex_succ next u₀ f₂ ⟨m, by omega⟩
    change walkVertex next u₀ f₁ (⟨m, by omega⟩ : Fin ℓ).succ =
      walkVertex next u₀ f₂ (⟨m, by omega⟩ : Fin ℓ).succ
    rw [h1, h2, hagree ⟨m, by omega⟩ (Nat.lt_succ_self m)]
    congr 1
    exact walkVertex_eq_of_lt next u₀ f₁ f₂ m (by omega) fun r hr ↦ hagree r (Nat.lt_succ_of_lt hr)

private lemma matrix_pow_apply_eq_sum_walks {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (next : V → A → V) (f : V → A → ℝ) :
    ∀ (ℓ : ℕ) (u₀ v : V),
      ((Matrix.of fun u w ↦ ∑ a : A with next u a = w, f u a) ^ ℓ) u₀ v =
        ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = v,
          ∏ j : Fin ℓ, f (walkVertex next u₀ a j.castSucc) (a j)
  | 0, u₀, v => by
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : u₀ = v
    · subst h; simp [walkVertex_zero]
    · simp [walkVertex_zero, h]
  | ℓ + 1, u₀, v => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum_walks next f ℓ u₀]
    have hstep : ∀ w : V,
        (∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = w,
            ∏ j : Fin ℓ, f (walkVertex next u₀ a j.castSucc) (a j)) *
          (∑ b : A with next w b = v, f w b) =
        ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = w,
          ∑ b : A with next w b = v,
            (∏ j : Fin ℓ, f (walkVertex next u₀ a j.castSucc) (a j)) * f w b := fun w ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    simp_rw [Matrix.of_apply, hstep]
    let e : (Fin (ℓ + 1) → A) ≃ (Fin ℓ → A) × A :=
      { toFun := fun a ↦ (fun j ↦ a j.castSucc, a (Fin.last ℓ))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun a ↦ by
          ext i
          cases i using Fin.lastCases with
          | last => simp
          | cast i' => simp
        right_inv := fun p ↦ by ext <;> simp }
    simp_rw [← Finset.sum_product']
    have hsig :
        (∑ x : V, ∑ p ∈ (Finset.univ.filter fun a : Fin ℓ → A ↦
            walkVertex next u₀ a (Fin.last ℓ) = x) ×ˢ
            (Finset.univ.filter fun b : A ↦ next x b = v),
          (∏ j : Fin ℓ, f (walkVertex next u₀ p.1 j.castSucc) (p.1 j)) * f x p.2) =
        ∑ q ∈ (Finset.univ : Finset V).sigma (fun x ↦
          (Finset.univ.filter fun a : Fin ℓ → A ↦ walkVertex next u₀ a (Fin.last ℓ) = x) ×ˢ
            (Finset.univ.filter fun b : A ↦ next x b = v)),
          (∏ j : Fin ℓ, f (walkVertex next u₀ q.2.1 j.castSucc) (q.2.1 j)) * f q.1 q.2.2 :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    symm
    refine Finset.sum_bij
      (fun a _ ↦ (⟨walkVertex next u₀ (fun j : Fin ℓ ↦ a j.castSucc) (Fin.last ℓ),
        (fun j : Fin ℓ ↦ a j.castSucc, a (Fin.last ℓ))⟩ : Σ _ : V, (Fin ℓ → A) × A)) ?_ ?_ ?_ ?_
    · intro a ha
      have hlast : walkVertex next u₀ a (Fin.last (ℓ + 1)) = v := (Finset.mem_filter.mp ha).2
      have hsucc : walkVertex next u₀ a (Fin.last (ℓ + 1)) =
          next (walkVertex next u₀ (fun j ↦ a j.castSucc) (Fin.last ℓ)) (a (Fin.last ℓ)) := by
        simpa [Fin.succ_last, walkVertex_castSucc] using walkVertex_succ next u₀ a (Fin.last ℓ)
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, Finset.mem_filter,
        true_and]
      exact hsucc ▸ hlast
    · intro a₁ _ a₂ _ h
      have hp : (fun j : Fin ℓ ↦ a₁ j.castSucc, a₁ (Fin.last ℓ)) =
          (fun j : Fin ℓ ↦ a₂ j.castSucc, a₂ (Fin.last ℓ)) := by
        simpa using congrArg Sigma.snd h
      exact e.injective hp
    · rintro ⟨w, ⟨a₀, b₀⟩⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, Finset.mem_filter,
        true_and] at hmem
      refine ⟨Fin.snoc a₀ b₀, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := walkVertex_succ next u₀ (Fin.snoc a₀ b₀) (Fin.last ℓ)
        have hsnoc : (fun j : Fin ℓ ↦ (Fin.snoc (α := fun _ ↦ A) a₀ b₀) j.castSucc) = a₀ :=
          funext fun j ↦ by simp
        rw [show Fin.last (ℓ + 1) = (Fin.last ℓ).succ from rfl, h1, ← walkVertex_castSucc, hsnoc,
          Fin.snoc_last, hmem.1]
        exact hmem.2
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · simp [Fin.snoc_castSucc, hmem.1]
        · ext <;> simp
    · intro a ha
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1
        exact (walkVertex_castSucc next u₀ a j.castSucc).symm
      · congr 1
        exact (walkVertex_castSucc next u₀ a (Fin.last ℓ)).symm

/-! ### 3. Single-Clause ($2$-XOR) Closed-Walk Trace Bound -/

/-- Weighted random matrix whose $(u, v)$ entry sums `w u a * b (clause u a)` over all steps `a`
with `next u a = v`. -/
def singleStepMatrix {Ω V E A : Type*} [Fintype A] [DecidableEq V]
    (next : V → A → V) (w : V → A → ℝ) (clause : V → A → E) (b : E → Ω → ℝ) (ω : Ω) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ a : A with next u a = v, w u a * b (clause u a) ω

/-- Entry formula for `singleStepMatrix`. -/
lemma singleStepMatrix_apply {Ω V E A : Type*} [Fintype A] [DecidableEq V]
    (next : V → A → V) (w : V → A → ℝ) (clause : V → A → E) (b : E → Ω → ℝ) (ω : Ω) (u v : V) :
    singleStepMatrix next w clause b ω u v =
      ∑ a : A with next u a = v, w u a * b (clause u a) ω := by
  unfold singleStepMatrix; rfl

/-- Sharper single-clause ($2$-XOR) Rademacher closed-walk expected-trace bound:
$\mathbb{E}[\mathrm{tr}(W^\ell)] \le |V| \cdot (2 C)^\ell$ whenever every vertex has total step
weight $\le B_{\mathrm{fresh}}$, every reused clause has total step weight $\le B_{\mathrm{reuse}}$,
$B_{\mathrm{fresh}} \cdot ((\ell / 2) B_{\mathrm{reuse}}) \le C^2$, and
$(\ell / 2) B_{\mathrm{reuse}} \le C$. -/
theorem expected_trace_bound_single_half {Ω V E A : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] [Finite E] [DecidableEq E] [Fintype A] {P : Measure Ω}
    {b : E → Ω → ℝ} (hIndep : iIndepFun b P)
    (hLaw : ∀ e : E, HasLaw (b e) rademacherMeasure P)
    (next : V → A → V) (w : V → A → ℝ) (clause : V → A → E)
    (hw : ∀ u a, 0 ≤ w u a)
    {B_fresh B_reuse C : ℝ} (hBf : 0 ≤ B_fresh) (hBr : 0 ≤ B_reuse) (hC : 0 ≤ C)
    (hfresh : ∀ u : V, (∑ a : A, w u a) ≤ B_fresh)
    (hreuse : ∀ (u : V) (e₀ : E), (∑ a : A with clause u a = e₀, w u a) ≤ B_reuse)
    {ℓ : ℕ}
    (hpair : B_fresh * (((ℓ : ℝ) / 2) * B_reuse) ≤ C ^ 2)
    (hsingle : ((ℓ : ℝ) / 2) * B_reuse ≤ C) :
    ∫ ω, Matrix.trace (singleStepMatrix next w clause b ω ^ ℓ) ∂P ≤
      (Fintype.card V : ℝ) * (2 * C) ^ ℓ := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have htr_eq : ∀ ω : Ω,
      Matrix.trace (singleStepMatrix next w clause b ω ^ ℓ) =
        ∑ u₀ : V, ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
          (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
            ∏ j : Fin ℓ, b (clause (walkVertex next u₀ a j.castSucc) (a j)) ω := fun ω ↦ by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    change ((singleStepMatrix next w clause b ω) ^ ℓ) u₀ u₀ = _
    rw [singleStepMatrix, matrix_pow_apply_eq_sum_walks]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [htr_eq]
  have hint_term : ∀ (u₀ : V) (a : Fin ℓ → A),
      Integrable (fun ω ↦
        (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
          ∏ j : Fin ℓ, b (clause (walkVertex next u₀ a j.castSucc) (a j)) ω) P := fun u₀ a ↦ by
    have hmeas : AEMeasurable (fun ω ↦
        ∏ j : Fin ℓ, b (clause (walkVertex next u₀ a j.castSucc) (a j)) ω) P := by
      have hprod := Finset.aemeasurable_prod (Finset.univ : Finset (Fin ℓ)) fun j _ ↦
        (hLaw (clause (walkVertex next u₀ a j.castSucc) (a j))).aemeasurable
      convert hprod using 1; ext ω; simp
    have hbdd : ∀ᵐ ω ∂P,
        ‖∏ j : Fin ℓ, b (clause (walkVertex next u₀ a j.castSucc) (a j)) ω‖ ≤ (1 : ℝ) := by
      filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset E)).mpr fun e _ ↦
        ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hLaw e).map_eq] with ω hω
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact le_of_eq (Finset.prod_eq_one fun j _ ↦ by
        rcases hω (clause _ (a j)) (Finset.mem_univ _) with h | h <;> rw [h] <;> norm_num)
    exact (Integrable.of_bound hmeas.aestronglyMeasurable 1 hbdd).const_mul _
  rw [integral_finsetSum _ fun u₀ _ ↦ integrable_finsetSum _ fun a _ ↦ hint_term u₀ a]
  have hsum_int : ∀ u₀ : V,
      (∫ ω, ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
          (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
            ∏ j : Fin ℓ, b (clause (walkVertex next u₀ a j.castSucc) (a j)) ω ∂P) =
      ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
        (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
          if ∀ e : E, Even (Finset.univ.filter fun j : Fin ℓ ↦
              clause (walkVertex next u₀ a j.castSucc) (a j) = e).card then 1 else 0 :=
    fun u₀ ↦ by
      rw [integral_finsetSum _ fun a _ ↦ hint_term u₀ a]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul, integral_prod_rademacher_eq_ite hIndep hLaw]
  simp_rw [hsum_int]
  -- Bound the sum over even-multiplicity closed walks from each `u₀` by `(2 * C) ^ ℓ`.
  suffices hper_u : ∀ u₀ : V,
      (∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
        (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
          if ∀ e : E, Even (Finset.univ.filter fun j : Fin ℓ ↦
              clause (walkVertex next u₀ a j.castSucc) (a j) = e).card then 1 else 0) ≤
        (2 * C) ^ ℓ by
    calc (∑ u₀ : V, _)
        ≤ ∑ _u₀ : V, (2 * C) ^ ℓ := Finset.sum_le_sum fun u₀ _ ↦ hper_u u₀
      _ = (Fintype.card V : ℝ) * (2 * C) ^ ℓ := by simp [Finset.sum_const, nsmul_eq_mul]
  intro u₀
  by_cases hA_ne : Nonempty A
  · obtain ⟨a_def⟩ := hA_ne
    let prevSet : (Fin ℓ → A) → Fin ℓ → Finset E := fun a j ↦
      (Finset.univ.filter (· < j)).image fun i ↦ clause (walkVertex next u₀ a i.castSucc) (a i)
    let prof : (Fin ℓ → A) → (Fin ℓ → Bool) := fun a j ↦
      decide (clause (walkVertex next u₀ a j.castSucc) (a j) ∈ prevSet a j)
    -- For any even-multiplicity walk `a`, `#(fresh) ≤ #(reused)` (i.e., `m_false ≤ m_true`).
    have hprof_count : ∀ a : Fin ℓ → A,
        (∀ e : E, Even (Finset.univ.filter fun j : Fin ℓ ↦
            clause (walkVertex next u₀ a j.castSucc) (a j) = e).card) →
        (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = false).card ≤
          (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = true).card := fun a heven ↦ by
      let cl : Fin ℓ → E := fun j ↦ clause (walkVertex next u₀ a j.castSucc) (a j)
      let U : Finset E := Finset.univ.image cl
      have hfresh_eq : (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = false).card = U.card := by
        have hbij : ∀ e ∈ U, ∃ j : Fin ℓ, cl j = e ∧
            ∀ i : Fin ℓ, i < j → cl i ≠ e := fun e he ↦ by
          let s := Finset.univ.filter fun j : Fin ℓ ↦ cl j = e
          have hs : s.Nonempty := by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          refine ⟨s.min' hs, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2, fun i hi hci ↦ ?_⟩
          exact not_le.mpr hi (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩))
        refine Finset.card_bij (fun j _ ↦ cl j) ?_ ?_ ?_
        · intro j _; exact Finset.mem_image_of_mem cl (Finset.mem_univ j)
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : cl j₁ ∉ prevSet a j₁ := by
            simpa [prof, prevSet, cl] using (Finset.mem_filter.mp hj₁).2
          have h2 : cl j₂ ∉ prevSet a j₂ := by
            simpa [prof, prevSet, cl] using (Finset.mem_filter.mp hj₂).2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact h2 (Finset.mem_image.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt⟩,
              heq⟩)
          · exact h1 (Finset.mem_image.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hgt⟩,
              heq.symm⟩)
        · intro e he
          obtain ⟨j, hcj, hmin⟩ := hbij e he
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hcj⟩
          simp only [prof, decide_eq_false_iff_not, prevSet, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, not_exists, not_and]
          intro i hi
          change cl i ≠ cl j
          rw [hcj]; exact hmin i hi
      have h2U : 2 * U.card ≤ ℓ := by
        have hsum_fib : (∑ e ∈ U, (Finset.univ.filter fun j : Fin ℓ ↦ cl j = e).card) = ℓ := by
          simpa [U, Fintype.card_fin] using
            (Finset.card_eq_sum_card_fiberwise (f := cl)
              (s := (Finset.univ : Finset (Fin ℓ))) (t := U)
              (fun j _ ↦ Finset.mem_image_of_mem cl (Finset.mem_univ j))).symm
        have hge2 : ∀ e ∈ U, 2 ≤ (Finset.univ.filter fun j : Fin ℓ ↦ cl j = e).card :=
            fun e he ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
          have hpos : 0 < (Finset.univ.filter fun i : Fin ℓ ↦ cl i = cl j).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
          obtain ⟨m, hm⟩ := heven (cl j)
          dsimp only [cl] at hm hpos ⊢
          omega
        calc 2 * U.card = ∑ _e ∈ U, 2 := by simp [Finset.sum_const, mul_comm]
          _ ≤ ∑ e ∈ U, (Finset.univ.filter fun j : Fin ℓ ↦ cl j = e).card :=
              Finset.sum_le_sum hge2
          _ = ℓ := hsum_fib
      have hsum_tf : (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = false).card +
          (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = true).card = ℓ := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
          (p := fun j : Fin ℓ ↦ prof a j = false)
        simpa [Bool.not_eq_false] using h
      omega
    -- Partition walks by their profile `τ : Fin ℓ → Bool` (only `m_false ≤ m_true` survive).
    let goodProfs : Finset (Fin ℓ → Bool) := Finset.univ.filter fun τ ↦
      (Finset.univ.filter fun j : Fin ℓ ↦ τ j = false).card ≤
        (Finset.univ.filter fun j : Fin ℓ ↦ τ j = true).card
    have hprof_eq_prefix : ∀ (f₁ f₂ : Fin ℓ → A) (m : ℕ) (hm : m < ℓ),
        (∀ r : Fin ℓ, r.1 ≤ m → f₁ r = f₂ r) → prof f₁ ⟨m, hm⟩ = prof f₂ ⟨m, hm⟩ := by
      intro f₁ f₂ m hm hagree
      have hwalk_m : walkVertex next u₀ f₁ (⟨m, hm⟩ : Fin ℓ).castSucc =
          walkVertex next u₀ f₂ (⟨m, hm⟩ : Fin ℓ).castSucc :=
        walkVertex_eq_of_lt next u₀ f₁ f₂ m (by omega) fun r hr ↦ hagree r (by omega)
      have hprev_m : prevSet f₁ ⟨m, hm⟩ = prevSet f₂ ⟨m, hm⟩ := by
        refine Finset.image_congr fun i hi ↦ ?_
        have hlt : i.1 < m := (Finset.mem_filter.mp hi).2
        rw [hagree i (by omega), show i.castSucc = ⟨i.1, by omega⟩ from rfl,
          walkVertex_eq_of_lt next u₀ f₁ f₂ i.1 (by omega) fun r hr ↦ hagree r (by omega)]
      simp only [prof, hwalk_m, hagree ⟨m, hm⟩ le_rfl, hprev_m]
    -- Suffix weight bound by backward induction on `k` with `S_prev.card ≤ ℓ / 2` via `ha₀`.
    have hprefix_bound : ∀ (τ : Fin ℓ → Bool),
        (Finset.univ.filter fun j : Fin ℓ ↦ τ j = false).card ≤ ℓ / 2 →
        ∀ (k : ℕ) (hk : k ≤ ℓ) (a₀ : Fin (ℓ - k) → A),
        (∀ i : Fin (ℓ - k),
          prof (fun r ↦ if hr : r.1 < ℓ - k then a₀ ⟨r.1, hr⟩ else a_def) ⟨i.1, by omega⟩ =
            τ ⟨i.1, by omega⟩) →
        let wStep : Bool → ℝ := fun b ↦ if b then ((ℓ : ℝ) / 2) * B_reuse else B_fresh
        (∑ a₁ : Fin k → A with ∀ i : Fin k,
            prof (fun r ↦ if hr : r.1 < ℓ - k then a₀ ⟨r.1, hr⟩ else a₁ ⟨r.1 - (ℓ - k), by omega⟩)
              ⟨ℓ - k + i.1, by omega⟩ = τ ⟨ℓ - k + i.1, by omega⟩,
          ∏ i : Fin k,
            let j : Fin ℓ := ⟨ℓ - k + i.1, by omega⟩
            let full : Fin ℓ → A := fun r ↦
              if hr : r.1 < ℓ - k then a₀ ⟨r.1, hr⟩ else a₁ ⟨r.1 - (ℓ - k), by omega⟩
            w (walkVertex next u₀ full j.castSucc) (full j)) ≤
        ∏ i : Fin k, wStep (τ ⟨ℓ - k + i.1, by omega⟩) := by
      intro τ hτ_half k
      induction k with
      | zero => intro _ _ _; simp
      | succ k ih =>
        intro hk a₀ ha₀
        dsimp only
        let j₀ : Fin ℓ := ⟨ℓ - (k + 1), by omega⟩
        let econs : (Fin (k + 1) → A) ≃ A × (Fin k → A) :=
          { toFun := fun a₁ ↦ (a₁ 0, fun i ↦ a₁ i.succ)
            invFun := fun p ↦ Fin.cons (α := fun _ ↦ A) p.1 p.2
            left_inv := fun a₁ ↦ by ext i; cases i using Fin.cases <;> simp
            right_inv := fun p ↦ by ext <;> simp }
        let full0 : Fin ℓ → A := fun r ↦
          if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩ else a_def
        let u_j : V := walkVertex next u₀ full0 j₀.castSucc
        let S_prev : Finset E := prevSet full0 j₀
        have hS_card : S_prev.card ≤ ℓ / 2 := by
          let cl0 : Fin ℓ → E := fun i ↦ clause (walkVertex next u₀ full0 i.castSucc) (full0 i)
          have hsub : S_prev ⊆ (Finset.univ.filter fun j : Fin ℓ ↦ τ j = false).image cl0 := by
            intro e he; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
            let s := (Finset.univ.filter (· < j₀)).filter fun q ↦ cl0 q = cl0 i
            have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
            let i₀ := s.min' hs
            have hi₀ := Finset.min'_mem s hs
            have hlt_j0 : i₀ < j₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).1).2
            have hcl_eq : cl0 i₀ = cl0 i := (Finset.mem_filter.mp hi₀).2
            have hnot_prev : cl0 i₀ ∉ prevSet full0 i₀ := by
              intro hmem; obtain ⟨r, hr_lt, hr_cl⟩ := Finset.mem_image.mp hmem
              have hr_lt' : r < i₀ := (Finset.mem_filter.mp hr_lt).2
              exact not_le.mpr hr_lt' (Finset.min'_le s r (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_lt'.trans hlt_j0⟩,
                  hr_cl.trans hcl_eq⟩))
            have hprof_false : prof full0 i₀ = false := by
              simpa [prof, cl0, decide_eq_false_iff_not] using hnot_prev
            have hτ_eq : τ i₀ = false := by
              simpa [full0, Fin.ext_iff] using (ha₀ ⟨i₀.1, hlt_j0⟩).symm.trans hprof_false
            exact Finset.mem_image.mpr
              ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_eq⟩, hcl_eq⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hτ_half)
        let extA : A → Fin (ℓ - k) → A := fun b₀ r ↦
          if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩ else b₀
        let fFull : A → (Fin k → A) → (Fin ℓ → A) := fun b₀ a_tail r ↦
          if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
          else (Fin.cons (α := fun _ ↦ A) b₀ a_tail)
            (⟨r.1 - (ℓ - (k + 1)), by have := r.isLt; omega⟩ : Fin (k + 1))
        have hfFull_prefix : ∀ b₀ a_tail (r : Fin ℓ), r.1 < ℓ - (k + 1) →
            fFull b₀ a_tail r = full0 r := fun b₀ a_tail r hr ↦ by simp [fFull, full0, hr]
        have hfFull_u : ∀ b₀ a_tail,
            walkVertex next u₀ (fFull b₀ a_tail) j₀.castSucc = u_j := fun b₀ a_tail ↦
          walkVertex_eq_of_lt next u₀ (fFull b₀ a_tail) full0 (ℓ - (k + 1)) (by omega)
            (hfFull_prefix b₀ a_tail)
        have hfFull_prev : ∀ b₀ a_tail, prevSet (fFull b₀ a_tail) j₀ = S_prev := fun b₀ a_tail ↦ by
          refine Finset.image_congr fun i hi ↦ ?_
          have hlt : i.1 < ℓ - (k + 1) := (Finset.mem_filter.mp hi).2
          rw [hfFull_prefix b₀ a_tail i hlt, show i.castSucc = ⟨i.1, by omega⟩ from rfl,
            walkVertex_eq_of_lt next u₀ (fFull b₀ a_tail) full0 i.1 (by omega)
              fun r hr ↦ hfFull_prefix b₀ a_tail r (hr.trans hlt)]
        have hfFull_j0 : ∀ b₀ a_tail, fFull b₀ a_tail j₀ = b₀ := fun b₀ a_tail ↦ by
          simp [fFull, j₀]
        have hfFull_ext : ∀ b₀ a_tail (r : Fin ℓ),
            fFull b₀ a_tail r =
              if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
              else a_tail ⟨r.1 - (ℓ - k), by omega⟩ := fun b₀ a_tail r ↦ by
          by_cases h1 : r.1 < ℓ - (k + 1)
          · simp [fFull, extA, h1, show r.1 < ℓ - k by omega]
          · by_cases h2 : r.1 < ℓ - k
            · simp [fFull, extA, h1, h2, show r.1 - (ℓ - (k + 1)) = 0 by omega]
            · have heq : r.1 - (ℓ - (k + 1)) = (r.1 - (ℓ - k)) + 1 := by omega
              simp only [fFull, h1, h2, ↓reduceDIte, heq]
              exact Fin.cons_succ (α := fun _ ↦ A) b₀ a_tail
                ⟨r.1 - (ℓ - k), by have := r.isLt; omega⟩
        have hreindex :
            (∑ a₁ : Fin (k + 1) → A with ∀ i : Fin (k + 1),
                prof (fun r ↦ if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
                    else a₁ ⟨r.1 - (ℓ - (k + 1)), by omega⟩)
                  ⟨ℓ - (k + 1) + i.1, by omega⟩ = τ ⟨ℓ - (k + 1) + i.1, by omega⟩,
              ∏ i : Fin (k + 1),
                let j : Fin ℓ := ⟨ℓ - (k + 1) + i.1, by omega⟩
                let full : Fin ℓ → A := fun r ↦
                  if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
                  else a₁ ⟨r.1 - (ℓ - (k + 1)), by omega⟩
                w (walkVertex next u₀ full j.castSucc) (full j)) =
            ∑ b₀ : A with decide (clause u_j b₀ ∈ S_prev) = τ j₀,
              w u_j b₀ *
                ∑ a_tail : Fin k → A with ∀ i : Fin k,
                    prof (fun r ↦ if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                        else a_tail ⟨r.1 - (ℓ - k), by omega⟩)
                      ⟨ℓ - k + i.1, by omega⟩ = τ ⟨ℓ - k + i.1, by omega⟩,
                  ∏ i : Fin k,
                    let j : Fin ℓ := ⟨ℓ - k + i.1, by omega⟩
                    let full : Fin ℓ → A := fun r ↦
                      if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                      else a_tail ⟨r.1 - (ℓ - k), by omega⟩
                    w (walkVertex next u₀ full j.castSucc) (full j) := by
          simp only [Finset.sum_filter]
          rw [← econs.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
          have hcond_eq : ∀ a_tail : Fin k → A,
              (∀ i : Fin (k + 1),
                prof (fFull b₀ a_tail) ⟨ℓ - (k + 1) + i.1, by omega⟩ =
                  τ ⟨ℓ - (k + 1) + i.1, by omega⟩) ↔
              (decide (clause u_j b₀ ∈ S_prev) = τ j₀ ∧
                ∀ i : Fin k,
                  prof (fun r ↦ if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                    else a_tail ⟨r.1 - (ℓ - k), by omega⟩) ⟨ℓ - k + i.1, by omega⟩ =
                    τ ⟨ℓ - k + i.1, by omega⟩) := fun a_tail ↦ by
            rw [Fin.forall_fin_succ]
            refine and_congr ?_ (forall_congr' fun i ↦ ?_)
            · simp only [prof, hfFull_u, hfFull_prev, hfFull_j0, j₀, Fin.val_zero, add_zero]
            · rw [funext (hfFull_ext b₀ a_tail),
                show (⟨ℓ - (k + 1) + i.succ.1, by omega⟩ : Fin ℓ) = ⟨ℓ - k + i.1, by omega⟩ from
                  Fin.ext (by simp; omega)]
          by_cases h1 : decide (clause u_j b₀ ∈ S_prev) = τ j₀
          · simp only [h1, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a_tail _ ↦ ?_
            have hfeq : (fun r : Fin ℓ ↦ if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
                else econs.symm (b₀, a_tail) ⟨r.1 - (ℓ - (k + 1)), by omega⟩) =
                fFull b₀ a_tail := rfl
            by_cases h2 : ∀ i : Fin k,
                prof (fun r ↦ if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                  else a_tail ⟨r.1 - (ℓ - k), by omega⟩) ⟨ℓ - k + i.1, by omega⟩ =
                  τ ⟨ℓ - k + i.1, by omega⟩
            · simp only [hfeq, (hcond_eq a_tail).mpr ⟨h1, h2⟩, h2, implies_true, ↓reduceIte]
              rw [Fin.prod_univ_succ]; congr 1
              · simp only [show (⟨ℓ - (k + 1) + (0 : Fin (k + 1)).1, by omega⟩ : Fin ℓ) = j₀ from
                  Fin.ext (by simp [j₀]), hfFull_u, show ¬ ℓ - (k + 1) + (0 : Fin (k + 1)).1 <
                  ℓ - (k + 1) by simp, ↓reduceDIte, econs, Equiv.coe_fn_symm_mk,
                  show (⟨ℓ - (k + 1) + (0 : Fin (k + 1)).1 - (ℓ - (k + 1)), by omega⟩ :
                    Fin (k + 1)) = 0 from Fin.ext (by simp), Fin.cons_zero]
              · refine Finset.prod_congr rfl fun i _ ↦ ?_
                simp only [funext (hfFull_ext b₀ a_tail),
                  show (⟨ℓ - (k + 1) + i.succ.1, by omega⟩ : Fin ℓ) = ⟨ℓ - k + i.1, by omega⟩ from
                    Fin.ext (by simp; omega),
                  show ¬ ℓ - (k + 1) + i.succ.1 < ℓ - (k + 1) by omega,
                  show ¬ ℓ - k + i.1 < ℓ - k by omega, ↓reduceDIte, econs, Equiv.coe_fn_symm_mk,
                  show (⟨ℓ - (k + 1) + i.succ.1 - (ℓ - (k + 1)), by omega⟩ : Fin (k + 1)) =
                    i.succ from Fin.ext (by simp),
                  show (⟨ℓ - k + i.1 - (ℓ - k), by omega⟩ : Fin k) = i from
                    Fin.ext (Nat.add_sub_cancel_left (ℓ - k) i.1), Fin.cons_succ]
            · simp only [hfeq, h2, show ¬ ∀ i : Fin (k + 1), prof (fFull b₀ a_tail)
                ⟨ℓ - (k + 1) + i.1, by omega⟩ = τ ⟨ℓ - (k + 1) + i.1, by omega⟩ from
                fun h ↦ h2 ((hcond_eq a_tail).mp h).2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte]
            refine Finset.sum_eq_zero fun a_tail _ ↦ ?_
            simp only [show (fun r : Fin ℓ ↦ if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
                else econs.symm (b₀, a_tail) ⟨r.1 - (ℓ - (k + 1)), by omega⟩) =
                fFull b₀ a_tail from rfl,
              show ¬ ∀ i : Fin (k + 1), prof (fFull b₀ a_tail) ⟨ℓ - (k + 1) + i.1, by omega⟩ =
                τ ⟨ℓ - (k + 1) + i.1, by omega⟩ from fun h ↦ h1 ((hcond_eq a_tail).mp h).1,
              ↓reduceIte]
        rw [hreindex]
        have hstep_le :
            (∑ b₀ : A with decide (clause u_j b₀ ∈ S_prev) = τ j₀, w u_j b₀) ≤
              if τ j₀ then ((ℓ : ℝ) / 2) * B_reuse else B_fresh := by
          cases hτ : τ j₀
          · refine (Finset.sum_le_univ_sum_of_nonneg fun b₀ ↦ hw u_j b₀).trans (hfresh u_j)
          · simp only [decide_eq_true_eq, ↓reduceIte]
            have hS_real : (S_prev.card : ℝ) ≤ (ℓ : ℝ) / 2 := by
              have : (2 : ℝ) * (S_prev.card : ℝ) ≤ (ℓ : ℝ) := by
                exact_mod_cast (by omega : 2 * S_prev.card ≤ ℓ)
              linarith
            calc (∑ b₀ : A with clause u_j b₀ ∈ S_prev, w u_j b₀)
                = ∑ e₀ ∈ S_prev, ∑ b₀ : A with clause u_j b₀ = e₀, w u_j b₀ := by
                  rw [← Finset.sum_fiberwise_of_maps_to (g := fun b₀ ↦ clause u_j b₀)
                    (fun b₀ hb₀ ↦ (Finset.mem_filter.mp hb₀).2)]
                  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
                  congr 1; ext b₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ ‹_›, h⟩⟩
              _ ≤ ∑ _e₀ ∈ S_prev, B_reuse := Finset.sum_le_sum fun e₀ _ ↦ hreuse u_j e₀
              _ = (S_prev.card : ℝ) * B_reuse := by simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((ℓ : ℝ) / 2) * B_reuse := mul_le_mul_of_nonneg_right hS_real hBr
        have ha₀_ext : ∀ b₀, decide (clause u_j b₀ ∈ S_prev) = τ j₀ →
            ∀ i : Fin (ℓ - k),
              prof (fun r ↦ if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩ else a_def)
                ⟨i.1, by omega⟩ = τ ⟨i.1, by omega⟩ := by
          intro b₀ hb₀ i
          let full_k : Fin ℓ → A := fun r ↦
            if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩ else a_def
          by_cases hlt : i.1 < ℓ - (k + 1)
          · rw [hprof_eq_prefix full_k full0 i.1 (by omega) fun r hr ↦ by
              simp [full_k, full0, extA, lt_of_le_of_lt hr hlt, show r.1 < ℓ - k by omega]]
            exact ha₀ ⟨i.1, hlt⟩
          · have hidx : (⟨i.1, by omega⟩ : Fin ℓ) = j₀ :=
              Fin.ext (by simp [j₀, show i.1 = ℓ - (k + 1) by have := i.isLt; omega])
            rw [hidx]
            have hagree : ∀ r : Fin ℓ, r.1 < ℓ - (k + 1) → full_k r = full0 r := fun r hr ↦ by
              simp [full_k, full0, extA, hr, show r.1 < ℓ - k by omega]
            have hwalk_j0 : walkVertex next u₀ full_k j₀.castSucc = u_j :=
              walkVertex_eq_of_lt next u₀ full_k full0 (ℓ - (k + 1)) (by omega) hagree
            have hprev_j0 : prevSet full_k j₀ = S_prev := by
              refine Finset.image_congr fun r hr ↦ ?_
              have hr_lt : r.1 < ℓ - (k + 1) := (Finset.mem_filter.mp hr).2
              rw [hagree r hr_lt, show r.castSucc = ⟨r.1, by omega⟩ from rfl,
                walkVertex_eq_of_lt next u₀ full_k full0 r.1 (by omega)
                  fun q hq ↦ hagree q (hq.trans hr_lt)]
            have hval_j0 : full_k j₀ = b₀ := by
              simp [full_k, extA, show ¬ j₀.1 < ℓ - (k + 1) by simp [j₀],
                show j₀.1 < ℓ - k by simp [j₀]; omega]
            change decide (clause (walkVertex next u₀ full_k j₀.castSucc) (full_k j₀) ∈
              prevSet full_k j₀) = τ j₀
            rw [hwalk_j0, hprev_j0, hval_j0]
            exact hb₀
        calc (∑ b₀ : A with decide (clause u_j b₀ ∈ S_prev) = τ j₀, w u_j b₀ * _)
            ≤ ∑ b₀ : A with decide (clause u_j b₀ ∈ S_prev) = τ j₀,
                w u_j b₀ * ∏ i : Fin k,
                  (if τ ⟨ℓ - k + i.1, by omega⟩ then ((ℓ : ℝ) / 2) * B_reuse else B_fresh) := by
              refine Finset.sum_le_sum fun b₀ hb₀ ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (ih (by omega) (extA b₀) (ha₀_ext b₀ (Finset.mem_filter.mp hb₀).2)) (hw u_j b₀)
          _ = (∑ b₀ : A with decide (clause u_j b₀ ∈ S_prev) = τ j₀, w u_j b₀) *
                ∏ i : Fin k,
                  (if τ ⟨ℓ - k + i.1, by omega⟩ then ((ℓ : ℝ) / 2) * B_reuse else B_fresh) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (if τ j₀ then ((ℓ : ℝ) / 2) * B_reuse else B_fresh) *
                ∏ i : Fin k,
                  (if τ ⟨ℓ - k + i.1, by omega⟩ then ((ℓ : ℝ) / 2) * B_reuse else B_fresh) :=
              mul_le_mul_of_nonneg_right hstep_le
                (Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity)
          _ = ∏ i : Fin (k + 1),
                (if τ ⟨ℓ - (k + 1) + i.1, by omega⟩ then ((ℓ : ℝ) / 2) * B_reuse else B_fresh) := by
              rw [Fin.prod_univ_succ]
              congr 1
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [show (⟨ℓ - (k + 1) + i.succ.1, by omega⟩ : Fin ℓ) = ⟨ℓ - k + i.1, by omega⟩ from
                Fin.ext (by simp; omega)]
    -- Combine over all `τ ∈ goodProfs`:
    have hprod_le_C : ∀ τ ∈ goodProfs,
        (∏ j : Fin ℓ, (if τ j then ((ℓ : ℝ) / 2) * B_reuse else B_fresh)) ≤ C ^ ℓ :=
        fun τ hτ ↦ by
      have hcnt : (Finset.univ.filter fun j : Fin ℓ ↦ τ j = false).card ≤
          (Finset.univ.filter fun j : Fin ℓ ↦ τ j = true).card := (Finset.mem_filter.mp hτ).2
      let mf := (Finset.univ.filter fun j : Fin ℓ ↦ τ j = false).card
      let mt := (Finset.univ.filter fun j : Fin ℓ ↦ τ j = true).card
      have hsum_card : mf + mt = ℓ := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
          (p := fun j : Fin ℓ ↦ τ j = false)
        simpa [mf, mt, Bool.not_eq_false] using h
      have hprod_eq : (∏ j : Fin ℓ, (if τ j then ((ℓ : ℝ) / 2) * B_reuse else B_fresh)) =
          B_fresh ^ mf * (((ℓ : ℝ) / 2) * B_reuse) ^ mt := by
        rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
          (p := fun j : Fin ℓ ↦ τ j = false)]
        congr 1
        · calc (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = false),
                if τ j then ((ℓ : ℝ) / 2) * B_reuse else B_fresh)
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = false), B_fresh :=
                Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
            _ = B_fresh ^ mf := Finset.prod_const _
        · calc (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ ¬ τ j = false),
                if τ j then ((ℓ : ℝ) / 2) * B_reuse else B_fresh)
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = true),
                  (((ℓ : ℝ) / 2) * B_reuse) := by
                refine Finset.prod_congr ?_ fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
                ext j; simp
            _ = (((ℓ : ℝ) / 2) * B_reuse) ^ mt := Finset.prod_const _
      rw [hprod_eq, show mt = mf + (mt - mf) by omega, pow_add, ← mul_assoc, ← mul_pow]
      calc (B_fresh * (((ℓ : ℝ) / 2) * B_reuse)) ^ mf * (((ℓ : ℝ) / 2) * B_reuse) ^ (mt - mf)
          ≤ (C ^ 2) ^ mf * C ^ (mt - mf) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hpair mf)
              (pow_le_pow_left₀ (by positivity) hsingle (mt - mf)) (by positivity) (by positivity)
        _ = C ^ (2 * mf + (mt - mf)) := by rw [← pow_mul, ← pow_add]
        _ = C ^ ℓ := by congr 1; omega
    have hsum_walks :
        (∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
          (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
            if ∀ e : E, Even (Finset.univ.filter fun j : Fin ℓ ↦
                clause (walkVertex next u₀ a j.castSucc) (a j) = e).card then 1 else 0) ≤
        ∑ τ ∈ goodProfs, ∑ a : Fin ℓ → A with prof a = τ,
          ∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (s := Finset.univ.filter _)
        (t := (Finset.univ : Finset (Fin ℓ → Bool))) (fun _ _ ↦ Finset.mem_univ _)]
      rw [← Finset.sum_subset (Finset.subset_univ goodProfs)]
      · refine Finset.sum_le_sum fun τ _ ↦ ?_
        refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩)
          (fun a _ _ ↦ Finset.prod_nonneg fun j _ ↦ hw _ _))
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]; exact Finset.prod_nonneg fun j _ ↦ hw _ _
      · intro τ _ hτ_not
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hprof_eq : prof a = τ := (Finset.mem_filter.mp ha).2
        have hnot_even : ¬ ∀ e : E, Even (Finset.univ.filter fun j : Fin ℓ ↦
            clause (walkVertex next u₀ a j.castSucc) (a j) = e).card := fun heven ↦
          hτ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hprof_eq ▸ hprof_count a heven⟩)
        simp [hnot_even]
    refine hsum_walks.trans ?_
    calc (∑ τ ∈ goodProfs, ∑ a : Fin ℓ → A with prof a = τ,
            ∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j))
        ≤ ∑ τ ∈ goodProfs, ∏ j : Fin ℓ, (if τ j then ((ℓ : ℝ) / 2) * B_reuse else B_fresh) := by
          refine Finset.sum_le_sum fun τ hτ ↦ ?_
          have hτ_half : (Finset.univ.filter fun j : Fin ℓ ↦ τ j = false).card ≤ ℓ / 2 := by
            have hcnt := (Finset.mem_filter.mp hτ).2
            have hsum_tf := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin ℓ))) (p := fun j : Fin ℓ ↦ τ j = false)
            rw [Finset.card_univ, Fintype.card_fin] at hsum_tf
            simp only [Bool.not_eq_false] at hsum_tf
            omega
          have h := hprefix_bound τ hτ_half ℓ le_rfl (fun i ↦ Fin.elim0 (Nat.sub_self ℓ ▸ i))
            (fun i ↦ Fin.elim0 (Nat.sub_self ℓ ▸ i))
          convert h using 2
          · ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self, zero_add]
            exact ⟨fun h i ↦ by simp [h], fun h ↦ by ext i; simpa [Nat.sub_self] using h i⟩
          · simp
          · simp
      _ ≤ ∑ _τ ∈ goodProfs, C ^ ℓ := Finset.sum_le_sum hprod_le_C
      _ = (goodProfs.card : ℝ) * C ^ ℓ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ ℓ : ℝ) * C ^ ℓ := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hC ℓ)
          have hle : goodProfs.card ≤ Fintype.card (Fin ℓ → Bool) := Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
          exact_mod_cast hle
      _ = (2 * C) ^ ℓ := by rw [mul_pow]
  · cases ℓ with
    | zero =>
      simp only [pow_zero]
      have hcard : (Finset.univ.filter fun a : Fin 0 → A ↦
          walkVertex next u₀ a (Fin.last 0) = u₀).card ≤ 1 :=
        (Finset.card_le_univ _).trans_eq (by simp)
      simpa using (show ((Finset.univ.filter fun a : Fin 0 → A ↦
          walkVertex next u₀ a (Fin.last 0) = u₀).card : ℝ) ≤ 1 by exact_mod_cast hcard)
    | succ ℓ' =>
      have : IsEmpty (Fin (ℓ' + 1) → A) := ⟨fun f ↦ hA_ne ⟨f 0⟩⟩
      rw [Finset.sum_eq_zero (fun x _ ↦ IsEmpty.false x |>.elim)]
      exact pow_nonneg (by positivity) _

/-- Single-clause ($2$-XOR) Rademacher closed-walk expected-trace bound:
$\mathbb{E}[\mathrm{tr}(W^\ell)] \le |V| \cdot (2 C)^\ell$ whenever every vertex has total step
weight $\le B_{\mathrm{fresh}}$, every reused clause has total step weight $\le B_{\mathrm{reuse}}$,
$B_{\mathrm{fresh}} \cdot (\ell B_{\mathrm{reuse}}) \le C^2$, and
$\ell B_{\mathrm{reuse}} \le C$. -/
theorem expected_trace_bound_single {Ω V E A : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] [Finite E] [DecidableEq E] [Fintype A] {P : Measure Ω}
    {b : E → Ω → ℝ} (hIndep : iIndepFun b P)
    (hLaw : ∀ e : E, HasLaw (b e) rademacherMeasure P)
    (next : V → A → V) (w : V → A → ℝ) (clause : V → A → E)
    (hw : ∀ u a, 0 ≤ w u a)
    {B_fresh B_reuse C : ℝ} (hBf : 0 ≤ B_fresh) (hBr : 0 ≤ B_reuse) (hC : 0 ≤ C)
    (hfresh : ∀ u : V, (∑ a : A, w u a) ≤ B_fresh)
    (hreuse : ∀ (u : V) (e₀ : E), (∑ a : A with clause u a = e₀, w u a) ≤ B_reuse)
    {ℓ : ℕ}
    (hpair : B_fresh * ((ℓ : ℝ) * B_reuse) ≤ C ^ 2)
    (hsingle : (ℓ : ℝ) * B_reuse ≤ C) :
    ∫ ω, Matrix.trace (singleStepMatrix next w clause b ω ^ ℓ) ∂P ≤
      (Fintype.card V : ℝ) * (2 * C) ^ ℓ :=
  expected_trace_bound_single_half hIndep hLaw next w clause hw hBf hBr hC hfresh hreuse
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hBr) hBf).trans hpair)
    ((mul_le_mul_of_nonneg_right (by linarith) hBr).trans hsingle)

/-! ### 4. Pair-Clause (Kikuchi) 3-Class Closed-Walk Trace Bound -/

/-- Weighted random matrix whose $(u, v)$ entry sums `w u a * b (c₁ u a) * b (c₂ u a)` over all
steps `a` with `next u a = v`. -/
def pairStepMatrix {Ω V E A : Type*} [Fintype A] [DecidableEq V]
    (next : V → A → V) (w : V → A → ℝ) (c₁ c₂ : V → A → E) (b : E → Ω → ℝ) (ω : Ω) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ a : A with next u a = v, w u a * (b (c₁ u a) ω * b (c₂ u a) ω)

/-- Entry formula for `pairStepMatrix`. -/
lemma pairStepMatrix_apply {Ω V E A : Type*} [Fintype A] [DecidableEq V]
    (next : V → A → V) (w : V → A → ℝ) (c₁ c₂ : V → A → E) (b : E → Ω → ℝ) (ω : Ω) (u v : V) :
    pairStepMatrix next w c₁ c₂ b ω u v =
      ∑ a : A with next u a = v, w u a * (b (c₁ u a) ω * b (c₂ u a) ω) := by
  unfold pairStepMatrix; rfl

private def pairPrevSet {V E A : Type*} [DecidableEq E] (next : V → A → V) (c₁ c₂ : V → A → E)
    (u₀ : V) {ℓ : ℕ} (a : Fin ℓ → A) (j : Fin ℓ) : Finset E :=
  (Finset.univ.filter (· < j)).biUnion fun i ↦
    {c₁ (walkVertex next u₀ a i.castSucc) (a i), c₂ (walkVertex next u₀ a i.castSucc) (a i)}

private def pairStepTy {E : Type*} [DecidableEq E] (S : Finset E) (e₁ e₂ : E) : Fin 3 :=
  if e₁ ∈ S ∧ e₂ ∈ S then 0 else if e₁ ∈ S ∨ e₂ ∈ S then 1 else 2

private def pairProf {V E A : Type*} [DecidableEq E] (next : V → A → V) (c₁ c₂ : V → A → E)
    (u₀ : V) {ℓ : ℕ} (a : Fin ℓ → A) (j : Fin ℓ) : Fin 3 :=
  pairStepTy (pairPrevSet next c₁ c₂ u₀ a j) (c₁ (walkVertex next u₀ a j.castSucc) (a j))
    (c₂ (walkVertex next u₀ a j.castSucc) (a j))

private lemma pair_step_weight_le {V E A : Type*} [DecidableEq E] [Fintype A]
    (w : V → A → ℝ) (c₁ c₂ : V → A → E) (hw : ∀ u a, 0 ≤ w u a)
    {B₂ B₁ B₀ : ℝ} (hB₁ : 0 ≤ B₁) (hB₀ : 0 ≤ B₀)
    (h2 : ∀ u : V, (∑ a : A, w u a) ≤ B₂)
    (h1 : ∀ (u : V) (e₀ : E), (∑ a : A with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a) ≤ B₁)
    (h0 : ∀ (u : V) (e₁ e₂ : E), (∑ a : A with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a) ≤ B₀)
    (u_j : V) (S_prev : Finset E) {ℓ : ℕ} (hS_card : S_prev.card ≤ 2 * ℓ) (t : Fin 3) :
    (∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = t, w u_j b₀) ≤
      (if t = 0 then 4 * (ℓ : ℝ) ^ 2 * B₀ else if t = 1 then 2 * (ℓ : ℝ) * B₁ else B₂) := by
  classical
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by
    match t with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; left; rfl | ⟨2, _⟩ => right; right; rfl
  rcases ht_cases with rfl | rfl | rfl
  · have hsub : (Finset.univ.filter fun b₀ : A ↦ pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = 0) ⊆
        Finset.univ.filter fun b₀ : A ↦ c₁ u_j b₀ ∈ S_prev ∧ c₂ u_j b₀ ∈ S_prev := by
      intro b₀ hb₀
      have hty := (Finset.mem_filter.mp hb₀).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, ?_⟩
      by_contra hnot
      dsimp only [pairStepTy] at hty
      simp only [hnot, ↓reduceIte] at hty
      split_ifs at hty <;> exact absurd hty (by decide)
    have hfib : (∑ b₀ : A with c₁ u_j b₀ ∈ S_prev ∧ c₂ u_j b₀ ∈ S_prev, w u_j b₀) =
        ∑ e₁ ∈ S_prev, ∑ e₂ ∈ S_prev,
          ∑ b₀ : A with c₁ u_j b₀ = e₁ ∧ c₂ u_j b₀ = e₂, w u_j b₀ := by
      let F := Finset.univ.filter fun b₀ : A ↦ c₁ u_j b₀ ∈ S_prev ∧ c₂ u_j b₀ ∈ S_prev
      rw [← Finset.sum_product']
      symm
      calc (∑ p ∈ S_prev ×ˢ S_prev, ∑ b₀ : A with c₁ u_j b₀ = p.1 ∧ c₂ u_j b₀ = p.2, w u_j b₀)
          = ∑ p ∈ S_prev ×ˢ S_prev,
              ∑ b₀ ∈ F.filter (fun b₀ ↦ (c₁ u_j b₀, c₂ u_j b₀) = p), w u_j b₀ := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            congr 1; ext b₀
            have hpm := Finset.mem_product.mp hp
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ ⟨⟨h.1.symm ▸ hpm.1, h.2.symm ▸ hpm.2⟩, Prod.ext h.1 h.2⟩,
              fun h ↦ ⟨congrArg Prod.fst h.2, congrArg Prod.snd h.2⟩⟩
        _ = ∑ b₀ ∈ F, w u_j b₀ :=
            Finset.sum_fiberwise_of_maps_to
              (fun b₀ hb₀ ↦ Finset.mem_product.mpr (Finset.mem_filter.mp hb₀).2) _
    calc (∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = 0, w u_j b₀)
        ≤ ∑ b₀ : A with c₁ u_j b₀ ∈ S_prev ∧ c₂ u_j b₀ ∈ S_prev, w u_j b₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b₀ _ _ ↦ hw u_j b₀
      _ = ∑ e₁ ∈ S_prev, ∑ e₂ ∈ S_prev, ∑ b₀ : A with c₁ u_j b₀ = e₁ ∧ c₂ u_j b₀ = e₂, w u_j b₀ :=
          hfib
      _ ≤ ∑ _e₁ ∈ S_prev, ∑ _e₂ ∈ S_prev, B₀ :=
          Finset.sum_le_sum fun e₁ _ ↦ Finset.sum_le_sum fun e₂ _ ↦ h0 u_j e₁ e₂
      _ = (S_prev.card : ℝ) ^ 2 * B₀ := by simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
      _ ≤ (2 * (ℓ : ℝ)) ^ 2 * B₀ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hS_card) 2) hB₀
      _ = _ := by simp only [↓reduceIte]; ring
  · have hpt : ∀ b₀ ∈ Finset.univ.filter (fun b₀ : A ↦
          pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = 1),
        w u_j b₀ ≤ ∑ e₀ ∈ S_prev, if c₁ u_j b₀ = e₀ ∨ c₂ u_j b₀ = e₀ then w u_j b₀ else 0 := by
      intro b₀ hb₀
      have hty := (Finset.mem_filter.mp hb₀).2
      have hor : c₁ u_j b₀ ∈ S_prev ∨ c₂ u_j b₀ ∈ S_prev := by
        by_contra hnot; push Not at hnot; dsimp only [pairStepTy] at hty
        simp [hnot.1, hnot.2] at hty
      have hnn : ∀ e₀ ∈ S_prev,
          0 ≤ if c₁ u_j b₀ = e₀ ∨ c₂ u_j b₀ = e₀ then w u_j b₀ else 0 := fun _ _ ↦ by
        split_ifs <;> [exact hw u_j b₀; rfl]
      rcases hor with h1m | h2m
      · exact le_trans (by simp) (Finset.single_le_sum hnn h1m)
      · exact le_trans (by simp) (Finset.single_le_sum hnn h2m)
    calc (∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = 1, w u_j b₀)
        ≤ ∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = 1,
            ∑ e₀ ∈ S_prev, if c₁ u_j b₀ = e₀ ∨ c₂ u_j b₀ = e₀ then w u_j b₀ else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ e₀ ∈ S_prev, ∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = 1,
            if c₁ u_j b₀ = e₀ ∨ c₂ u_j b₀ = e₀ then w u_j b₀ else 0 := Finset.sum_comm
      _ ≤ ∑ e₀ ∈ S_prev, ∑ b₀ : A,
            if c₁ u_j b₀ = e₀ ∨ c₂ u_j b₀ = e₀ then w u_j b₀ else 0 :=
          Finset.sum_le_sum fun e₀ _ ↦
            Finset.sum_le_univ_sum_of_nonneg fun b₀ ↦ by split_ifs <;> [exact hw u_j b₀; rfl]
      _ = ∑ e₀ ∈ S_prev, ∑ b₀ : A with c₁ u_j b₀ = e₀ ∨ c₂ u_j b₀ = e₀, w u_j b₀ :=
          Finset.sum_congr rfl fun e₀ _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ ∑ _e₀ ∈ S_prev, B₁ := Finset.sum_le_sum fun e₀ _ ↦ h1 u_j e₀
      _ = (S_prev.card : ℝ) * B₁ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (ℓ : ℝ)) * B₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) hB₁
      _ = _ := by simp
  · simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
    exact (Finset.sum_le_univ_sum_of_nonneg fun b₀ ↦ hw u_j b₀).trans (h2 u_j)

private lemma pair_prefix_bound {V E A : Type*} [DecidableEq E] [Fintype A]
    (next : V → A → V) (w : V → A → ℝ) (c₁ c₂ : V → A → E) (u₀ : V)
    (hw : ∀ u a, 0 ≤ w u a) {B₂ B₁ B₀ : ℝ} (hB₂ : 0 ≤ B₂) (hB₁ : 0 ≤ B₁) (hB₀ : 0 ≤ B₀)
    (h2 : ∀ u : V, (∑ a : A, w u a) ≤ B₂)
    (h1 : ∀ (u : V) (e₀ : E), (∑ a : A with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a) ≤ B₁)
    (h0 : ∀ (u : V) (e₁ e₂ : E), (∑ a : A with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a) ≤ B₀)
    {ℓ : ℕ} (τ : Fin ℓ → Fin 3) (k : ℕ) (hk : k ≤ ℓ) (a₀ : Fin (ℓ - k) → A) :
    let wStep : Fin 3 → ℝ := fun t ↦
      if t = 0 then 4 * (ℓ : ℝ) ^ 2 * B₀ else if t = 1 then 2 * (ℓ : ℝ) * B₁ else B₂
    (∑ a₁ : Fin k → A with
        ∀ i : Fin k,
          let j : Fin ℓ := ⟨ℓ - k + i.1, by omega⟩
          let full : Fin ℓ → A := fun r ↦
            if hr : r.1 < ℓ - k then a₀ ⟨r.1, hr⟩ else a₁ ⟨r.1 - (ℓ - k), by omega⟩
          pairProf next c₁ c₂ u₀ full j = τ j,
      ∏ i : Fin k,
        let j : Fin ℓ := ⟨ℓ - k + i.1, by omega⟩
        let full : Fin ℓ → A := fun r ↦
          if hr : r.1 < ℓ - k then a₀ ⟨r.1, hr⟩ else a₁ ⟨r.1 - (ℓ - k), by omega⟩
        w (walkVertex next u₀ full j.castSucc) (full j)) ≤
    ∏ i : Fin k, wStep (τ ⟨ℓ - k + i.1, by omega⟩) := by
  classical
  dsimp only
  let wStep : Fin 3 → ℝ := fun t ↦
    if t = 0 then 4 * (ℓ : ℝ) ^ 2 * B₀ else if t = 1 then 2 * (ℓ : ℝ) * B₁ else B₂
  have hwStep_nn : ∀ t : Fin 3, 0 ≤ wStep t := fun t ↦ by
    dsimp only [wStep]; split_ifs <;> positivity
  induction k with
  | zero => simp
  | succ k ih =>
    let j₀ : Fin ℓ := ⟨ℓ - (k + 1), by omega⟩
    by_cases hA_ne : Nonempty A
    · obtain ⟨a_def⟩ := hA_ne
      let full0 : Fin ℓ → A := fun r ↦
        if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩ else a_def
      let u_j : V := walkVertex next u₀ full0 j₀.castSucc
      let S_prev : Finset E := pairPrevSet next c₁ c₂ u₀ full0 j₀
      have hS_card : S_prev.card ≤ 2 * ℓ := by
        calc S_prev.card
            ≤ ∑ _i ∈ Finset.univ.filter (· < j₀), 2 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two)
          _ ≤ ℓ * 2 := by
              simpa [Finset.sum_const, smul_eq_mul] using
                Nat.mul_le_mul_right 2 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin ℓ))
          _ = 2 * ℓ := mul_comm ℓ 2
      let extA : A → Fin (ℓ - k) → A := fun b₀ r ↦
        if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩ else b₀
      let econs : (Fin (k + 1) → A) ≃ A × (Fin k → A) :=
        { toFun := fun a₁ ↦ (a₁ 0, fun i ↦ a₁ i.succ)
          invFun := fun p ↦ Fin.cons (α := fun _ ↦ A) p.1 p.2
          left_inv := fun a₁ ↦ by ext i; cases i using Fin.cases <;> simp
          right_inv := fun p ↦ by ext <;> simp }
      let fFull : A → (Fin k → A) → (Fin ℓ → A) := fun b₀ a_tail r ↦
        if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
        else (Fin.cons (α := fun _ ↦ A) b₀ a_tail)
          (⟨r.1 - (ℓ - (k + 1)), by have := r.isLt; omega⟩ : Fin (k + 1))
      have hfFull_prefix : ∀ b₀ a_tail (r : Fin ℓ), r.1 < ℓ - (k + 1) →
          fFull b₀ a_tail r = full0 r := fun b₀ a_tail r hr ↦ by simp [fFull, full0, hr]
      have hfFull_u : ∀ b₀ a_tail,
          walkVertex next u₀ (fFull b₀ a_tail) j₀.castSucc = u_j := fun b₀ a_tail ↦
        walkVertex_eq_of_lt next u₀ (fFull b₀ a_tail) full0 (ℓ - (k + 1)) (by omega)
          (hfFull_prefix b₀ a_tail)
      have hfFull_prev : ∀ b₀ a_tail,
          pairPrevSet next c₁ c₂ u₀ (fFull b₀ a_tail) j₀ = S_prev := fun b₀ a_tail ↦ by
        refine Finset.biUnion_congr rfl fun i hi ↦ ?_
        have hlt : i.1 < ℓ - (k + 1) := (Finset.mem_filter.mp hi).2
        rw [hfFull_prefix b₀ a_tail i hlt, show i.castSucc = ⟨i.1, by omega⟩ from rfl,
          walkVertex_eq_of_lt next u₀ (fFull b₀ a_tail) full0 i.1 (by omega)
            (fun r hr ↦ hfFull_prefix b₀ a_tail r (hr.trans hlt))]
      have hfFull_j0 : ∀ b₀ a_tail, fFull b₀ a_tail j₀ = b₀ := fun b₀ a_tail ↦ by
        simp [fFull, j₀]
      have hfFull_ext : ∀ b₀ a_tail (r : Fin ℓ),
          fFull b₀ a_tail r =
            if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
            else a_tail ⟨r.1 - (ℓ - k), by omega⟩ := fun b₀ a_tail r ↦ by
        by_cases h1 : r.1 < ℓ - (k + 1)
        · simp [fFull, extA, h1, show r.1 < ℓ - k by omega]
        · by_cases h2 : r.1 < ℓ - k
          · simp [fFull, extA, h1, h2, show r.1 - (ℓ - (k + 1)) = 0 by omega]
          · have heq : r.1 - (ℓ - (k + 1)) = (r.1 - (ℓ - k)) + 1 := by omega
            simp only [fFull, h1, h2, ↓reduceDIte, heq]
            exact Fin.cons_succ (α := fun _ ↦ A) b₀ a_tail ⟨r.1 - (ℓ - k), by have := r.isLt; omega⟩
      have hreindex :
          (∑ a₁ : Fin (k + 1) → A with
              ∀ i : Fin (k + 1),
                let j : Fin ℓ := ⟨ℓ - (k + 1) + i.1, by omega⟩
                let full : Fin ℓ → A := fun r ↦
                  if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
                  else a₁ ⟨r.1 - (ℓ - (k + 1)), by omega⟩
                pairProf next c₁ c₂ u₀ full j = τ j,
            ∏ i : Fin (k + 1),
              let j : Fin ℓ := ⟨ℓ - (k + 1) + i.1, by omega⟩
              let full : Fin ℓ → A := fun r ↦
                if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
                else a₁ ⟨r.1 - (ℓ - (k + 1)), by omega⟩
              w (walkVertex next u₀ full j.castSucc) (full j)) =
          ∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = τ j₀,
            w u_j b₀ *
              ∑ a_tail : Fin k → A with
                  ∀ i : Fin k,
                    let j : Fin ℓ := ⟨ℓ - k + i.1, by omega⟩
                    let full : Fin ℓ → A := fun r ↦
                      if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                      else a_tail ⟨r.1 - (ℓ - k), by omega⟩
                    pairProf next c₁ c₂ u₀ full j = τ j,
                ∏ i : Fin k,
                  let j : Fin ℓ := ⟨ℓ - k + i.1, by omega⟩
                  let full : Fin ℓ → A := fun r ↦
                    if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                    else a_tail ⟨r.1 - (ℓ - k), by omega⟩
                  w (walkVertex next u₀ full j.castSucc) (full j) := by
        simp only [Finset.sum_filter]
        rw [← econs.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
        have hcond_eq : ∀ a_tail : Fin k → A,
            (∀ i : Fin (k + 1),
              pairProf next c₁ c₂ u₀ (fFull b₀ a_tail) ⟨ℓ - (k + 1) + i.1, by omega⟩ =
                τ ⟨ℓ - (k + 1) + i.1, by omega⟩) ↔
            (pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = τ j₀ ∧
              ∀ i : Fin k,
                pairProf next c₁ c₂ u₀ (fun r : Fin ℓ ↦ if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                  else a_tail ⟨r.1 - (ℓ - k), by have := r.isLt; omega⟩) ⟨ℓ - k + i.1, by omega⟩ =
                  τ ⟨ℓ - k + i.1, by omega⟩) := fun a_tail ↦ by
          rw [Fin.forall_fin_succ]
          refine and_congr ?_ (forall_congr' fun i ↦ ?_)
          · simp only [pairProf, hfFull_u, hfFull_prev, hfFull_j0, j₀, Fin.val_zero, add_zero]
          · rw [funext (hfFull_ext b₀ a_tail),
              show (⟨ℓ - (k + 1) + i.succ.1, by omega⟩ : Fin ℓ) = ⟨ℓ - k + i.1, by omega⟩ from
                Fin.ext (by simp; omega)]
        by_cases h1t : pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = τ j₀
        · simp only [h1t, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a_tail _ ↦ ?_
          have hfeq : (fun r : Fin ℓ ↦ if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
              else econs.symm (b₀, a_tail) ⟨r.1 - (ℓ - (k + 1)), by omega⟩) =
              fFull b₀ a_tail := rfl
          by_cases h2t : ∀ i : Fin k,
              pairProf next c₁ c₂ u₀ (fun r : Fin ℓ ↦ if hr : r.1 < ℓ - k then extA b₀ ⟨r.1, hr⟩
                else a_tail ⟨r.1 - (ℓ - k), by have := r.isLt; omega⟩) ⟨ℓ - k + i.1, by omega⟩ =
                τ ⟨ℓ - k + i.1, by omega⟩
          · simp only [hfeq, (hcond_eq a_tail).mpr ⟨h1t, h2t⟩, h2t, implies_true, ↓reduceIte]
            rw [Fin.prod_univ_succ]; congr 1
            · simp only [show (⟨ℓ - (k + 1) + (0 : Fin (k + 1)).1, by omega⟩ : Fin ℓ) = j₀ from
                Fin.ext (by simp [j₀]), hfFull_u, show ¬ ℓ - (k + 1) + (0 : Fin (k + 1)).1 <
                ℓ - (k + 1) by simp, ↓reduceDIte, econs, Equiv.coe_fn_symm_mk,
                show (⟨ℓ - (k + 1) + (0 : Fin (k + 1)).1 - (ℓ - (k + 1)), by omega⟩ :
                  Fin (k + 1)) = 0 from Fin.ext (by simp), Fin.cons_zero]
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp only [funext (hfFull_ext b₀ a_tail),
                show (⟨ℓ - (k + 1) + i.succ.1, by omega⟩ : Fin ℓ) = ⟨ℓ - k + i.1, by omega⟩ from
                  Fin.ext (by simp; omega),
                show ¬ ℓ - (k + 1) + i.succ.1 < ℓ - (k + 1) by omega,
                show ¬ ℓ - k + i.1 < ℓ - k by omega, ↓reduceDIte, econs, Equiv.coe_fn_symm_mk,
                show (⟨ℓ - (k + 1) + i.succ.1 - (ℓ - (k + 1)), by omega⟩ : Fin (k + 1)) =
                  i.succ from Fin.ext (by simp),
                show (⟨ℓ - k + i.1 - (ℓ - k), by omega⟩ : Fin k) = i from
                  Fin.ext (Nat.add_sub_cancel_left (ℓ - k) i.1), Fin.cons_succ]
          · simp only [hfeq, h2t, show ¬ ∀ i : Fin (k + 1), pairProf next c₁ c₂ u₀
              (fFull b₀ a_tail) ⟨ℓ - (k + 1) + i.1, by omega⟩ = τ ⟨ℓ - (k + 1) + i.1, by omega⟩
              from fun h ↦ h2t ((hcond_eq a_tail).mp h).2, ↓reduceIte, mul_zero]
        · simp only [h1t, ↓reduceIte]
          refine Finset.sum_eq_zero fun a_tail _ ↦ ?_
          simp only [show (fun r : Fin ℓ ↦ if hr : r.1 < ℓ - (k + 1) then a₀ ⟨r.1, hr⟩
              else econs.symm (b₀, a_tail) ⟨r.1 - (ℓ - (k + 1)), by omega⟩) =
              fFull b₀ a_tail from rfl,
            show ¬ ∀ i : Fin (k + 1), pairProf next c₁ c₂ u₀ (fFull b₀ a_tail)
              ⟨ℓ - (k + 1) + i.1, by omega⟩ = τ ⟨ℓ - (k + 1) + i.1, by omega⟩ from
              fun h ↦ h1t ((hcond_eq a_tail).mp h).1, ↓reduceIte]
      rw [hreindex]
      have hstep_le :
          (∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = τ j₀, w u_j b₀) ≤
            wStep (τ j₀) :=
        pair_step_weight_le w c₁ c₂ hw hB₁ hB₀ h2 h1 h0 u_j S_prev hS_card (τ j₀)
      calc (∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = τ j₀, w u_j b₀ * _)
          ≤ ∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = τ j₀,
              w u_j b₀ * ∏ i : Fin k, wStep (τ ⟨ℓ - k + i.1, by omega⟩) :=
            Finset.sum_le_sum fun b₀ _ ↦
              mul_le_mul_of_nonneg_left (ih (by omega) (extA b₀)) (hw u_j b₀)
        _ = (∑ b₀ : A with pairStepTy S_prev (c₁ u_j b₀) (c₂ u_j b₀) = τ j₀, w u_j b₀) *
              ∏ i : Fin k, wStep (τ ⟨ℓ - k + i.1, by omega⟩) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ wStep (τ j₀) * ∏ i : Fin k, wStep (τ ⟨ℓ - k + i.1, by omega⟩) :=
            mul_le_mul_of_nonneg_right hstep_le (Finset.prod_nonneg fun i _ ↦ hwStep_nn _)
        _ = ∏ i : Fin (k + 1), wStep (τ ⟨ℓ - (k + 1) + i.1, by omega⟩) := by
            rw [Fin.prod_univ_succ]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hidx : (⟨ℓ - (k + 1) + i.succ.1, by omega⟩ : Fin ℓ) =
                ⟨ℓ - k + i.1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hidx]
    · have : IsEmpty (Fin (k + 1) → A) := ⟨fun f ↦ hA_ne ⟨f 0⟩⟩
      rw [Finset.sum_eq_zero (fun x _ ↦ IsEmpty.false x |>.elim)]
      exact Finset.prod_nonneg fun i _ ↦ hwStep_nn _

/-- Pair-clause (Kikuchi) Rademacher 3-class closed-walk expected-trace bound:
$\mathbb{E}[\mathrm{tr}(W^\ell)] \le |V| \cdot (3 C)^\ell$ whenever every active step satisfies
`c₁ u a ≠ c₂ u a`, total step weight is $\le B_2$, single-clause-pinned step weight is $\le B_1$,
double-clause-pinned step weight is $\le B_0$, $B_2 \cdot (4 \ell^2 B_0) \le C^2$,
$2 \ell B_1 \le C$, and $4 \ell^2 B_0 \le C$. -/
theorem expected_trace_bound_pair {Ω V E A : Type*} [MeasurableSpace Ω] [Fintype V]
    [DecidableEq V] [Finite E] [DecidableEq E] [Fintype A] {P : Measure Ω}
    {b : E → Ω → ℝ} (hIndep : iIndepFun b P)
    (hLaw : ∀ e : E, HasLaw (b e) rademacherMeasure P)
    (next : V → A → V) (w : V → A → ℝ) (c₁ c₂ : V → A → E)
    (hw : ∀ u a, 0 ≤ w u a)
    (hne : ∀ u a, w u a ≠ 0 → c₁ u a ≠ c₂ u a)
    {B₂ B₁ B₀ C : ℝ} (hB₂ : 0 ≤ B₂) (hB₁ : 0 ≤ B₁) (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C)
    (h2 : ∀ u : V, (∑ a : A, w u a) ≤ B₂)
    (h1 : ∀ (u : V) (e₀ : E), (∑ a : A with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a) ≤ B₁)
    (h0 : ∀ (u : V) (e₁ e₂ : E), (∑ a : A with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a) ≤ B₀)
    {ℓ : ℕ}
    (hpair : B₂ * (4 * (ℓ : ℝ) ^ 2 * B₀) ≤ C ^ 2)
    (hmid : 2 * (ℓ : ℝ) * B₁ ≤ C)
    (hzero : 4 * (ℓ : ℝ) ^ 2 * B₀ ≤ C) :
    ∫ ω, Matrix.trace (pairStepMatrix next w c₁ c₂ b ω ^ ℓ) ∂P ≤
      (Fintype.card V : ℝ) * (3 * C) ^ ℓ := by
  classical
  let : Fintype E := Fintype.ofFinite E
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have htr_eq : ∀ ω : Ω,
      Matrix.trace (pairStepMatrix next w c₁ c₂ b ω ^ ℓ) =
        ∑ u₀ : V, ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
          (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
            ∏ p : Fin ℓ × Fin 2,
              b (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
                 else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) ω := fun ω ↦ by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    change ((pairStepMatrix next w c₁ c₂ b ω) ^ ℓ) u₀ u₀ = _
    rw [pairStepMatrix, matrix_pow_apply_eq_sum_walks]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Fin.prod_univ_two]
  simp_rw [htr_eq]
  have hint_term : ∀ (u₀ : V) (a : Fin ℓ → A),
      Integrable (fun ω ↦
        (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
          ∏ p : Fin ℓ × Fin 2,
            b (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
               else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) ω) P := fun u₀ a ↦ by
    have hmeas : AEMeasurable (fun ω ↦ ∏ p : Fin ℓ × Fin 2,
        b (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
           else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) ω) P := by
      have hprod := Finset.aemeasurable_prod (Finset.univ : Finset (Fin ℓ × Fin 2)) fun p _ ↦
        (hLaw (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
               else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1))).aemeasurable
      convert hprod using 1; ext ω; simp
    have hbdd : ∀ᵐ ω ∂P, ‖∏ p : Fin ℓ × Fin 2,
        b (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
           else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) ω‖ ≤ (1 : ℝ) := by
      filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset E)).mpr fun e _ ↦
        ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hLaw e).map_eq] with ω hω
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact le_of_eq (Finset.prod_eq_one fun p _ ↦ by
        rcases hω _ (Finset.mem_univ _) with h | h <;> rw [h] <;> norm_num)
    exact (Integrable.of_bound hmeas.aestronglyMeasurable 1 hbdd).const_mul _
  rw [integral_finsetSum _ fun u₀ _ ↦ integrable_finsetSum _ fun a _ ↦ hint_term u₀ a]
  have hsum_int : ∀ u₀ : V,
      (∫ ω, ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
          (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
            ∏ p : Fin ℓ × Fin 2,
              b (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
                 else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) ω ∂P) =
      ∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
        (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
          if ∀ e : E, Even (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦
              (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
               else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) = e).card
          then 1 else 0 := fun u₀ ↦ by
    rw [integral_finsetSum _ fun a _ ↦ hint_term u₀ a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul, integral_prod_rademacher_eq_ite hIndep hLaw]
  simp_rw [hsum_int]
  suffices hper_u : ∀ u₀ : V,
      (∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
        (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
          if ∀ e : E, Even (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦
              (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
               else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) = e).card
          then 1 else 0) ≤
        (3 * C) ^ ℓ by
    calc (∑ u₀ : V, _)
        ≤ ∑ _u₀ : V, (3 * C) ^ ℓ := Finset.sum_le_sum fun u₀ _ ↦ hper_u u₀
      _ = (Fintype.card V : ℝ) * (3 * C) ^ ℓ := by simp [Finset.sum_const, nsmul_eq_mul]
  intro u₀
  let prevSet : (Fin ℓ → A) → Fin ℓ → Finset E := pairPrevSet next c₁ c₂ u₀
  let stepTy : Finset E → E → E → Fin 3 := pairStepTy
  let prof : (Fin ℓ → A) → (Fin ℓ → Fin 3) := pairProf next c₁ c₂ u₀
  -- For any active even-multiplicity walk `a`, `m_2 ≤ m_0`!
  have hprof_count : ∀ a : Fin ℓ → A,
      (∀ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j) ≠ 0) →
      (∀ e : E, Even (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦
          (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
           else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) = e).card) →
      (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 2).card ≤
        (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 0).card := fun a hact heven ↦ by
    let cl : Fin ℓ × Fin 2 → E := fun p ↦
      if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
      else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)
    let U : Finset E := Finset.univ.image cl
    have hdistinct : ∀ j : Fin ℓ, cl (j, 0) ≠ cl (j, 1) := fun j ↦ by
      simpa [cl] using hne (walkVertex next u₀ a j.castSucc) (a j) (hact j)
    -- Every `j` with `prof a j = 2` contributes 2 distinct fresh elements to `U`, and every `j`
    -- with `prof a j = 1` contributes 1 fresh element to `U` (disjoint across all steps!).
    let newAt : Fin ℓ → Finset E := fun j ↦
      ({cl (j, 0), cl (j, 1)} : Finset E) \ prevSet a j
    have hnew_card : ∀ j : Fin ℓ,
        (newAt j).card = if prof a j = 2 then 2 else if prof a j = 1 then 1 else 0 := fun j ↦ by
      have hne_j := hdistinct j
      have h1 : cl (j, 0) = c₁ (walkVertex next u₀ a j.castSucc) (a j) := by simp [cl]
      have h2 : cl (j, 1) = c₂ (walkVertex next u₀ a j.castSucc) (a j) := by simp [cl]
      change ({cl (j, 0), cl (j, 1)} \ prevSet a j).card =
        if pairStepTy (prevSet a j) (c₁ (walkVertex next u₀ a j.castSucc) (a j))
            (c₂ (walkVertex next u₀ a j.castSucc) (a j)) = 2 then 2
        else if pairStepTy (prevSet a j) (c₁ (walkVertex next u₀ a j.castSucc) (a j))
            (c₂ (walkVertex next u₀ a j.castSucc) (a j)) = 1 then 1 else 0
      dsimp only [pairStepTy]
      simp only [← h1, ← h2]
      by_cases ha0 : cl (j, 0) ∈ prevSet a j <;> by_cases ha1 : cl (j, 1) ∈ prevSet a j
      · simp [ha0, ha1, Finset.sdiff_eq_empty_iff_subset, Finset.insert_subset_iff]
      · simp only [ha0, ha1, and_false, ↓reduceIte]
        rw [show ({cl (j, 0), cl (j, 1)} : Finset E) \ prevSet a j = {cl (j, 1)} from by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl, hn⟩; exacts [(hn ha0).elim, rfl],
            by rintro rfl; exact ⟨Or.inr rfl, ha1⟩⟩]
        simp
      · simp only [ha0, ha1]
        rw [show ({cl (j, 0), cl (j, 1)} : Finset E) \ prevSet a j = {cl (j, 0)} from by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro ⟨rfl | rfl, hn⟩; exacts [rfl, (hn ha1).elim],
            by rintro rfl; exact ⟨Or.inl rfl, ha0⟩⟩]
        simp
      · simp only [ha0, ha1, and_false, or_false, ↓reduceIte]
        rw [show ({cl (j, 0), cl (j, 1)} : Finset E) \ prevSet a j = {cl (j, 0), cl (j, 1)} from by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, by rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, ha0⟩;
            exact ⟨Or.inr rfl, ha1⟩]⟩, Finset.card_pair hne_j]
    have hnew_disj : (Set.univ : Set (Fin ℓ)).PairwiseDisjoint newAt := fun j₁ _ j₂ _ hne_j ↦ by
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      have h1 := Finset.mem_sdiff.mp he₁
      have h2 := Finset.mem_sdiff.mp he₂
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · apply h2.2
        refine Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hlt⟩, ?_⟩
        simpa [cl] using h1.1
      · apply h1.2
        refine Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hgt⟩, ?_⟩
        simpa [cl] using h2.1
    have hnew_sub : Finset.univ.biUnion newAt ⊆ U := by
      intro e he
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | hmem
      · exact Finset.mem_image_of_mem cl (Finset.mem_univ (j, 0))
      · rw [Finset.mem_singleton.mp hmem]
        exact Finset.mem_image_of_mem cl (Finset.mem_univ (j, 1))
    have hsum_new :
        2 * (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 2).card +
          (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 1).card ≤ U.card := by
      calc 2 * (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 2).card +
            (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 1).card
          = ∑ j : Fin ℓ, (newAt j).card := by
            simp_rw [hnew_card]
            have h1 : ∀ j : Fin ℓ,
                (if prof a j = 2 then (2 : ℕ) else if prof a j = 1 then 1 else 0) =
                (if prof a j = 2 then 2 else 0) + (if prof a j = 1 then 1 else 0) := fun j ↦ by
              have hc : prof a j = 0 ∨ prof a j = 1 ∨ prof a j = 2 := by
                match prof a j with
                | ⟨0, _⟩ => left; rfl
                | ⟨1, _⟩ => right; left; rfl
                | ⟨2, _⟩ => right; right; rfl
              rcases hc with h | h | h <;> simp [h]
            simp_rw [h1, Finset.sum_add_distrib]
            simp [Finset.sum_ite, mul_comm]
        _ = (Finset.univ.biUnion newAt).card :=
            (Finset.card_biUnion fun j₁ _ j₂ _ hne_j ↦ hnew_disj (Set.mem_univ _)
              (Set.mem_univ _) hne_j).symm
        _ ≤ U.card := Finset.card_le_card hnew_sub
    have h2U : 2 * U.card ≤ 2 * ℓ := by
      have hsum_fib : (∑ e ∈ U, (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦ cl p = e).card) =
          2 * ℓ := by
        have h := (Finset.card_eq_sum_card_fiberwise (f := cl)
          (s := (Finset.univ : Finset (Fin ℓ × Fin 2))) (t := U)
          (fun p _ ↦ Finset.mem_image_of_mem cl (Finset.mem_univ p))).symm
        simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using h
      have hge2 : ∀ e ∈ U, 2 ≤ (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦ cl p = e).card :=
        fun e he ↦ by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
          have hpos : 0 < (Finset.univ.filter fun q : Fin ℓ × Fin 2 ↦ cl q = cl p).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
          obtain ⟨m, hm⟩ := heven (cl p)
          dsimp only [cl] at hm hpos ⊢
          omega
      calc 2 * U.card = ∑ _e ∈ U, 2 := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ e ∈ U, (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦ cl p = e).card :=
            Finset.sum_le_sum hge2
        _ = 2 * ℓ := hsum_fib
    have hsum_012 : (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 0).card +
        (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 1).card +
        (Finset.univ.filter fun j : Fin ℓ ↦ prof a j = 2).card = ℓ := by
      have h := Finset.card_eq_sum_card_fiberwise (f := prof a)
        (s := (Finset.univ : Finset (Fin ℓ))) (t := (Finset.univ : Finset (Fin 3)))
        (fun j _ ↦ Finset.mem_univ (prof a j))
      rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
      omega
    omega
  let goodProfs : Finset (Fin ℓ → Fin 3) := Finset.univ.filter fun τ ↦
    (Finset.univ.filter fun j : Fin ℓ ↦ τ j = 2).card ≤
      (Finset.univ.filter fun j : Fin ℓ ↦ τ j = 0).card
  let wStep : Fin 3 → ℝ := fun t ↦
    if t = 0 then 4 * (ℓ : ℝ) ^ 2 * B₀
    else if t = 1 then 2 * (ℓ : ℝ) * B₁
    else B₂
  have hwStep_nn : ∀ t : Fin 3, 0 ≤ wStep t := fun t ↦ by
    dsimp only [wStep]; split_ifs <;> positivity
  have hprod_le_C : ∀ τ ∈ goodProfs, (∏ j : Fin ℓ, wStep (τ j)) ≤ C ^ ℓ := fun τ hτ ↦ by
    let m0 := (Finset.univ.filter fun j : Fin ℓ ↦ τ j = 0).card
    let m1 := (Finset.univ.filter fun j : Fin ℓ ↦ τ j = 1).card
    let m2 := (Finset.univ.filter fun j : Fin ℓ ↦ τ j = 2).card
    have hcnt : m2 ≤ m0 := (Finset.mem_filter.mp hτ).2
    have hsum_card : m0 + m1 + m2 = ℓ := by
      have h := Finset.card_eq_sum_card_fiberwise (f := τ)
        (s := (Finset.univ : Finset (Fin ℓ))) (t := (Finset.univ : Finset (Fin 3)))
        (fun j _ ↦ Finset.mem_univ (τ j))
      rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
      exact h.symm
    have hprod_eq : (∏ j : Fin ℓ, wStep (τ j)) =
        (4 * (ℓ : ℝ) ^ 2 * B₀) ^ m0 * (2 * (ℓ : ℝ) * B₁) ^ m1 * B₂ ^ m2 := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := τ)
        (s := (Finset.univ : Finset (Fin ℓ))) (t := (Finset.univ : Finset (Fin 3)))
        (fun j _ ↦ Finset.mem_univ (τ j)), Fin.prod_univ_three]
      congr 1
      · congr 1
        · calc (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = 0), wStep (τ j))
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = 0), wStep 0 :=
                Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
            _ = (4 * (ℓ : ℝ) ^ 2 * B₀) ^ m0 := by simp [wStep, m0]
        · calc (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = 1), wStep (τ j))
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = 1), wStep 1 :=
                Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
            _ = (2 * (ℓ : ℝ) * B₁) ^ m1 := by simp [wStep, m1]
      · calc (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = 2), wStep (τ j))
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ τ j = 2), wStep 2 :=
              Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
          _ = B₂ ^ m2 := by simp [wStep, m2]
    rw [hprod_eq, show m0 = m2 + (m0 - m2) by omega, pow_add]
    calc (4 * (ℓ : ℝ) ^ 2 * B₀) ^ m2 * (4 * (ℓ : ℝ) ^ 2 * B₀) ^ (m0 - m2) *
            (2 * (ℓ : ℝ) * B₁) ^ m1 * B₂ ^ m2
        = (B₂ * (4 * (ℓ : ℝ) ^ 2 * B₀)) ^ m2 * (4 * (ℓ : ℝ) ^ 2 * B₀) ^ (m0 - m2) *
            (2 * (ℓ : ℝ) * B₁) ^ m1 := by rw [mul_pow]; ring
      _ ≤ (C ^ 2) ^ m2 * C ^ (m0 - m2) * C ^ m1 :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hpair m2)
              (pow_le_pow_left₀ (by positivity) hzero (m0 - m2)) (by positivity) (by positivity))
            (pow_le_pow_left₀ (by positivity) hmid m1) (by positivity) (by positivity)
      _ = C ^ (2 * m2 + (m0 - m2) + m1) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ = C ^ ℓ := by congr 1; omega
  have hsum_walks :
      (∑ a : Fin ℓ → A with walkVertex next u₀ a (Fin.last ℓ) = u₀,
        (∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j)) *
          if ∀ e : E, Even (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦
              (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
               else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) = e).card
          then 1 else 0) ≤
      ∑ τ ∈ goodProfs, ∑ a : Fin ℓ → A with prof a = τ,
        ∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := prof) (s := Finset.univ.filter _)
      (t := (Finset.univ : Finset (Fin ℓ → Fin 3))) (fun _ _ ↦ Finset.mem_univ _)]
    rw [← Finset.sum_subset (Finset.subset_univ goodProfs)]
    · refine Finset.sum_le_sum fun τ _ ↦ ?_
      refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩)
        (fun a _ _ ↦ Finset.prod_nonneg fun j _ ↦ hw _ _))
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]
        exact Finset.prod_nonneg fun j _ ↦ hw _ _
    · intro τ _ hτ_not
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hprof_eq : prof a = τ := (Finset.mem_filter.mp ha).2
      by_cases hact : ∀ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j) ≠ 0
      · have hnot_even : ¬ ∀ e : E, Even (Finset.univ.filter fun p : Fin ℓ × Fin 2 ↦
            (if p.2 = 0 then c₁ (walkVertex next u₀ a p.1.castSucc) (a p.1)
             else c₂ (walkVertex next u₀ a p.1.castSucc) (a p.1)) = e).card := fun heven ↦
          hτ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hprof_eq ▸ hprof_count a hact heven⟩)
        simp [hnot_even]
      · push Not at hact
        obtain ⟨j, hj⟩ := hact
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
  refine hsum_walks.trans ?_
  calc (∑ τ ∈ goodProfs, ∑ a : Fin ℓ → A with prof a = τ,
          ∏ j : Fin ℓ, w (walkVertex next u₀ a j.castSucc) (a j))
      ≤ ∑ τ ∈ goodProfs, ∏ j : Fin ℓ, wStep (τ j) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        have h := pair_prefix_bound next w c₁ c₂ u₀ hw hB₂ hB₁ hB₀ h2 h1 h0 τ ℓ le_rfl
          (fun i ↦ Fin.elim0 (Nat.sub_self ℓ ▸ i))
        convert h using 2
        · ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_self, zero_add]
          constructor
          · intro ha i; simpa [prof] using congrFun ha i
          · intro ha; funext i; simpa [prof] using ha i
        · simp
        · simp [wStep]
    _ ≤ ∑ _τ ∈ goodProfs, C ^ ℓ := Finset.sum_le_sum hprod_le_C
    _ = (goodProfs.card : ℝ) * C ^ ℓ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 ^ ℓ : ℝ) * C ^ ℓ := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hC ℓ)
        have hle : goodProfs.card ≤ Fintype.card (Fin ℓ → Fin 3) := Finset.card_le_univ _
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
        exact_mod_cast hle
    _ = (3 * C) ^ ℓ := by rw [mul_pow]

end Papers.arxiv_2608_18048
