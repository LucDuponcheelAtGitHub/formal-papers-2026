module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesc Molina, Albert Guillen i Fabregas,
   "Mismatch Capacity under Stochastic Decoding", arXiv:2604.17964 (v1),
   https://arxiv.org/abs/2604.17964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17964.DMCQuantizationLoss

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sublogarithmic Block-Length Scaling (`k_n = o(log n)`) for Constant-Composition DMC Codes

Formalizes the constant-composition scaling result in Section 4.C Observation 1 of Molina and
Guillén i Fàbregas, *Mismatch Capacity under Stochastic Decoding* (`arXiv:2604.17964v1`), showing
that block-padded uniform distributions over empirical type classes of length-`k_n` blocks achieve
every rate strictly below the asymptotic `liminf` of `k_n`-letter LM/GMI/expected mismatched rates
whenever `k_n = o(log n)`.

## Main declarations

- `Papers.arxiv_2604_17964.HasBlockComposition`,
  `Papers.arxiv_2604_17964.IsBlockCCAchievableRate`.
- `Papers.arxiv_2604_17964.isStochAchievableRate_of_cc_o_log_n_lm`.
- `Papers.arxiv_2604_17964.isStochAchievableRate_of_cc_o_log_n_tilted`.
- `Papers.arxiv_2604_17964.isStochAchievableRate_of_cc_o_log_n`.

## Source correspondence

In `TIT_vsub.tex`:
- Section 4.C Observation 1 (`k_n = o(\log n)` constant-composition scaling, line 673):
  `HasBlockComposition`, `IsBlockCCAchievableRate`, `isStochAchievableRate_of_cc_o_log_n_lm`,
  `isStochAchievableRate_of_cc_o_log_n_tilted`, `isStochAchievableRate_of_cc_o_log_n`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_17964

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

/-! ### `k_n = o(log n)` constant-composition achievability -/

section SublogarithmicScaling

variable {X Y : Type*}

private lemma div_mul_le_self_nat (k n : ℕ) : n / k * k ≤ n := by
  nth_rw 2 [← show n / k * k + n % k = n by rw [mul_comm]; exact Nat.div_add_mod n k]
  exact Nat.le_add_right _ _

private lemma self_le_div_mul_add_nat (k n : ℕ) (hk : 1 ≤ k) : n ≤ n / k * k + k := by
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  nlinarith

private lemma tendsto_rpow_neg_atTop_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_quarter_over_limit :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) *
      ((8 * (n : ℝ) ^ (1 / 8 : ℝ) + 2) / (n : ℝ))) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) *
        ((8 * (n : ℝ) ^ (1 / 8 : ℝ) + 2) / (n : ℝ))) =ᶠ[atTop]
      fun n : ℕ ↦ 8 * (n : ℝ) ^ (-(5 / 8 : ℝ)) + 2 * (n : ℝ) ^ (-(3 / 4 : ℝ)) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (n : ℝ) ^ (1 / 4 : ℝ) * ((8 * (n : ℝ) ^ (1 / 8 : ℝ) + 2) / (n : ℝ))
          = 8 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ)) +
            2 * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ)) := by ring
        _ = 8 * (n : ℝ) ^ (-(5 / 8 : ℝ)) + 2 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne',
              ← Real.rpow_sub_one hn_pos.ne']; norm_num
  refine Tendsto.congr' heq.symm ?_
  simpa using
    ((tendsto_const_nhds (x := (8 : ℝ))).mul
      (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 5 / 8))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 3 / 4)))

private lemma tendsto_exp_neg_const_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ) ^ p))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc))

/-- A block-length-`n` codeword `x : Fin n → X` has constant `k`-block composition `ν` (with
padding symbol `x₀` on the `n % k` remainder coordinates) if its remainder coordinates equal `x₀`
and each `k`-block `a : Fin k → X` occurs with frequency `ν a` across the `n / k` blocks. -/
@[nolint defsWithUnderscore]
def HasBlockComposition {X : Type*} (k n : ℕ) (x₀ : X) (ν : PMF (Fin k → X))
    (x : Fin n → X) : Prop :=
  let _ := Classical.decEq X
  let uv := (blockPadEquiv k n X).symm x
  uv.2 = (fun _ : Fin (n % k) ↦ x₀) ∧
    ∀ a : Fin k → X,
      ((Finset.univ.filter fun i : Fin (n / k) ↦ uv.1 i = a).card : ℝ≥0∞) =
        ((n / k : ℕ) : ℝ≥0∞) * ν a

/-- Definitional unfolding of `HasBlockComposition`. -/
theorem hasBlockComposition_def {X : Type*} (k n : ℕ) (x₀ : X) (ν : PMF (Fin k → X))
    (x : Fin n → X) :
    HasBlockComposition k n x₀ ν x =
      (let _ := Classical.decEq X
       let uv := (blockPadEquiv k n X).symm x
       uv.2 = (fun _ : Fin (n % k) ↦ x₀) ∧
         ∀ a : Fin k → X,
           ((Finset.univ.filter fun i : Fin (n / k) ↦ uv.1 i = a).card : ℝ≥0∞) =
             ((n / k : ℕ) : ℝ≥0∞) * ν a) := by rfl

/-- Rate `R ≥ 0` is achievable via `k_n`-block constant-composition random coding over `Q n`:
there exist a padding symbol `x₀`, quantized `k_n`-block compositions `ν n` converging to `Q n` in
total variation (`L¹`), constant-composition type-class codebooks `T n` matching
`HasBlockComposition (k n) n x₀ (ν n)`, codebook sizes `M n > 0` with `R ≤ liminf (1/n) log M n`,
and codes `C n` whose codewords all lie in `T n`, such that both the ensemble-average error
probability under `uniformOnFinset (T n)` and `stochErrorProb (C n)` tend to `0`. -/
@[nolint defsWithUnderscore]
def IsBlockCCAchievableRate {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ → ℕ) (Q : ∀ n : ℕ, PMF (Fin (k n) → X))
    (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (x₀ : X) (ν : ∀ n : ℕ, PMF (Fin (k n) → X))
    (T : ∀ n : ℕ, Finset (Fin n → X)) (hT : ∀ n : ℕ, (T n).Nonempty)
    (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
    (∀ᶠ n in atTop, (T n : Set (Fin n → X)) =
      {x : Fin n → X | HasBlockComposition (k n) n x₀ (ν n) x}) ∧
    Tendsto (fun n ↦ ∑ a : Fin (k n) → X, |(ν n a).toReal - (Q n a).toReal|) atTop (𝓝 0) ∧
    (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
    Tendsto (fun n ↦ ensembleStochErrorProb (hM n) (uniformOnFinset (T n) (hT n))
      (dmcExtend n W) (prodMetric n q)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ m : Fin (M n), (C n).encoder m ∈ T n) ∧
    Tendsto (fun n ↦ stochErrorProb (dmcExtend n W) (prodMetric n q)
      (hM n) (C n).encoder) atTop (𝓝 0)

/-- Definitional unfolding of `IsBlockCCAchievableRate`. -/
theorem isBlockCCAchievableRate_def {X Y : Type*} [Fintype X] (W : DiscreteChannel X Y)
    (q : StochasticMetric X Y) (k : ℕ → ℕ) (Q : ∀ n : ℕ, PMF (Fin (k n) → X))
    (R : ℝ) :
    IsBlockCCAchievableRate W q k Q R =
      (0 ≤ R ∧ ∃ (x₀ : X) (ν : ∀ n : ℕ, PMF (Fin (k n) → X))
        (T : ∀ n : ℕ, Finset (Fin n → X)) (hT : ∀ n : ℕ, (T n).Nonempty)
        (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (C : ∀ n, StochasticCode X n (M n)),
        (∀ᶠ n in atTop, (T n : Set (Fin n → X)) =
          {x : Fin n → X | HasBlockComposition (k n) n x₀ (ν n) x}) ∧
        Tendsto (fun n ↦ ∑ a : Fin (k n) → X, |(ν n a).toReal - (Q n a).toReal|)
          atTop (𝓝 0) ∧
        (R : EReal) ≤ Filter.liminf (fun n ↦ (codeRate n (M n) : EReal)) atTop ∧
        Tendsto (fun n ↦ ensembleStochErrorProb (hM n) (uniformOnFinset (T n) (hT n))
          (dmcExtend n W) (prodMetric n q)) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop, ∀ m : Fin (M n), (C n).encoder m ∈ T n) ∧
        Tendsto (fun n ↦ stochErrorProb (dmcExtend n W) (prodMetric n q)
          (hM n) (C n).encoder) atTop (𝓝 0)) := by rfl

/-- Any rate achievable via `k_n`-block constant-composition random coding is stochastically
achievable. -/
theorem IsBlockCCAchievableRate.isStochAchievableRate {X Y : Type*} [Fintype X]
    {W : DiscreteChannel X Y} {q : StochasticMetric X Y} {k : ℕ → ℕ}
    {Q : ∀ n : ℕ, PMF (Fin (k n) → X)} {R : ℝ} (h : IsBlockCCAchievableRate W q k Q R) :
    IsStochAchievableRate (fun n ↦ dmcExtend n W) (fun n ↦ prodMetric n q) R := by
  rw [isStochAchievableRate_def]
  rcases h with ⟨hR, _, _, _, _, M, hM, C, _, _, hR_lim, _, _, herr⟩
  exact ⟨hR, M, hM, C, hR_lim, herr⟩

private lemma eqRec_fn_injective {m₁ m₂ : ℕ} (h : m₁ = m₂) {A : Type*} :
    Function.Injective (fun b : Fin m₁ → A ↦ h ▸ b) := by
  subst h; exact fun _ _ h ↦ h

private lemma card_filter_eqRec_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) {A : Type*} [DecidableEq A]
    (b : Fin m₁ → A) (a : A) :
    (Finset.univ.filter fun i : Fin m₂ ↦ (h ▸ b) i = a).card =
      (Finset.univ.filter fun i : Fin m₁ ↦ b i = a).card := by
  subst h; rfl

private lemma card_filter_eqRec_classical {m₁ m₂ : ℕ} (h : m₁ = m₂) {A : Type*}
    (b : Fin m₁ → A) (a : A) :
    ((@Finset.filter (Fin m₂) (fun i ↦ (h ▸ b) i = a)
        (Classical.decPred _) Finset.univ).card) =
      ((@Finset.filter (Fin m₁) (fun i ↦ b i = a)
        (Classical.decPred _) Finset.univ).card) := by
  subst h; rfl

private lemma eqRec_symm_eqRec {m₁ m₂ : ℕ} (h : m₁ = m₂) {A : Type*} (u : Fin m₂ → A) :
    (h ▸ (h.symm ▸ u)) = u := by
  subst h; rfl

private lemma reindexBlockPMF_eq_map {m₁ m₂ : ℕ} (h : m₁ = m₂) {A : Type*}
    (P : PMF (Fin m₁ → A)) :
    reindexBlockPMF h P = P.map (fun b ↦ h ▸ b) := by
  subst h
  rw [reindexBlockPMF_def]
  exact (PMF.map_id P).symm

private lemma uniformOnFinset_congr {α : Type*} {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : A = B) : uniformOnFinset A hA = uniformOnFinset B hB := by
  subst hAB; rfl

private lemma uniformOnFinset_map_injective {α β : Type*} [DecidableEq β]
    (A : Finset α) (hA : A.Nonempty) {f : α → β} (hf : Function.Injective f) :
    (uniformOnFinset A hA).map f = uniformOnFinset (A.image f) (hA.image f) := by
  ext y
  rw [PMF.map_apply, uniformOnFinset_apply]
  by_cases hy : y ∈ A.image f
  · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hy
    simp only [hy, ↓reduceIte, Finset.card_image_of_injective A hf]
    rw [tsum_eq_single a₀]
    · let _ := Classical.decEq α
      simp [uniformOnFinset_apply, ha₀]
    · intro a ha
      simp [(hf.ne ha).symm]
  · simp only [hy, ↓reduceIte]
    refine (tsum_congr fun a ↦ ?_).trans tsum_zero
    by_cases ha : a ∈ A
    · have hne : y ≠ f a := fun h ↦ hy (Finset.mem_image.mpr ⟨a, ha, h.symm⟩)
      simp [hne]
    · have hu : uniformOnFinset A hA a = 0 := by
        let _ := Classical.decEq α
        rw [uniformOnFinset_apply]
        simp [ha]
      simp [hu]

private lemma padBlockPMF_reindex_uniformOnFinset {X : Type*} [DecidableEq X] {k n m' : ℕ}
    (hm : m' + 1 = n / k) (x₀ : X)
    (T_of : Finset (Fin (m' + 1) → (Fin k → X))) (hT : T_of.Nonempty) :
    let φ : (Fin (m' + 1) → (Fin k → X)) → (Fin n → X) :=
      fun b ↦ blockPadEquiv k n X (hm ▸ b, fun _ ↦ x₀)
    padBlockPMF k n x₀ (reindexBlockPMF hm (uniformOnFinset T_of hT)) =
      uniformOnFinset (T_of.image φ) (hT.image φ) := by
  classical
  intro φ
  have hφ : Function.Injective φ := fun b₁ b₂ hb ↦ by
    have h1 := (blockPadEquiv k n X).injective hb
    exact eqRec_fn_injective hm (Prod.ext_iff.mp h1).1
  rw [← uniformOnFinset_map_injective T_of hT hφ, reindexBlockPMF_eq_map, padBlockPMF_def]
  ext x
  rw [PMF.map_apply, PMF.map_apply]
  simp only [tsum_prod', PMF.prod_apply]
  calc
    (∑' u : Fin (n / k) → (Fin k → X), ∑' r : Fin (n % k) → X, _)
        = ∑' u : Fin (n / k) → (Fin k → X), ∑' b : Fin (m' + 1) → (Fin k → X),
            (if x = blockPadEquiv k n X (u, fun _ ↦ x₀) then
              (if u = hm ▸ b then uniformOnFinset T_of hT b else 0)
            else 0) := tsum_congr fun u ↦ by
              rw [tsum_eq_single (fun _ : Fin (n % k) ↦ x₀)]
              · simp only [PMF.pure_apply, ↓reduceIte, mul_one, PMF.map_apply]
                by_cases hx : x = blockPadEquiv k n X (u, fun _ ↦ x₀)
                · simp only [hx, ↓reduceIte]
                  exact tsum_congr fun b ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
                · simp [hx]
              · intro r hr; simp [PMF.pure_apply, hr]
    _ = ∑' b : Fin (m' + 1) → (Fin k → X), _ := by
          rw [tsum_comm]
          refine tsum_congr fun b ↦ ?_
          rw [tsum_eq_single (hm ▸ b)]
          · by_cases hx : x = φ b
            · simp [hx, φ]
            · simp [hx, φ]
          · intro u hu; simp [hu]

/-- **Section 4.C Observation 1 (`k_n = o(log n)` LM constant-composition scaling)**:
for any blocklength sequence `k : ℕ → ℕ` with `∀ n, 1 ≤ k n` and `k n / Real.log n → 0`,
any input distributions `Q n : PMF (Fin (k n) → X)`, fixed `s ∈ (0, 1]`, and uniformly normalized
cost functions `a n : (Fin (k n) → X) → ℝ` with `∀ n x, |a n x| ≤ C_a * k n`, every rate
`0 ≤ R < liminf_{n → ∞} lmRate W q (k n) (Q n) s (a n)` is achievable via `o(log n)`
block-padded constant-composition random coding. -/
theorem isStochAchievableRate_of_cc_o_log_n_lm [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hk_o : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0))
    (Q : ∀ n : ℕ, PMF (Fin (k n) → X)) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (a : ∀ n : ℕ, (Fin (k n) → X) → ℝ)
    (ha_bdd : ∃ C_a : ℝ, ∀ n x, |a n x| ≤ C_a * (k n : ℝ))
    {R : ℝ} (hR : 0 ≤ R)
    (hR_lt : R < Filter.liminf (fun n ↦ lmRate W q (k n) (Q n) s (a n)) atTop) :
    IsBlockCCAchievableRate W q k Q R := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  obtain ⟨m_q, M_q, hmq0, hmq1, hMq, hqM, hqm⟩ := exists_metric_envelope W q hq_pos
  obtain ⟨C_a0, ha_bdd0⟩ := ha_bdd
  let C_a : ℝ := max C_a0 0
  have hCa : 0 ≤ C_a := le_max_right _ _
  have ha_fn : ∀ n x, |a n x| ≤ C_a * (k n : ℝ) := fun n x ↦
    (ha_bdd0 n x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  let C₀ : ℝ := Real.log M_q - Real.log m_q + 2 * C_a
  have hC₀ : 0 ≤ C₀ := by
    have hm_le : Real.log m_q ≤ 0 := Real.log_nonpos hmq0.le hmq1
    have hM_ge : 0 ≤ Real.log M_q := Real.log_nonneg hMq
    dsimp only [C₀]; linarith
  let μ_n : ℕ → ℝ := fun n ↦ lmRate W q (k n) (Q n) s (a n)
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop μ_n :=
    ⟨-C₀, Eventually.of_forall (f := atTop) fun n ↦
      lmRate_ge_neg_envelope hmq0 hmq1 hMq hCa W q hqM hqm (hk n) (Q n) hs (a n) (ha_fn n)⟩
  set L : ℝ := Filter.liminf μ_n atTop
  have hRL : R < L := hR_lt
  set r₁ : ℝ := (3 * R + L) / 4
  set r₂ : ℝ := (R + L) / 2
  set r₃ : ℝ := (R + 3 * L) / 4
  have hRr1 : R < r₁ := by dsimp [r₁]; linarith
  have hr12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have hr3L : r₃ < L := by dsimp [r₃]; linarith
  let m'_of : ℕ → ℕ := fun n ↦ n / k n - 1
  have hquant : ∀ n : ℕ, ∃ ν ∈ empiricalTypes (Fin (k n) → X) (m'_of n),
      (∀ x : Fin (k n) → X, (pmfOfProbMeasure ν x).toReal ≤
        (1 + (Fintype.card (Fin (k n) → X) : ℝ) ^ 2 / ((m'_of n + 1 : ℕ) : ℝ)) *
          (Q n x).toReal) ∧
      (∑ x : Fin (k n) → X, |(pmfOfProbMeasure ν x).toReal - (Q n x).toReal|) ≤
        2 * (Fintype.card (Fin (k n) → X) : ℝ) / ((m'_of n + 1 : ℕ) : ℝ) := fun n ↦
    exists_empiricalType_quantization (Q n) (m'_of n)
  choose ν_seq hν_mem hν_dom hν_l1 using hquant
  let x₀ : X := Classical.arbitrary X
  let Wseq : ChannelSeq X Y := fun n ↦ dmcExtend n W
  let qseq : MetricSeq X Y := fun n ↦ prodMetric n q
  let T_of : ∀ n : ℕ, Finset (Fin (m'_of n + 1) → (Fin (k n) → X)) := fun n ↦
    (Set.toFinite (typeClass (m'_of n) (ν_seq n))).toFinset
  have hT_eq : ∀ n : ℕ,
      (T_of n : Set (Fin (m'_of n + 1) → (Fin (k n) → X))) = typeClass (m'_of n) (ν_seq n) :=
    fun n ↦ Set.Finite.coe_toFinset _
  have hT_ne : ∀ n : ℕ, (T_of n).Nonempty := fun n ↦
    (Set.Finite.toFinset_nonempty _).mpr (typeClass_nonempty_iff.mpr (hν_mem n))
  let μ_of : ∀ n : ℕ, PMF (Fin (m'_of n + 1) → (Fin (k n) → X)) :=
    fun n ↦ uniformOnFinset (T_of n) (hT_ne n)
  let φ_of : ∀ n : ℕ, 1 ≤ n / k n → (Fin (m'_of n + 1) → (Fin (k n) → X)) → (Fin n → X) :=
    fun n hm b ↦ blockPadEquiv (k n) n X ((Nat.sub_add_cancel hm) ▸ b, fun _ ↦ x₀)
  let T_cc : ∀ n : ℕ, Finset (Fin n → X) := fun n ↦
    if hm : 1 ≤ n / k n then (T_of n).image (φ_of n hm) else {fun _ ↦ x₀}
  have hT_cc_ne : ∀ n : ℕ, (T_cc n).Nonempty := fun n ↦ by
    dsimp only [T_cc]
    split_ifs with hm
    · exact (hT_ne n).image (φ_of n hm)
    · exact Finset.singleton_nonempty _
  let P_seq : InputDistSeq X := fun n ↦ uniformOnFinset (T_cc n) (hT_cc_ne n)
  have hP_seq_eq : ∀ (n : ℕ) (hm : 1 ≤ n / k n),
      P_seq n = padBlockPMF (k n) n x₀ (reindexBlockPMF (Nat.sub_add_cancel hm) (μ_of n)) := by
    intro n hm
    have hT : T_cc n = (T_of n).image (φ_of n hm) := by
      dsimp only [T_cc]; simp only [hm, ↓reduceDIte]
    dsimp only [P_seq]
    rw [uniformOnFinset_congr (hT_cc_ne n) ((hT_ne n).image _) hT]
    exact (padBlockPMF_reindex_uniformOnFinset (Nat.sub_add_cancel hm) x₀ (T_of n)
      (hT_ne n)).symm
  let M : ℕ → ℕ := fun n ↦ Nat.ceil (Real.exp ((n : ℝ) * R))
  have hM : ∀ n, 0 < M n := fun n ↦ Nat.ceil_pos.mpr (Real.exp_pos _)
  set γ : ℝ := (r₁ - R) / 2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hRr1)
  have hC_ex : ∀ n ≥ 1,
      ensembleStochErrorProb (hM n) (P_seq n) (Wseq n) (qseq n) ≤
        probLe (channelJointPMF (P_seq n) (Wseq n)) (normTiltedMismatchDensity qseq P_seq s n)
          (codeRate n (M n) - (n : ℝ)⁻¹ * Real.log s + γ) + Real.exp (-(n : ℝ) * γ) ∧
      ∃ C_n : StochasticCode X n (M n),
        (∀ m : Fin (M n), C_n.encoder m ∈ (P_seq n).support) ∧
        stochErrorProb (Wseq n) (qseq n) (hM n) C_n.encoder ≤
          probLe (channelJointPMF (P_seq n) (Wseq n)) (normTiltedMismatchDensity qseq P_seq s n)
            (codeRate n (M n) - (n : ℝ)⁻¹ * Real.log s + γ) + Real.exp (-(n : ℝ) * γ) :=
    fun n hn ↦ exists_code_feinstein_s_ensemble_seq hn (hM n) P_seq Wseq qseq hs.1 hs.2 hγ
  let C_seq : ∀ n, StochasticCode X n (M n)
    | 0 => ⟨fun _ i ↦ False.elim (Nat.not_lt_zero _ (by omega : i.1 < 0))⟩
    | n + 1 => (hC_ex (n + 1) (Nat.succ_pos n)).2.choose
  have h_main :
      (∀ᶠ n in atTop, (T_cc n : Set (Fin n → X)) =
        {x : Fin n → X | HasBlockComposition (k n) n x₀ (pmfOfProbMeasure (ν_seq n)) x}) ∧
      Tendsto (fun n ↦ ∑ a : Fin (k n) → X,
        |(pmfOfProbMeasure (ν_seq n) a).toReal - (Q n a).toReal|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ensembleStochErrorProb (hM n) (P_seq n)
        (dmcExtend n W) (prodMetric n q)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ stochErrorProb (dmcExtend n W) (prodMetric n q)
        (hM n) (C_seq n).encoder) atTop (𝓝 0) := by
    have hev_k_le_log : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ Real.log (n : ℝ) := by
      have hev := hk_o.eventually (Iic_mem_nhds zero_lt_one)
      refine ((eventually_ge_atTop 2).and hev).mono fun n ⟨hn2, hrat⟩ ↦ ?_
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      simpa using (div_le_iff₀ hlogn).mp hrat
    have hev_k_lt_n : ∀ᶠ n : ℕ in atTop, k n ≤ n :=
      ((eventually_ge_atTop 2).and hev_k_le_log).mono fun n ⟨hn2, hkl⟩ ↦ by
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hle_r : (k n : ℝ) ≤ (n : ℝ) :=
          hkl.trans ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
        exact_mod_cast hle_r
    have hev_m_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (2 * (k n : ℝ)) ≤ ((m'_of n + 1 : ℕ) : ℝ) ∧
        1 ≤ n / k n :=
      ((eventually_ge_atTop 2).and hev_k_lt_n).mono fun n ⟨_, hkn⟩ ↦ by
        have hm1 : 1 ≤ n / k n := Nat.div_pos hkn (hk n)
        have hm_eq : m'_of n + 1 = n / k n := Nat.sub_add_cancel hm1
        have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (hk n)
        have hdiv : (n : ℝ) < ((n / k n + 1 : ℕ) : ℝ) * (k n : ℝ) := by
          have h1 : n < (n / k n + 1) * k n := by
            have := Nat.div_add_mod n (k n)
            have := Nat.mod_lt n (hk n)
            nlinarith
          exact_mod_cast h1
        have h2 : (n : ℝ) / (k n : ℝ) < ((n / k n : ℕ) : ℝ) + 1 := by
          have hdiv' := (div_lt_iff₀ hk_pos).mpr hdiv
          push_cast at hdiv'
          exact hdiv'
        have hm1_r : (1 : ℝ) ≤ ((n / k n : ℕ) : ℝ) := by exact_mod_cast hm1
        have h3 : (n : ℝ) / (2 * (k n : ℝ)) ≤ ((n / k n : ℕ) : ℝ) := by
          rw [show (n : ℝ) / (2 * (k n : ℝ)) = ((n : ℝ) / (k n : ℝ)) / 2 by ring]
          linarith
        exact ⟨hm_eq ▸ h3, hm1⟩
    have hpow_X : ∀ᶠ n : ℕ in atTop, (Fintype.card X : ℝ) ^ (k n) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      eventually_pow_le_rpow_one_fourth (Fintype.card X) Fintype.card_pos k hk_o
    have hpow_X2 : ∀ᶠ n : ℕ in atTop,
        (Fintype.card X ^ 2 : ℝ) ^ (k n) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hsq_pos : 1 ≤ Fintype.card X ^ 2 := one_le_pow₀ Fintype.card_pos
      simpa [Nat.cast_pow] using
        eventually_pow_le_rpow_one_fourth (Fintype.card X ^ 2) hsq_pos k hk_o
    have hpow_Y : ∀ᶠ n : ℕ in atTop, (Fintype.card Y : ℝ) ^ (k n) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      eventually_pow_le_rpow_one_fourth (Fintype.card Y) Fintype.card_pos k hk_o
    have hk_div_n : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have ht_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun _ ↦ rfl
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (((eventually_ge_atTop 2).and hev_k_le_log).mono fun n ⟨hn2, hkl⟩ ↦ by
          have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          exact div_le_div_of_nonneg_right hkl hpos.le) ht_log
    have hrat_tendsto :
        Tendsto (fun n : ℕ ↦ ((n / k n * k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ n : ℕ in atTop, 1 - (k n : ℝ) / (n : ℝ) ≤
          ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ∧ ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (eventually_ge_atTop 1).mono fun n hn ↦ by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hle1 : ((n / k n * k n : ℕ) : ℝ) ≤ n := by
            exact_mod_cast div_mul_le_self_nat (k n) n
          have hge1 : (n : ℝ) - k n ≤ ((n / k n * k n : ℕ) : ℝ) := by
            have hnat : (n : ℝ) ≤ ((n / k n * k n : ℕ) : ℝ) + k n := by
              exact_mod_cast self_le_div_mul_add_nat (k n) n (hk n)
            linarith only [hnat]
          refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_one hn_pos).mpr hle1⟩
          calc (1 - (k n : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - k n := by field_simp [hn_pos.ne']
            _ ≤ ((n / k n * k n : ℕ) : ℝ) := hge1
      have hlim : Tendsto (fun n : ℕ ↦ 1 - (k n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hk_div_n
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
        (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
    have hev_rate : ∀ᶠ n : ℕ in atTop,
        codeRate n (M n) - (n : ℝ)⁻¹ * Real.log s + γ ≤ r₁ := by
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Real.log 2 - Real.log s)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
          (Real.log 2 - Real.log s)
      refine ((eventually_ge_atTop 1).and (ht.eventually (Iic_mem_nhds hγ))).mono
        fun n ⟨hn, hlog⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hceil : (M n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
        have hp := Real.exp_pos ((n : ℝ) * R)
        linarith only
          [Nat.ceil_lt_add_one hp.le, Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hR)]
      have hl := Real.log_le_log (Nat.cast_pos.mpr (hM n)) hceil
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
      have hcr : codeRate n (M n) ≤ R + (n : ℝ)⁻¹ * Real.log 2 := by
        rw [codeRate_def]
        refine (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, add_comm]
      dsimp only [γ] at hlog ⊢
      linarith only [hcr, hlog, show (n : ℝ)⁻¹ * (Real.log 2 - Real.log s) =
        (n : ℝ)⁻¹ * Real.log 2 - (n : ℝ)⁻¹ * Real.log s by ring]
    have hev_rat : ∀ᶠ n : ℕ in atTop,
        ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
          |(((n / k n * k n : ℕ) : ℝ) / (n : ℝ) - 1) * r₂| ≤ (r₂ - r₁) / 2 := by
      have h1 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) :=
        hrat_tendsto.eventually (Ioi_mem_nhds (by norm_num))
      have h2 : ∀ᶠ n : ℕ in atTop, ((n / k n * k n : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (eventually_ge_atTop 1).mono fun n hn ↦ (div_le_one (Nat.cast_pos.mpr hn)).mpr
          (by exact_mod_cast div_mul_le_self_nat (k n) n)
      have h3 : ∀ᶠ n : ℕ in atTop,
          |(((n / k n * k n : ℕ) : ℝ) / (n : ℝ) - 1) * r₂| ≤ (r₂ - r₁) / 2 := by
        have hzero : |((1 : ℝ) - 1) * r₂| = 0 := by simp
        have ht0 : Tendsto (fun n : ℕ ↦
            |(((n / k n * k n : ℕ) : ℝ) / (n : ℝ) - 1) * r₂|) atTop (𝓝 0) :=
          hzero ▸ ((hrat_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const r₂).abs
        exact ht0.eventually (Iic_mem_nhds (half_pos (sub_pos.mpr hr12)))
      exact (h1.and h2).and h3 |>.mono fun n ⟨⟨ha, hb⟩, hc⟩ ↦ ⟨⟨ha.le, hb⟩, hc⟩
    have hev_over : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ((Fintype.card (Fin (k n) → X) : ℝ) *
          Real.log ((m'_of n : ℝ) + 2)) ≤ (r₂ - r₁) / 2 := by
      refine ((eventually_ge_atTop 1).and (hpow_X.and (tendsto_rpow_quarter_over_limit.eventually
          (Iic_mem_nhds (half_pos (sub_pos.mpr hr12)))))).mono
          fun n ⟨hn, hpx, hbd⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hcard : (Fintype.card (Fin (k n) → X) : ℝ) = (Fintype.card X : ℝ) ^ (k n) := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have hm_le_n : (m'_of n : ℝ) + 2 ≤ (n : ℝ) + 2 := by
        have : m'_of n ≤ n := (Nat.sub_le _ _).trans (Nat.div_le_self n (k n))
        have hcast : (m'_of n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hlog_pos : 0 < Real.log ((m'_of n : ℝ) + 2) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (m'_of n)])
      have hlog_le : Real.log ((m'_of n : ℝ) + 2) ≤ Real.log (3 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
      have hlog3 : Real.log (3 * (n : ℝ)) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) + Real.log 3 := by
        rw [Real.log_mul (by norm_num) hn_pos.ne']
        linarith [log_nat_le_eight_rpow_one_eighth hn]
      have hlog_le2 : Real.log ((m'_of n : ℝ) + 2) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) + 2 := by
        have h3 : Real.log 3 ≤ 2 := by
          have : (3 : ℝ) < Real.exp 2 := by
            calc (3 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
              _ < (Real.exp 1) ^ 2 := by
                  gcongr; linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          linarith [Real.log_lt_log (by positivity) this, Real.log_exp 2]
        linarith
      have hstep : (n : ℝ)⁻¹ * ((Fintype.card X : ℝ) ^ (k n) *
          Real.log ((m'_of n : ℝ) + 2)) ≤
          (n : ℝ) ^ (1 / 4 : ℝ) * ((8 * (n : ℝ) ^ (1 / 8 : ℝ) + 2) / (n : ℝ)) := by
        rw [inv_mul_eq_div, mul_div_assoc]
        exact mul_le_mul hpx (div_le_div_of_nonneg_right hlog_le2 hn_pos.le)
          (div_nonneg hlog_pos.le hn_pos.le) (Real.rpow_nonneg hn_pos.le _)
      exact hcard ▸ (hstep.trans hbd)
    set ε_H : ℝ := (r₃ - r₂) / 2
    have hε_H : 0 < ε_H := half_pos (sub_pos.mpr hr23)
    have hev_quant : ∀ᶠ n : ℕ in atTop,
        μ_n n - lmRate W q (k n) (pmfOfProbMeasure (ν_seq n)) s (a n) ≤ ε_H := by
      let qt_ub : ℕ → ℝ := fun n ↦
        (32 * (2 * C₀ + 1) + 24) * (n : ℝ) ^ (-(5 / 8 : ℝ)) +
          256 * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          (1 - Real.log m_q + C_a) * (n : ℝ) ^ (-(3 / 4 : ℝ))
      have hqt_lim : Tendsto qt_ub atTop (𝓝 0) := by
        simpa [qt_ub] using
          ((tendsto_const_nhds.mul
            (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 5 / 8))).add
            (tendsto_const_nhds.mul
              (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 1 / 2)))).add
            (tendsto_const_nhds.mul
              (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 3 / 4)))
      refine ((eventually_ge_atTop 1).and (hev_k_le_log.and (hev_m_ge.and
          (hpow_X.and (hpow_X2.and (hpow_Y.and
            (hqt_lim.eventually (Iic_mem_nhds hε_H)))))))).mono ?_
      rintro n ⟨hn, hkl, ⟨hm_ge, _⟩, hpx, hpx2, hpy, hqt⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (hk n)
      have hk_rpow : (k n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) :=
        hkl.trans (log_nat_le_eight_rpow_one_eighth hn)
      let C_dom : ℝ := 1 + (Fintype.card (Fin (k n) → X) : ℝ) ^ 2 / ((m'_of n + 1 : ℕ) : ℝ)
      let ε₁ : ℝ := 2 * (Fintype.card (Fin (k n) → X) : ℝ) / ((m'_of n + 1 : ℕ) : ℝ)
      let δ : ℝ := Real.exp (-1) / (n : ℝ)
      have hm1_pos : (0 : ℝ) < ((m'_of n + 1 : ℕ) : ℝ) := by positivity
      have hC_dom : 1 ≤ C_dom := by
        dsimp [C_dom]
        linarith [show 0 ≤ (Fintype.card (Fin (k n) → X) : ℝ) ^ 2 / ((m'_of n + 1 : ℕ) : ℝ) by
          positivity]
      have hδ0 : 0 < δ := div_pos (Real.exp_pos _) hn_pos
      have hδ1 : δ ≤ Real.exp (-1) := div_le_self (Real.exp_pos _).le (by exact_mod_cast hn)
      have hsub := lmRate_quantization_sub_le hmq0 hmq1 hMq hCa W q hqM hqm (hk n) (Q n)
        (pmfOfProbMeasure (ν_seq n)) hs (a n) (ha_fn n) hC_dom hδ0 hδ1
        (hν_dom n) (hν_l1 n)
      have h_neglog : -Real.log δ ≤ 1 + 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        dsimp only [δ]
        rw [Real.log_div (Real.exp_pos _).ne' hn_pos.ne', Real.log_exp]
        linarith only [log_nat_le_eight_rpow_one_eighth hn]
      have h_ε1 : ε₁ ≤ 32 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
        have hcard : (Fintype.card (Fin (k n) → X) : ℝ) = (Fintype.card X : ℝ) ^ (k n) := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        have h1 : ε₁ ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) / (2 * (k n : ℝ))) := by
          dsimp only [ε₁]
          rw [hcard]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpx (by norm_num))
            (by positivity) hm_ge
        have h2 : 2 * (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) / (2 * (k n : ℝ))) =
            4 * (n : ℝ) ^ (1 / 4 : ℝ) * (k n : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne', hk_pos.ne']; ring
        have h3 : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * (k n : ℝ) / (n : ℝ) ≤
            4 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) := by
          gcongr
        have h4 : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) =
            32 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
          calc 4 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ)
              = 32 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ)) := by ring
            _ = 32 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']; norm_num
        linarith only [h1, h2, h3, h4]
      have h_term1 : ε₁ * (2 * C₀ + (-Real.log δ)) ≤
          32 * (2 * C₀ + 1) * (n : ℝ) ^ (-(5 / 8 : ℝ)) + 256 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hsum_bd : 2 * C₀ + (-Real.log δ) ≤ (2 * C₀ + 1) + 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
          linarith only [h_neglog]
        have hδ_le1 : δ ≤ 1 := hδ1.trans (Real.exp_le_one_iff.mpr (by norm_num))
        have hm1 : ε₁ * (2 * C₀ + (-Real.log δ)) ≤
            32 * (n : ℝ) ^ (-(5 / 8 : ℝ)) * ((2 * C₀ + 1) + 8 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
          mul_le_mul h_ε1 hsum_bd
            (add_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos hδ0.le hδ_le1)))
            (by positivity)
        have hpow_prod : (n : ℝ) ^ (-(5 / 8 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) =
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc ε₁ * (2 * C₀ + (-Real.log δ))
            ≤ 32 * (2 * C₀ + 1) * (n : ℝ) ^ (-(5 / 8 : ℝ)) +
                256 * ((n : ℝ) ^ (-(5 / 8 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ)) := by linarith only [hm1]
          _ = 32 * (2 * C₀ + 1) * (n : ℝ) ^ (-(5 / 8 : ℝ)) +
                256 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hpow_prod]
      have h_term2 : (Fintype.card Y : ℝ) ^ (k n) *
            (Real.negMulLog δ + δ * (-Real.log m_q + C_a)) ≤
          (1 - Real.log m_q + C_a) * (n : ℝ) ^ (-(3 / 4 : ℝ)) + 8 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
        have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have hml_nn : 0 ≤ -Real.log m_q + C_a :=
          add_nonneg (neg_nonneg.mpr (Real.log_nonpos hmq0.le hmq1)) hCa
        have hnml_eq : Real.negMulLog δ = δ * (-Real.log δ) := by
          rw [Real.negMulLog_def]; ring
        have hbr : Real.negMulLog δ + δ * (-Real.log m_q + C_a) ≤
            ((1 - Real.log m_q + C_a) + 8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) := by
          rw [hnml_eq, ← mul_add]
          have h1 : δ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hexp_le1 hn_pos.le
          have h2 : -Real.log δ + (-Real.log m_q + C_a) ≤
              (1 - Real.log m_q + C_a) + 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
            linarith only [h_neglog]
          calc δ * (-Real.log δ + (-Real.log m_q + C_a))
              ≤ (1 / (n : ℝ)) * ((1 - Real.log m_q + C_a) + 8 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
                mul_le_mul h1 h2 (add_nonneg
                  (neg_nonneg.mpr (Real.log_nonpos hδ0.le (hδ1.trans hexp_le1))) hml_nn)
                  (by positivity)
            _ = _ := by rw [one_div_mul_eq_div]
        have hm2 := mul_le_mul hpy hbr
          (add_nonneg (Real.negMulLog_nonneg hδ0.le (hδ1.trans hexp_le1))
            (mul_nonneg hδ0.le hml_nn))
          (Real.rpow_nonneg hn_pos.le _)
        have hpow_1 : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_sub_one hn_pos.ne']; norm_num
        have hpow_2 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) =
            (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']; norm_num
        calc (Fintype.card Y : ℝ) ^ (k n) * (Real.negMulLog δ + δ * (-Real.log m_q + C_a))
            ≤ (1 - Real.log m_q + C_a) * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ)) +
                8 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ)) := by
              have hexp : (n : ℝ) ^ (1 / 4 : ℝ) *
                    (((1 - Real.log m_q + C_a) + 8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ)) =
                  (1 - Real.log m_q + C_a) * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ)) +
                    8 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ)) := by ring
              linarith only [hm2, hexp]
          _ = (1 - Real.log m_q + C_a) * (n : ℝ) ^ (-(3 / 4 : ℝ)) +
                8 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by rw [hpow_1, hpow_2]
      have h_term3 : Real.log C_dom ≤ 16 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
        have hcard2 : (Fintype.card (Fin (k n) → X) : ℝ) ^ 2 =
            (Fintype.card X ^ 2 : ℝ) ^ (k n) := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
        have hlog_sub := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hC_dom)
        have hsub_bd : C_dom - 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) / (2 * (k n : ℝ))) := by
          dsimp only [C_dom]
          rw [add_sub_cancel_left, hcard2]
          exact div_le_div₀ (by positivity) hpx2 (by positivity) hm_ge
        have h1 : (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) / (2 * (k n : ℝ))) =
            2 * (n : ℝ) ^ (1 / 4 : ℝ) * (k n : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne', hk_pos.ne']
        have h2 : 2 * (n : ℝ) ^ (1 / 4 : ℝ) * (k n : ℝ) / (n : ℝ) ≤
            2 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) := by
          gcongr
        have h3 : 2 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) =
            16 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
          calc 2 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ)
              = 16 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ)) := by ring
            _ = 16 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']; norm_num
        linarith only [hlog_sub, hsub_bd, h1, h2, h3]
      dsimp only [μ_n]
      have hqt_eq : 32 * (2 * C₀ + 1) * (n : ℝ) ^ (-(5 / 8 : ℝ)) + 256 * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          ((1 - Real.log m_q + C_a) * (n : ℝ) ^ (-(3 / 4 : ℝ)) + 8 * (n : ℝ) ^ (-(5 / 8 : ℝ))) +
          16 * (n : ℝ) ^ (-(5 / 8 : ℝ)) = qt_ub n := by
        dsimp only [qt_ub]; ring
      linarith only [hsub, h_term1, h_term2, h_term3, hqt, hqt_eq]
    have hev_rate_close : ∀ᶠ n : ℕ in atTop, r₃ ≤ μ_n n :=
      (Filter.eventually_lt_of_lt_liminf hr3L hbdd_ge).mono fun _ h ↦ h.le
    let B_fn : ℕ → ℝ := fun n ↦ C₀ + Real.log (n : ℝ)
    let c₀ : ℝ := ε_H ^ 2 / (8 * (2 * (C₀ + 9)) ^ 2)
    have hc₀ : 0 < c₀ := by positivity
    have hfein_bound : ∀ᶠ n : ℕ in atTop,
        probLe (channelJointPMF (P_seq n) (Wseq n)) (normTiltedMismatchDensity qseq P_seq s n)
            (codeRate n (M n) - (n : ℝ)⁻¹ * Real.log s + γ) + Real.exp (-(n : ℝ) * γ) ≤
          Real.exp (-(c₀ * (n : ℝ) ^ (5 / 8 : ℝ))) + Real.exp (-(n : ℝ) * γ) := by
      refine ((eventually_ge_atTop 2).and (hev_k_le_log.and (hev_m_ge.and (hev_rate.and
        (hev_rat.and (hev_over.and (hev_quant.and hev_rate_close))))))).mono ?_
      rintro n ⟨hn2, hkl, ⟨hm_ge, hm⟩, hrate, ⟨hrat, hclose⟩, hov, hquant_n, hrl⟩
      rcases n with _ | n'
      · omega
      · set nn := n' + 1
        have hn1 : 1 ≤ nn := Nat.succ_pos n'
        have hn_pos : (0 : ℝ) < (nn : ℝ) := Nat.cast_pos.mpr hn1
        have hm_pos : (0 : ℝ) < (nn / k nn : ℕ) := Nat.cast_pos.mpr hm
        have hk_pos : (0 : ℝ) < (k nn : ℝ) := Nat.cast_pos.mpr (hk nn)
        let m' := m'_of nn
        have hm_eq : m' + 1 = nn / k nn := Nat.sub_add_cancel hm
        have hP_eq : P_seq nn = padBlockPMF (k nn) nn x₀ (reindexBlockPMF hm_eq (μ_of nn)) :=
          hP_seq_eq nn hm
        have hprob_mono := probLe_mono (μ := channelJointPMF (P_seq nn) (Wseq nn))
          (f := normTiltedMismatchDensity qseq P_seq s nn) hrate
        have hrhs : probLe (channelJointPMF (P_seq nn) (Wseq nn))
              (normTiltedMismatchDensity qseq P_seq s nn) r₁ =
            probLe (channelJointPMF (padBlockPMF (k nn) nn x₀ (reindexBlockPMF hm_eq (μ_of nn)))
                (dmcExtend nn W))
              (fun z ↦ ((nn : ℝ)⁻¹ : EReal) *
                tiltedMismatchInfoDensity
                  (padBlockPMF (k nn) nn x₀ (reindexBlockPMF hm_eq (μ_of nn)))
                  (prodMetric nn q) s z.1 z.2) r₁ := by
          rw [show Wseq nn = dmcExtend nn W from rfl, hP_eq]
          congr 1; funext z
          rw [normTiltedMismatchDensity_def]; simp [qseq, hP_eq]
        have hm1_le_nn : ((m' + 1 : ℕ) : ℝ) ≤ (nn : ℝ) := by
          have : m' + 1 ≤ nn := hm_eq ▸ Nat.div_le_self nn (k nn)
          exact_mod_cast this
        have hB0 : 0 ≤ B_fn nn := add_nonneg hC₀ (Real.log_nonneg (by exact_mod_cast hn1))
        have hbn : ∀ (a' : Fin (k nn) → X) (b' : Fin (k nn) → Y),
            pmfOfProbMeasure (ν_seq nn) a' * dmcExtend (k nn) W a' b' ≠ 0 →
              |(k nn : ℝ)⁻¹ * lmIntegrand (pmfOfProbMeasure (ν_seq nn)) (dmcExtend (k nn) W)
                (prodMetric (k nn) q) s (a nn) a' b'| ≤ B_fn nn := fun a' b' hj ↦ by
          have h1 := lmIntegrand_abs_le_of_typeClass hmq0 hmq1 hMq hCa W q hqM hqm (hk nn)
            (hν_mem nn) hs (a nn) (ha_fn nn) a' b' hj
          have hlog_le : Real.log ((m' + 1 : ℕ) : ℝ) ≤ Real.log (nn : ℝ) :=
            Real.log_le_log (by positivity) hm1_le_nn
          dsimp only [B_fn, C₀] at h1 ⊢
          linarith only [h1, hlog_le]
        have hnu_rate : r₂ + ε_H ≤ lmRate W q (k nn) (pmfOfProbMeasure (ν_seq nn)) s (a nn) := by
          dsimp only [ε_H, μ_n] at hquant_n hrl ⊢; linarith only [hquant_n, hrl]
        have hhoeff := probLe_typeClass_hoeffding_le (k := k nn) (n := nn) W q (hν_mem nn)
          (T_of nn) (hT_eq nn) (hT_ne nn) s (a nn) (r := r₁) (ε_H := ε_H) (B := B_fn nn)
          hε_H hB0 hbn fun x hx y hw hle ↦ by
            have hdens := tiltedMismatchInfoDensity_typeClass_ge W q hq_pos (hν_mem nn) (T_of nn)
              (hT_eq nn) (hT_ne nn) hs.1 (a nn) hx hw
            have hmul := (mul_le_mul_of_nonneg_left hdens
              (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))).trans hle
            rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hmul
            have hinv_le : (nn : ℝ)⁻¹ * ∑ i : Fin (m' + 1),
                  lmIntegrand (pmfOfProbMeasure (ν_seq nn)) (dmcExtend (k nn) W)
                    (prodMetric (k nn) q) s (a nn) (x i) (y i) ≤ r₁ + (r₂ - r₁) / 2 := by
              rw [mul_sub] at hmul
              linarith only [hmul, hov]
            have hscale : (nn : ℝ)⁻¹ * ∑ i : Fin (m' + 1),
                  lmIntegrand (pmfOfProbMeasure (ν_seq nn)) (dmcExtend (k nn) W)
                    (prodMetric (k nn) q) s (a nn) (x i) (y i) =
                (((nn / k nn * k nn : ℕ) : ℝ) / (nn : ℝ)) *
                  (((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), (k nn : ℝ)⁻¹ *
                    lmIntegrand (pmfOfProbMeasure (ν_seq nn)) (dmcExtend (k nn) W)
                      (prodMetric (k nn) q) s (a nn) (x i) (y i)) := by
              simp_rw [← Finset.mul_sum]
              have hm'_eq : ((m' + 1 : ℕ) : ℝ) = ((nn / k nn : ℕ) : ℝ) := by exact_mod_cast hm_eq
              rw [hm'_eq]
              push_cast
              field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']
            rw [hscale] at hinv_le
            set ρ := ((nn / k nn * k nn : ℕ) : ℝ) / (nn : ℝ)
            set L_emp := ((m' + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m' + 1), (k nn : ℝ)⁻¹ *
              lmIntegrand (pmfOfProbMeasure (ν_seq nn)) (dmcExtend (k nn) W)
                (prodMetric (k nn) q) s (a nn) (x i) (y i)
            have h12 : (1 / 2 : ℝ) ≤ ρ := hrat.1
            have hle1 : -((r₂ - r₁) / 2) ≤ (ρ - 1) * r₂ := (abs_le.mp hclose).1
            have hprod_le : ρ * (L_emp - r₂) ≤ 0 := by
              calc ρ * (L_emp - r₂) = ρ * L_emp - r₂ - (ρ - 1) * r₂ := by ring
                _ ≤ (r₁ + (r₂ - r₁) / 2) - r₂ - -((r₂ - r₁) / 2) := by
                    linarith only [hinv_le, hle1]
                _ = 0 := by ring
            have hL_le : L_emp ≤ r₂ :=
              le_of_sub_nonpos (nonpos_of_mul_nonpos_right hprod_le (by linarith only [h12]))
            linarith only [hnu_rate, hL_le]
        have hk_rpow : (k nn : ℝ) ≤ 8 * (nn : ℝ) ^ (1 / 8 : ℝ) :=
          hkl.trans (log_nat_le_eight_rpow_one_eighth hn1)
        have hB_bd : 2 * (B_fn nn + 1) ≤ 2 * (C₀ + 9) * (nn : ℝ) ^ (1 / 8 : ℝ) := by
          have h1 : (1 : ℝ) ≤ (nn : ℝ) ^ (1 / 8 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
          have hlog : Real.log (nn : ℝ) ≤ 8 * (nn : ℝ) ^ (1 / 8 : ℝ) :=
            log_nat_le_eight_rpow_one_eighth hn1
          dsimp only [B_fn]
          nlinarith only [hC₀, h1, hlog]
        have hB_sq : (2 * (B_fn nn + 1)) ^ 2 ≤
            (2 * (C₀ + 9)) ^ 2 * (nn : ℝ) ^ (1 / 4 : ℝ) := by
          have hpow2 : ((nn : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (nn : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          calc (2 * (B_fn nn + 1)) ^ 2
              ≤ (2 * (C₀ + 9) * (nn : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by linarith only [hB0]) hB_bd 2
            _ = (2 * (C₀ + 9)) ^ 2 * ((nn : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
            _ = (2 * (C₀ + 9)) ^ 2 * (nn : ℝ) ^ (1 / 4 : ℝ) := by rw [hpow2]
        have hm_lo : (nn : ℝ) / (16 * (nn : ℝ) ^ (1 / 8 : ℝ)) ≤ ((m' + 1 : ℕ) : ℝ) := by
          have h1 : (nn : ℝ) / (2 * (8 * (nn : ℝ) ^ (1 / 8 : ℝ))) ≤ (nn : ℝ) / (2 * (k nn : ℝ)) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith only [hk_rpow])
          linarith only [hm_ge, h1, show (nn : ℝ) / (2 * (8 * (nn : ℝ) ^ (1 / 8 : ℝ))) =
            (nn : ℝ) / (16 * (nn : ℝ) ^ (1 / 8 : ℝ)) by ring]
        have hexp_arg : c₀ * (nn : ℝ) ^ (5 / 8 : ℝ) ≤
            2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 / (2 * (B_fn nn + 1)) ^ 2 := by
          have hnum : 2 * ((nn : ℝ) / (16 * (nn : ℝ) ^ (1 / 8 : ℝ))) * ε_H ^ 2 ≤
              2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 := by
            gcongr
          have hden_pos : 0 < (2 * (B_fn nn + 1)) ^ 2 := by positivity
          have hbd1 : (2 * ((nn : ℝ) / (16 * (nn : ℝ) ^ (1 / 8 : ℝ))) * ε_H ^ 2) /
                ((2 * (C₀ + 9)) ^ 2 * (nn : ℝ) ^ (1 / 4 : ℝ)) ≤
              2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 / (2 * (B_fn nn + 1)) ^ 2 :=
            div_le_div₀ (by positivity) hnum hden_pos hB_sq
          have heq_pow : (nn : ℝ) ^ (5 / 8 : ℝ) =
              (nn : ℝ) / ((nn : ℝ) ^ (1 / 8 : ℝ) * (nn : ℝ) ^ (1 / 4 : ℝ)) := by
            calc (nn : ℝ) ^ (5 / 8 : ℝ) = (nn : ℝ) ^ (1 - 3 / 8 : ℝ) := by norm_num
              _ = (nn : ℝ) / (nn : ℝ) ^ (3 / 8 : ℝ) := by rw [Real.rpow_sub hn_pos, Real.rpow_one]
              _ = (nn : ℝ) / ((nn : ℝ) ^ (1 / 8 : ℝ) * (nn : ℝ) ^ (1 / 4 : ℝ)) := by
                  rw [← Real.rpow_add hn_pos]; norm_num
          have hne1 : (nn : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := by positivity
          have hne2 : (nn : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
          have hne3 : C₀ + 9 ≠ 0 := by linarith only [hC₀]
          have heq_lhs : c₀ * (nn : ℝ) ^ (5 / 8 : ℝ) =
              (2 * ((nn : ℝ) / (16 * (nn : ℝ) ^ (1 / 8 : ℝ))) * ε_H ^ 2) /
                ((2 * (C₀ + 9)) ^ 2 * (nn : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [heq_pow]; dsimp only [c₀]; field_simp [hne1, hne2, hne3]; ring
          exact heq_lhs ▸ hbd1
        have hexp_mono : Real.exp (-2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 / (2 * (B_fn nn + 1)) ^ 2) ≤
            Real.exp (-(c₀ * (nn : ℝ) ^ (5 / 8 : ℝ))) := by
          apply Real.exp_le_exp.mpr
          rw [show -2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 / (2 * (B_fn nn + 1)) ^ 2 =
            -(2 * ((m' + 1 : ℕ) : ℝ) * ε_H ^ 2 / (2 * (B_fn nn + 1)) ^ 2) by ring]
          linarith only [hexp_arg]
        rw [hrhs, probLe_padBlockPMF (k nn) nn x₀ (reindexBlockPMF hm_eq (μ_of nn)) W q hq_pos s r₁,
          probLe_reindexBlockPMF hm_eq (μ_of nn) W q s r₁] at hprob_mono
        exact add_le_add (hprob_mono.trans (hhoeff.trans hexp_mono)) le_rfl
    have ht_rhs : Tendsto (fun n : ℕ ↦
        Real.exp (-(c₀ * (n : ℝ) ^ (5 / 8 : ℝ))) + Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ ↦ Real.exp (-(c₀ * (n : ℝ) ^ (5 / 8 : ℝ)))) atTop (𝓝 0) :=
        tendsto_exp_neg_const_mul_rpow hc₀ (by norm_num)
      have ht2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const hγ
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
      simpa using ht1.add ht2
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine hev_m_ge.mono fun n ⟨_, hm⟩ ↦ ?_
      have hT_cc_eq : T_cc n = (T_of n).image (φ_of n hm) := by
        dsimp only [T_cc]; simp only [hm, ↓reduceDIte]
      rw [hT_cc_eq, Finset.coe_image, hT_eq n]
      have hm_eq : m'_of n + 1 = n / k n := Nat.sub_add_cancel hm
      ext x
      simp only [Set.mem_image, mem_typeClass_iff, Set.mem_ofPred_eq, hasBlockComposition_def]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have huv : (blockPadEquiv (k n) n X).symm (φ_of n hm b) =
            (hm_eq ▸ b, fun _ ↦ x₀) :=
          (blockPadEquiv (k n) n X).symm_apply_apply _
        rw [huv]
        refine ⟨rfl, fun a ↦ ?_⟩
        have hsing : ((m'_of n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
            ((Finset.univ.filter fun i : Fin (m'_of n + 1) ↦ b i = a).card : ℝ≥0∞) =
            pmfOfProbMeasure (ν_seq n) a := by
          rw [← show (empiricalMeasureOfFintype b : Measure (Fin (k n) → X)) {a} =
              ((m'_of n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                ((Finset.univ.filter fun i : Fin (m'_of n + 1) ↦ b i = a).card : ℝ≥0∞) from by
            rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin]
            congr 1
            rw [Finset.card_filter]; push_cast
            exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : b i = a <;> simp [h]]
          rw [hb, pmfOfProbMeasure_apply]
        have hcnt : ((Finset.univ.filter fun i : Fin (m'_of n + 1) ↦ b i = a).card : ℝ≥0∞) =
            ((m'_of n + 1 : ℕ) : ℝ≥0∞) * pmfOfProbMeasure (ν_seq n) a := by
          have hc0 : ((m'_of n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hctop : ((m'_of n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          rw [← hsing, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
        rw [card_filter_eqRec_eq hm_eq, hcnt, hm_eq]
      · rintro ⟨hrem, hfreq⟩
        set uv := (blockPadEquiv (k n) n X).symm x
        let b : Fin (m'_of n + 1) → (Fin (k n) → X) := hm_eq.symm ▸ uv.1
        refine ⟨b, ?_, ?_⟩
        · apply Subtype.ext
          apply Measure.ext_of_singleton
          intro a
          change (empiricalMeasureOfFintype b : Measure (Fin (k n) → X)) {a} =
            (ν_seq n : Measure (Fin (k n) → X)) {a}
          rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin,
            ← pmfOfProbMeasure_apply]
          have hc0 : ((m'_of n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hctop : ((m'_of n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          have hcard :
              (∑ i : Fin (m'_of n + 1), ({a} : Set (Fin (k n) → X)).indicator 1 (b i)) =
                ((@Finset.filter (Fin (m'_of n + 1)) (fun i ↦ b i = a)
                  (Classical.decPred _) Finset.univ).card : ℝ≥0∞) := by
            rw [Finset.card_filter]; push_cast
            exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : b i = a <;> simp [h]
          have hcard_eq :
              ((@Finset.filter (Fin (m'_of n + 1)) (fun i ↦ b i = a)
                  (Classical.decPred _) Finset.univ).card : ℝ≥0∞) =
                ((m'_of n + 1 : ℕ) : ℝ≥0∞) * pmfOfProbMeasure (ν_seq n) a := by
            dsimp only [b]
            rw [card_filter_eqRec_classical hm_eq.symm]
            let _ := Classical.decEq X
            convert hfreq a
          rw [hcard, hcard_eq, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
        · dsimp only [φ_of, b]
          have hpair : ((hm_eq ▸ (hm_eq.symm ▸ uv.1) : Fin (n / k n) → Fin (k n) → X),
              fun _ : Fin (n % k n) ↦ x₀) = uv := by
            ext1
            · exact eqRec_symm_eqRec hm_eq uv.1
            · exact hrem.symm
          rw [hpair]
          exact (blockPadEquiv (k n) n X).apply_symm_apply x
    · have hl1_bd : ∀ᶠ n : ℕ in atTop,
          (∑ a : Fin (k n) → X,
            |(pmfOfProbMeasure (ν_seq n) a).toReal - (Q n a).toReal|) ≤
              32 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
        refine ((eventually_ge_atTop 1).and (hev_k_le_log.and (hev_m_ge.and hpow_X))).mono ?_
        rintro n ⟨hn, hkl, ⟨hm_ge, _⟩, hpx⟩
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (hk n)
        have hk_rpow : (k n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) :=
          hkl.trans (log_nat_le_eight_rpow_one_eighth hn)
        have hcard : (Fintype.card (Fin (k n) → X) : ℝ) = (Fintype.card X : ℝ) ^ (k n) := by
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        have h1 : 2 * (Fintype.card (Fin (k n) → X) : ℝ) / ((m'_of n + 1 : ℕ) : ℝ) ≤
            2 * (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) / (2 * (k n : ℝ))) := by
          rw [hcard]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpx (by norm_num))
            (by positivity) hm_ge
        have h2 : 2 * (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) / (2 * (k n : ℝ))) =
            4 * (n : ℝ) ^ (1 / 4 : ℝ) * (k n : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne', hk_pos.ne']; ring
        have h3 : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * (k n : ℝ) / (n : ℝ) ≤
            4 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) := by
          gcongr
        have h4 : 4 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) =
            32 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
          calc 4 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ)
              = 32 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ)) := by ring
            _ = 32 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_sub_one hn_pos.ne']; norm_num
        exact (hν_l1 n).trans (by linarith only [h1, h2, h3, h4])
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        hl1_bd ?_
      simpa using (tendsto_const_nhds (x := (32 : ℝ))).mul
        (tendsto_rpow_neg_atTop_zero (by norm_num : (0 : ℝ) < 5 / 8))
    · refine squeeze_zero'
        (Eventually.of_forall fun _ ↦ by
          rw [ensembleStochErrorProb_def]; exact ENNReal.toReal_nonneg)
        ?_ ht_rhs
      exact ((eventually_ge_atTop 1).and hfein_bound).mono fun n ⟨hn, hfb⟩ ↦ by
        rcases n with _ | n'
        · omega
        · exact (hC_ex (n' + 1) (Nat.succ_pos n')).1.trans hfb
    · refine squeeze_zero' (Eventually.of_forall fun n ↦ stochErrorProb_nonneg _ _ _ _) ?_ ht_rhs
      exact ((eventually_ge_atTop 1).and hfein_bound).mono fun n ⟨hn, hfb⟩ ↦ by
        rcases n with _ | n'
        · omega
        · exact (hC_ex (n' + 1) (Nat.succ_pos n')).2.choose_spec.2.trans hfb
  rw [isBlockCCAchievableRate_def]
  refine ⟨hR, x₀, fun n ↦ pmfOfProbMeasure (ν_seq n), T_cc, hT_cc_ne, M, hM, C_seq,
    h_main.1, h_main.2.1, ?_, h_main.2.2.1, ?_, h_main.2.2.2⟩
  · refine Filter.le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩ ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    rw [EReal.coe_le_coe_iff, codeRate_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil (Real.exp ((n : ℝ) * R)))
    rw [Real.log_exp] at hlog
    rw [le_inv_mul_iff₀ hn_pos]; linarith
  · refine (eventually_ge_atTop 1).mono fun n hn m ↦ ?_
    rcases n with _ | n'
    · omega
    · have hsupp := (hC_ex (n' + 1) (Nat.succ_pos n')).2.choose_spec.1 m
      change (C_seq (n' + 1)).encoder m ∈ (uniformOnFinset (T_cc (n' + 1))
        (hT_cc_ne (n' + 1))).support at hsupp
      rw [PMF.mem_support_iff, uniformOnFinset_apply] at hsupp
      by_contra hnot
      simp [hnot] at hsupp

/-- **Section 4.C Observation 1 (`k_n = o(log n)` tilted GMI constant-composition scaling)**:
for any blocklength sequence `k : ℕ → ℕ` with `∀ n, 1 ≤ k n` and `k n / Real.log n → 0`,
any input distributions `Q n : PMF (Fin (k n) → X)`, and fixed `s ∈ (0, 1]`, every rate
`0 ≤ R < liminf_{n → ∞} gmiRate W q (k n) (Q n) s` is achievable via `o(log n)` block-padded
constant-composition random coding. -/
theorem isStochAchievableRate_of_cc_o_log_n_tilted [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hk_o : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0))
    (Q : ∀ n : ℕ, PMF (Fin (k n) → X)) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hR_lt : R < Filter.liminf (fun n ↦ gmiRate W q (k n) (Q n) s) atTop) :
    IsBlockCCAchievableRate W q k Q R :=
  isStochAchievableRate_of_cc_o_log_n_lm W q hq_pos k hk hk_o Q hs (fun _ ↦ 0)
    ⟨0, fun _ _ ↦ by simp⟩ hR (by simpa only [gmiRate_def] using hR_lt)

/-- **Section 4.C Observation 1 (`k_n = o(log n)` constant-composition scaling)**:
for any blocklength sequence `k : ℕ → ℕ` with `∀ n, 1 ≤ k n` and `k n / Real.log n → 0`,
and any input distributions `Q n : PMF (Fin (k n) → X)`, every rate
`0 ≤ R < liminf_{n → ∞} expectedMismatchRate W q (k n) (Q n)` is achievable via `o(log n)`
block-padded constant-composition random coding. -/
theorem isStochAchievableRate_of_cc_o_log_n [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (W : DiscreteChannel X Y) (q : StochasticMetric X Y)
    (hq_pos : ∀ x y, W x y ≠ 0 → 0 < q x y) (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hk_o : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0))
    (Q : ∀ n : ℕ, PMF (Fin (k n) → X)) {R : ℝ} (hR : 0 ≤ R)
    (hR_lt : R < Filter.liminf (fun n ↦ expectedMismatchRate W q (k n) (Q n)) atTop) :
    IsBlockCCAchievableRate W q k Q R :=
  isStochAchievableRate_of_cc_o_log_n_tilted W q hq_pos k hk hk_o Q ⟨zero_lt_one, le_rfl⟩ hR
    (by simpa only [expectedMismatchRate_def] using hR_lt)

end SublogarithmicScaling

end Papers.arxiv_2604_17964
