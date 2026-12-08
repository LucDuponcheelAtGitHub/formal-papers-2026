module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12831.Prerequisites.Combinatorics.Additive.AbelianEmbedding
public import Papers.arxiv_2610_12831.Prerequisites.Probability.Concentration.EfronSteinNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2610_12831.Defs
public import Papers.arxiv_2610_12831.DensityBase
public import Papers.arxiv_2610_12831.QuantitativeRank
public import Papers.arxiv_2610_12831.Reduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic

/-!
# Dimension-Free Padding, Density Increment, and Main Density Bound

This module formalizes the second half of Section 6 and the main
theorem (`Theorem \ref{main thm}`) of `arXiv:2610.12831`:

1. **Dimension-free inverse theorem (`Proposition \ref{p;allDimensions}`)**:
   `noiseStability_gt_of_allDimensions` removes the dimension threshold $n \ge n_0$ in
   `Additive.BKLMAbelianEmbeddingInverseHypothesis` by padding with dummy coordinates via
   `pmfExpectC_prodPMF_castLE` and `noiseStability_castLE`.
2. **Explicit parameters (`\eqref{e;MkPk}`, `\eqref{e;eps0}`, `\eqref{e;de0}`, `\eqref{e;d0N}`)**:
   `paramM`, `paramP`, `epsZero`, `deltaZero`, `paramD`, and `paramN`, with explicit growth
   bounds `paramM_growth` and `paramP_growth` and analytic parameter inequalities.
3. **Density increment (`Lemma \ref{l;increment}`)**: `density_increment` converts the absence
   of valid $k$-tuples in a dense subset $A \subseteq \mathbb{F}_p^n$ into a coordinate
   restriction fiber of dimension at least $n / (2d)$ with density increased by $\delta_0 / 32$.
4. **Main theorem (`Theorem \ref{main thm}`)**: `restrictedPolyProg_density_bound_params` and
   `restrictedPolyProg_density_bound` iterate the density increment to deduce existence of a
   nontrivial restricted $k$-term polynomial progression with pairwise distinct points whenever
   $|A|/p^n \ge C / (\log^{(K)} n)^c$, together with joint non-vacuity checks
   (`exists_large_prime_and_univ_witness`, `exists_nonvacuous_restrictedPolyProg_density_bound`).

## Source correspondence

- `final_draft_with_quantitative_bounds.tex`:
  - Section 1.3 (`\eqref{e;MkPk}`, `Theorem \ref{main thm}`): `paramM`, `paramP`,
    `paramM_growth`, `paramP_growth`, `restrictedPolyProg_density_bound`.
  - Section 6:
    - `Proposition \ref{p;allDimensions}`: `noiseStability_gt_of_allDimensions`.
    - `\eqref{e;eps0}`, `\eqref{e;de0}`, `\eqref{e;d0N}`: `epsZero`, `deltaZero`, `paramD`,
      `paramN`.
    - `Lemma \ref{l;increment}`: `density_increment`.
    - Proof of `Theorem \ref{main thm}`: `restrictedPolyProg_density_bound_params`,
      `restrictedPolyProg_density_bound`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2610_12831

open ProbabilityTheory

/-! ### Dimension-Free Padding (`Proposition \ref{p;allDimensions}`) -/

section AllDimensions

/-- **Proposition (`p;allDimensions`)**: Given `Additive.BKLMAbelianEmbeddingInverseHypothesis`,
the inverse conclusion from $k$-fold correlation $\varepsilon > 0$ to $(1 - \delta)$-noise
stability $> \delta$ holds in *every* dimension $n \in \mathbb{N}$ (removing $n \ge n_0$ by
padding with `max n n₀ - n` dummy coordinates). -/
theorem noiseStability_gt_of_allDimensions.{u}
    (hBKLM : Additive.BKLMAbelianEmbeddingInverseHypothesis.{u}) :
    ∃ C₀ : ℕ, ∀ (k : ℕ), 1 ≤ k →
      ∃ K : ℕ, (2 ≤ k → K ≤ k ^ (C₀ * k)) ∧
        ∀ (γ : ℝ), 0 < γ →
          ∃ b : ℝ, 1 ≤ b ∧ ∀ (ε : ℝ) (hε : 0 < ε),
            ∀ (α : Fin k → Type u) [∀ i, Fintype (α i)]
              (μ : PMF (∀ i : Fin k, α i)),
              ¬ Additive.AdmitsNontrivialAbelianEmbedding μ.support →
              (∀ x ∈ μ.support, γ ≤ (μ x).toReal) →
              ∀ (n : ℕ) (f : ∀ i : Fin k, (Fin n → α i) → ℂ),
                (∀ i x, ‖f i x‖ ≤ 1) →
                ε ≤ ‖pmfExpectC (prodPMF fun _ : Fin n ↦ μ)
                    (fun x ↦ ∏ i : Fin k, f i (fun r ↦ x r i))‖ →
                ∀ i : Fin k,
                  Additive.bklmDelta K b ε < noiseStability (μ.map fun v ↦ v i)
                    (Additive.one_sub_bklmDelta_nonneg K b ε hε.le)
                    (Additive.one_sub_bklmDelta_le_one K b ε) (f i) := by
  rw [Additive.bklmAbelianEmbeddingInverseHypothesis_def] at hBKLM
  obtain ⟨C₀, hC₀⟩ := hBKLM
  refine ⟨C₀, fun k hk ↦ ?_⟩
  obtain ⟨K, hK_bnd, hK⟩ := hC₀ k hk
  refine ⟨K, hK_bnd, fun γ hγ ↦ ?_⟩
  obtain ⟨b, hb, hb_spec⟩ := hK γ hγ
  refine ⟨b, hb, fun ε hε α _ μ hno hγ_atom n f hf_bnd hcorr i ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hb_spec ε hε α μ hno hγ_atom
  let m : ℕ := max n n₀
  have hnm : n ≤ m := le_max_left n n₀
  have hn₀m : n₀ ≤ m := le_max_right n n₀
  let F : ∀ i : Fin k, (Fin m → α i) → ℂ := fun i y ↦ f i fun r ↦ y (Fin.castLE hnm r)
  have hF_bnd : ∀ i y, ‖F i y‖ ≤ 1 := fun i y ↦ hf_bnd i _
  have hF_corr : ε ≤ ‖pmfExpectC (prodPMF fun _ : Fin m ↦ μ)
      (fun y ↦ ∏ i : Fin k, F i (fun r ↦ y r i))‖ := by
    have heq : pmfExpectC (prodPMF fun _ : Fin m ↦ μ)
        (fun y ↦ ∏ i : Fin k, F i (fun r ↦ y r i)) =
        pmfExpectC (prodPMF fun _ : Fin n ↦ μ)
        (fun x ↦ ∏ i : Fin k, f i (fun r ↦ x r i)) := by
      simpa [F] using pmfExpectC_prodPMF_castLE μ hnm
        (fun x ↦ ∏ i : Fin k, f i (fun r ↦ x r i))
    rwa [heq]
  have hstab := hn₀ m hn₀m F hF_bnd hF_corr i
  have hcast := noiseStability_castLE (μ.map fun v ↦ v i)
    (Additive.one_sub_bklmDelta_nonneg K b ε hε.le)
    (Additive.one_sub_bklmDelta_le_one K b ε) hnm (f i)
  change noiseStability (μ.map fun v ↦ v i) _ _ (F i) = _ at hcast
  rwa [hcast] at hstab

end AllDimensions

/-! ### Explicit Parameter Definitions and Analytic Estimates -/

section Parameters

/-- Step bound $M_k = M(k - 1)$ (`\eqref{e;MkPk}`). -/
def paramM (k : ℕ) : ℕ :=
  quantM (k - 1)

/-- Unfolding formula for `paramM`. -/
lemma paramM_def (k : ℕ) : paramM k = quantM (k - 1) := by simp [paramM]

/-- For $k \ge 2$, $k \le M_k$. -/
lemma le_paramM {k : ℕ} (hk : 2 ≤ k) : k ≤ paramM k := by
  rw [paramM_def]
  have h1 : (k - 1) + 1 ≤ quantM (k - 1) := add_one_le_quantM (by omega)
  omega

/-- For every $k$, $2 \le M_k$. -/
lemma two_le_paramM (k : ℕ) : 2 ≤ paramM k := by
  rw [paramM_def]; exact two_le_quantM (k - 1)

/-- Growth bound $M_k \le \exp(c_1 k \log k)$ for $k \ge 2$. -/
theorem paramM_growth :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ k : ℕ, 2 ≤ k → (paramM k : ℝ) ≤ Real.exp (c₁ * (k : ℝ) * Real.log k) := by
  obtain ⟨c₁, hc₁, hM_growth⟩ := quantM_growth
  refine ⟨max c₁ 1, by positivity, fun k hk ↦ ?_⟩
  rw [paramM_def]
  have hc_le : c₁ ≤ max c₁ 1 := le_max_left c₁ 1
  have hc1 : 1 ≤ max c₁ 1 := le_max_right c₁ 1
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [show 2 - 1 = 1 from rfl, quantM_one]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hexp_le : (2 : ℝ) ≤ Real.exp (1 * (2 : ℝ) * Real.log 2) := by
      rw [show (1 * (2 : ℝ) * Real.log 2) = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
        ← Real.log_pow, Real.exp_log (by norm_num)]
      norm_num
    refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
    have h2_le : 1 * (2 : ℝ) * Real.log 2 ≤ max c₁ 1 * (2 : ℝ) * Real.log 2 := by
      nlinarith [hc1, hlog2_nn]
    exact h2_le
  · have hk1 : 2 ≤ k - 1 := by omega
    have hk1_real : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hlog_le : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) hkm1_le
    have hlog_nn : 0 ≤ Real.log ((k - 1 : ℕ) : ℝ) := Real.log_nonneg hk1_real
    refine (hM_growth (k - 1) hk1).trans (Real.exp_le_exp.mpr ?_)
    gcongr

/-- Prime lower threshold $P_k = \max\{P(k - 1), M_k^{k - 1}\} + 1$ (`\eqref{e;MkPk}`). -/
def paramP (k : ℕ) : ℕ :=
  max (quantP (k - 1)) ((paramM k) ^ (k - 1)) + 1

/-- Unfolding formula for `paramP`. -/
lemma paramP_def (k : ℕ) :
    paramP k = max (quantP (k - 1)) ((paramM k) ^ (k - 1)) + 1 := by simp [paramP]

/-- Strict inequality $P(k - 1) < P_k$. -/
lemma quantP_lt_paramP (k : ℕ) : quantP (k - 1) < paramP k := by
  rw [paramP_def]; exact Nat.lt_succ_of_le (le_max_left _ _)

/-- Strict inequality $M_k^{k - 1} < P_k$. -/
lemma paramM_pow_lt_paramP (k : ℕ) : (paramM k) ^ (k - 1) < paramP k := by
  rw [paramP_def]; exact Nat.lt_succ_of_le (le_max_right _ _)

/-- Strict inequality $M_k < P_k$ for $k \ge 2$. -/
lemma paramM_lt_paramP {k : ℕ} (hk : 2 ≤ k) : paramM k < paramP k :=
  (Nat.le_self_pow (by omega : k - 1 ≠ 0) (paramM k)).trans_lt (paramM_pow_lt_paramP k)

/-- Double-exponential growth bound $P_k \le \exp(\exp(c_2 k^2 \log k))$ for $k \ge 2$. -/
theorem paramP_growth :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ k : ℕ, 2 ≤ k →
        (paramP k : ℝ) ≤ Real.exp (Real.exp (c₂ * (k : ℝ) ^ 2 * Real.log k)) := by
  obtain ⟨c₁, hc₁, hM_growth⟩ := paramM_growth
  obtain ⟨c₂, hc₂, hP_growth⟩ := quantP_growth
  let C : ℝ := max c₂ c₁ + 1
  have hC_ge1 : 1 ≤ C := by dsimp [C]; linarith [le_max_left c₂ c₁]
  refine ⟨C + 1, by positivity, fun k hk ↦ ?_⟩
  have hk2_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hlog2_gt : 1 < 4 * Real.log 2 := by
    have hexp : Real.exp 1 < (2 : ℝ) ^ 4 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; exact hlog
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk2_real
  have hk2_log_ge1 : 1 ≤ (k : ℝ) ^ 2 * Real.log k := by
    have h4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  let X : ℝ := C * (k : ℝ) ^ 2 * Real.log k
  have hX_ge1 : 1 ≤ X := by dsimp [X]; nlinarith
  have hMpow_le : (paramM k : ℝ) ^ (k - 1) ≤ Real.exp (Real.exp X) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) (hM_growth k hk) (k - 1)
    rw [← Real.exp_nat_mul] at hpow
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have hc1C : c₁ ≤ C := (le_max_right c₂ c₁).trans (by linarith)
    have harg : ((k - 1 : ℕ) : ℝ) * (c₁ * (k : ℝ) * Real.log k) ≤ X := by
      calc ((k - 1 : ℕ) : ℝ) * (c₁ * (k : ℝ) * Real.log k)
          ≤ (k : ℝ) * (C * (k : ℝ) * Real.log k) := by gcongr
        _ = X := by dsimp [X]; ring
    exact hpow.trans ((Real.exp_le_exp.mpr harg).trans
      (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp X])))
  have hPprev_le : (quantP (k - 1) : ℝ) ≤ Real.exp (Real.exp X) := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · rw [show 2 - 1 = 1 from rfl, quantP_one]
      exact h2_le_exp1.trans
        (Real.exp_le_exp.mpr (hX_ge1.trans (by linarith [Real.add_one_le_exp X])))
    · have hk1 : 2 ≤ k - 1 := by omega
      have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      have hlog_le : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k - 1)) hkm1_le
      have hlog_nn : 0 ≤ Real.log ((k - 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k - 1))
      have hc2C : c₂ ≤ C := (le_max_left c₂ c₁).trans (by linarith)
      refine (hP_growth (k - 1) hk1).trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_))
      dsimp [X]; gcongr
  have hsum_le : (paramP k : ℝ) ≤ 2 * Real.exp (Real.exp X) := by
    rw [paramP_def]; push_cast
    have hmax := max_le hPprev_le hMpow_le
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.exp X) := Real.one_le_exp (Real.exp_pos X).le
    linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (by norm_num) h2_le_exp1
  have h_double : 2 * Real.exp (Real.exp X) ≤ Real.exp (Real.exp (X + 1)) := by
    rw [show 2 * Real.exp (Real.exp X) = Real.exp (Real.exp X + Real.log 2) by
      rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]]
    refine Real.exp_le_exp.mpr ?_
    have hexp_ge1 : 1 ≤ Real.exp X := Real.one_le_exp (by linarith)
    calc Real.exp X + Real.log 2 ≤ Real.exp X + 1 := by linarith
      _ ≤ 2 * Real.exp X := by linarith
      _ ≤ Real.exp 1 * Real.exp X := mul_le_mul_of_nonneg_right h2_le_exp1 (Real.exp_pos X).le
      _ = Real.exp (X + 1) := by rw [← Real.exp_add, add_comm]
  have hX1 : X + 1 ≤ (C + 1) * (k : ℝ) ^ 2 * Real.log k := by dsimp [X]; nlinarith
  exact hsum_le.trans (h_double.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hX1)))

/-- Correlation threshold $\varepsilon_0 = \frac{\alpha_0^k}{2(2^k - 1)}$ (`\eqref{e;eps0}`). -/
noncomputable def epsZero (k : ℕ) (α₀ : ℝ) : ℝ :=
  α₀ ^ k / (2 * ((2 : ℝ) ^ k - 1))

/-- Unfolding formula for `epsZero`. -/
lemma epsZero_def (k : ℕ) (α₀ : ℝ) :
    epsZero k α₀ = α₀ ^ k / (2 * ((2 : ℝ) ^ k - 1)) := by simp [epsZero]

/-- Positivity of `epsZero k α₀` for $k \ge 2$ and $\alpha_0 > 0$. -/
lemma epsZero_pos {k : ℕ} (hk : 2 ≤ k) {α₀ : ℝ} (hα₀ : 0 < α₀) : 0 < epsZero k α₀ := by
  rw [epsZero_def]
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by norm_num) hk)
  have hden : 0 < (2 : ℝ) ^ k - 1 := by linarith
  positivity

/-- Stability parameter $\delta_0 = \exp(-\exp^{(K)}((\alpha_0 / C_k)^{-b}))$
(`\eqref{e;de0}`). -/
noncomputable def deltaZero (K : ℕ) (C_k b α₀ : ℝ) : ℝ :=
  Additive.bklmDelta K b (α₀ / C_k)

/-- Unfolding formula for `deltaZero`. -/
lemma deltaZero_def (K : ℕ) (C_k b α₀ : ℝ) :
    deltaZero K C_k b α₀ = Additive.bklmDelta K b (α₀ / C_k) := by simp [deltaZero]

/-- Positivity of `deltaZero`. -/
lemma deltaZero_pos (K : ℕ) (C_k b α₀ : ℝ) : 0 < deltaZero K C_k b α₀ := by
  rw [deltaZero_def]; exact Additive.bklmDelta_pos K b (α₀ / C_k)

private lemma two_pow_lt_exp_nat {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ n < Real.exp n := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hpow := pow_lt_pow_left₀ h2 (by norm_num) (by omega : n ≠ 0)
  rwa [← Real.exp_nat_mul, mul_one] at hpow

private lemma iterate_exp_ge_arg :
    ∀ (m : ℕ) (x : ℝ), x ≤ Nat.iterate Real.exp m x
  | 0, _ => le_rfl
  | m + 1, x => by
    rw [Function.iterate_succ_apply']
    exact (iterate_exp_ge_arg m x).trans
      (by linarith [Real.add_one_le_exp (Nat.iterate Real.exp m x)])

private lemma iterate_exp_mono_arg :
    ∀ (m : ℕ) {x y : ℝ}, x ≤ y → Nat.iterate Real.exp m x ≤ Nat.iterate Real.exp m y
  | 0, _, _, hxy => hxy
  | m + 1, x, y, hxy => by
    simp only [Function.iterate_succ_apply']
    exact Real.exp_le_exp.mpr (iterate_exp_mono_arg m hxy)

private lemma add_iterate_exp_le :
    ∀ (m : ℕ) {A x : ℝ}, 0 ≤ A → 0 ≤ x →
      A + Nat.iterate Real.exp m x ≤ Nat.iterate Real.exp m (A + x)
  | 0, _, _, _, _ => le_rfl
  | m + 1, A, x, hA, hx => by
    have ih := add_iterate_exp_le m hA hx
    have hy : 0 ≤ Nat.iterate Real.exp m x := hx.trans (iterate_exp_ge_arg m x)
    have h1 : 1 ≤ Real.exp (Nat.iterate Real.exp m x) := Real.one_le_exp hy
    have hAexp : A + 1 ≤ Real.exp A := Real.add_one_le_exp A
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc A + Real.exp (Nat.iterate Real.exp m x)
        ≤ (A + 1) * Real.exp (Nat.iterate Real.exp m x) := by nlinarith
      _ ≤ Real.exp A * Real.exp (Nat.iterate Real.exp m x) :=
          mul_le_mul_of_nonneg_right hAexp (Real.exp_pos _).le
      _ = Real.exp (A + Nat.iterate Real.exp m x) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Nat.iterate Real.exp m (A + x)) := Real.exp_le_exp.mpr ih

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num; exact hexp1
  have hexp_half : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  rw [← Real.log_exp (1 / 2)]; exact Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half

private lemma rpow_neg_ge_eight {k : ℕ} (hk : 2 ≤ k) {b₀ α₀ : ℝ} (hb₀ : 1 ≤ b₀)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) :
    (8 : ℝ) ≤ (α₀ / (2 * ((k : ℝ) + 2))) ^ (-((k : ℝ) * b₀)) := by
  let C_k : ℝ := 2 * ((k : ℝ) + 2)
  let b : ℝ := (k : ℝ) * b₀
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hCk_ge : (8 : ℝ) ≤ C_k := by dsimp [C_k]; linarith
  have hb_ge1 : 1 ≤ b := by dsimp [b]; nlinarith
  have hratio_ge : (8 : ℝ) ≤ C_k / α₀ :=
    hCk_ge.trans ((le_div_iff₀ hα₀_pos).mpr (by nlinarith))
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  calc (8 : ℝ) ≤ C_k / α₀ := hratio_ge
    _ = (C_k / α₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (C_k / α₀) ^ b := Real.rpow_le_rpow_of_exponent_le (by linarith) hb_ge1

/-- When $C_k = 2(k + 2)$ and $b = k b_0$ with $k \ge 2$, $b_0 \ge 1$, and $0 < \alpha_0 \le 1$,
we unconditionally have $\delta_0 < 1 / 2$ (even when $K = 0$). -/
lemma deltaZero_lt_half (K : ℕ) {k : ℕ} (hk : 2 ≤ k) {b₀ α₀ : ℝ} (hb₀ : 1 ≤ b₀)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) :
    deltaZero K (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀ < 1 / 2 := by
  rw [deltaZero_def, Additive.bklmDelta_def]
  have hX := (rpow_neg_ge_eight hk hb₀ hα₀_pos hα₀_le).trans (iterate_exp_ge_arg K _)
  have h8exp : (2 : ℝ) < Real.exp 8 := by
    have := two_pow_lt_exp_nat (n := 8) (by omega); norm_num at this ⊢; linarith
  calc Real.exp (-Nat.iterate Real.exp K ((α₀ / (2 * ((k : ℝ) + 2))) ^ (-((k : ℝ) * b₀))))
      ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 8)⁻¹ := Real.exp_neg 8
    _ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h8exp
    _ = 1 / 2 := by norm_num

/-- Comparison $\delta_0 \le \mathrm{bklmDelta}(K, b_0, \varepsilon_0(k, \alpha_0))$ for
$C_k = 2(k + 2)$ and $b = k b_0$. -/
lemma deltaZero_le_bklmDelta_epsZero (K : ℕ) {k : ℕ} (hk : 2 ≤ k) {b₀ α₀ : ℝ} (hb₀ : 1 ≤ b₀)
    (hα₀_pos : 0 < α₀) :
    deltaZero K (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀ ≤
      Additive.bklmDelta K b₀ (epsZero k α₀) := by
  rw [deltaZero_def, Additive.bklmDelta_def, Additive.bklmDelta_def, Real.exp_le_exp,
    neg_le_neg_iff]
  refine iterate_exp_mono_arg K ?_
  let C_k : ℝ := 2 * ((k : ℝ) + 2)
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hCk_pos : 0 < C_k := by dsimp [C_k]; positivity
  have hCk_ge8 : (8 : ℝ) ≤ C_k := by dsimp [C_k]; linarith
  have hdenom_le : 2 * ((2 : ℝ) ^ k - 1) ≤ C_k ^ k := by
    have h1 : 2 * ((2 : ℝ) ^ k - 1) ≤ (2 : ℝ) ^ (k + 1) := by rw [pow_succ']; linarith
    have h2 : (2 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ k := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) k))
  have h_eps_ge : (α₀ / C_k) ^ k ≤ epsZero k α₀ := by
    rw [epsZero_def, div_pow]
    have hpow_pos : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by norm_num) hk)
    exact div_le_div_of_nonneg_left (pow_nonneg hα₀_pos.le k) (by linarith) hdenom_le
  have hpow_pos : 0 < (α₀ / C_k) ^ k := pow_pos (div_pos hα₀_pos hCk_pos) k
  have hrpow_le : (epsZero k α₀) ^ (-b₀) ≤ ((α₀ / C_k) ^ k) ^ (-b₀) :=
    Real.rpow_le_rpow_of_nonpos hpow_pos h_eps_ge (by linarith)
  have hrpow_eq : ((α₀ / C_k) ^ k) ^ (-b₀) = (α₀ / C_k) ^ (-((k : ℝ) * b₀)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hα₀_pos hCk_pos).le]; congr 1; ring
  rwa [hrpow_eq] at hrpow_le

/-- Dimension-step parameter $d = \max\{2, \lceil \delta_0^{-1} \log(2/\delta_0) \rceil\}$
(`\eqref{e;d0N}`). -/
noncomputable def paramD (δ₀ : ℝ) : ℕ :=
  max 2 ⌈(1 / δ₀) * Real.log (2 / δ₀)⌉₊

/-- Unfolding formula for `paramD`. -/
lemma paramD_def (δ₀ : ℝ) : paramD δ₀ = max 2 ⌈(1 / δ₀) * Real.log (2 / δ₀)⌉₊ := by
  simp [paramD]

/-- Lower bound $2 \le d$. -/
lemma two_le_paramD (δ₀ : ℝ) : 2 ≤ paramD δ₀ := by
  rw [paramD_def]; exact le_max_left _ _

/-- Lower bound $\frac{1}{\delta_0} \log \frac{2}{\delta_0} \le d$. -/
lemma inv_mul_log_le_paramD (δ₀ : ℝ) : (1 / δ₀) * Real.log (2 / δ₀) ≤ (paramD δ₀ : ℝ) := by
  rw [paramD_def]; exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)

/-- Upper bound $d \le 2 \delta_0^{-2}$ whenever $0 < \delta_0 < 1 / 2$. -/
lemma paramD_le_two_mul_inv_sq {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2) :
    (paramD δ₀ : ℝ) ≤ 2 * (1 / δ₀) ^ 2 := by
  rw [paramD_def]
  have hinv_ge2 : (2 : ℝ) < 1 / δ₀ := (lt_div_iff₀ hδ₀_pos).mpr (by linarith)
  have h2_le : ((2 : ℕ) : ℝ) ≤ 2 * (1 / δ₀) ^ 2 := by
    have hsq : 1 ≤ (1 / δ₀) ^ 2 := by nlinarith
    push_cast; linarith
  have hceil_le : (⌈(1 / δ₀) * Real.log (2 / δ₀)⌉₊ : ℝ) ≤ 2 * (1 / δ₀) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (2 / δ₀) :=
      Real.log_nonneg ((le_div_iff₀ hδ₀_pos).mpr (by linarith))
    have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg (one_div_pos.mpr hδ₀_pos).le hlog_nn)
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hδ₀_pos)
    have hmul : (1 / δ₀) * Real.log (2 / δ₀) ≤ (1 / δ₀) * (2 / δ₀ - 1) :=
      mul_le_mul_of_nonneg_left hlog_le (one_div_pos.mpr hδ₀_pos).le
    have hid : (1 / δ₀) * (2 / δ₀ - 1) = 2 * (1 / δ₀) ^ 2 - 1 / δ₀ := by ring
    linarith
  exact_mod_cast max_le h2_le hceil_le

/-- Dimension threshold
$N(\alpha_0) = \max\{\lceil 2d^2 \log(32/\delta_0) \rceil,
\lceil \log_2(\alpha_0^{1-k}) \rceil + 1\}$ (`\eqref{e;d0N}`). -/
noncomputable def paramN (k : ℕ) (α₀ δ₀ : ℝ) (d : ℕ) : ℕ :=
  max ⌈2 * (d : ℝ) ^ 2 * Real.log (32 / δ₀)⌉₊ (⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ + 1)

/-- Unfolding formula for `paramN`. -/
lemma paramN_def (k : ℕ) (α₀ δ₀ : ℝ) (d : ℕ) :
    paramN k α₀ δ₀ d =
      max ⌈2 * (d : ℝ) ^ 2 * Real.log (32 / δ₀)⌉₊ (⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ + 1) := by
  simp [paramN]

private lemma ceil_logb_add_one_le_Ck_div {k : ℕ} (hk : 2 ≤ k) {α₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) :
    (⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ + 1 : ℝ) ≤ (2 * ((k : ℝ) + 2)) / α₀ := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpow_ge1 : 1 ≤ α₀ ^ (1 - (k : ℝ)) := by
    rw [show (1 - (k : ℝ)) = -((k : ℝ) - 1) by ring, Real.rpow_neg hα₀_pos.le,
      ← Real.inv_rpow hα₀_pos.le]
    exact Real.one_le_rpow ((one_le_inv₀ hα₀_pos).mpr hα₀_le) (by linarith)
  have hceil_lt := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hpow_ge1)
  have hlogb_eq : Real.logb 2 (α₀ ^ (1 - (k : ℝ))) =
      ((k : ℝ) - 1) * Real.log α₀⁻¹ / Real.log 2 := by
    rw [Real.logb, show (1 - (k : ℝ)) = -((k : ℝ) - 1) by ring, Real.rpow_neg hα₀_pos.le,
      ← Real.inv_rpow hα₀_pos.le, Real.log_rpow (inv_pos.mpr hα₀_pos)]
  have hlog_inv : Real.log α₀⁻¹ ≤ 1 / α₀ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hα₀_pos); linarith [one_div α₀]
  have hlog2_pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  have hdiv_log2 : Real.log α₀⁻¹ / Real.log 2 ≤ 2 * (1 / α₀) := by
    rw [div_le_iff₀ hlog2_pos]
    have h2 : 1 ≤ 2 * Real.log 2 := by linarith [half_lt_log_two]
    calc Real.log α₀⁻¹ ≤ 1 / α₀ := hlog_inv
      _ = (1 / α₀) * 1 := (mul_one _).symm
      _ ≤ (1 / α₀) * (2 * Real.log 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (1 / α₀) * Real.log 2 := by ring
  have hdiv_nn : 0 ≤ Real.log α₀⁻¹ / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hα₀_pos).mpr hα₀_le)) hlog2_pos.le
  have hlogb_le : Real.logb 2 (α₀ ^ (1 - (k : ℝ))) ≤ 2 * (k : ℝ) / α₀ := by
    rw [hlogb_eq, mul_div_assoc]
    calc ((k : ℝ) - 1) * (Real.log α₀⁻¹ / Real.log 2)
        ≤ (k : ℝ) * (2 * (1 / α₀)) := mul_le_mul (by linarith) hdiv_log2 hdiv_nn (by positivity)
      _ = 2 * (k : ℝ) / α₀ := by ring
  have h2_le : (2 : ℝ) ≤ 2 / α₀ := (le_div_iff₀ hα₀_pos).mpr (by linarith)
  have h_sum : (⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ : ℝ) + 1 ≤ 2 * (k : ℝ) / α₀ + 2 / α₀ := by
    linarith
  exact h_sum.trans (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hα₀_pos.le)

end Parameters


/-! ### Density Increment (`Lemma \ref{l;increment}`) -/

section DensityIncrement

private lemma epsZero_le_corr_of_paramN {k n : ℕ} (hk : 2 ≤ k) {α₀ α : ℝ}
    (hα₀_pos : 0 < α₀) (hα : α₀ ≤ α)
    (hn : ⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ + 1 ≤ n) :
    epsZero k α₀ ≤ α ^ k / ((2 : ℝ) ^ k - 1) - α / ((2 : ℝ) ^ n * ((2 : ℝ) ^ k - 1)) := by
  have hn_pos : 1 ≤ n := by omega
  have hlogb_le : Real.logb 2 (α₀ ^ (1 - (k : ℝ))) ≤ ((n - 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : ⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ ≤ n - 1))
  have hpow_pos : 0 < α₀ ^ (1 - (k : ℝ)) := Real.rpow_pos_of_pos hα₀_pos _
  have hpow_le_two : α₀ ^ (1 - (k : ℝ)) ≤ (2 : ℝ) ^ (n - 1) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlogb_le
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hpow_pos, Real.rpow_natCast] at h1
  have hα_pos : 0 < α := hα₀_pos.trans_le hα
  have h_exp_nonpos : (1 : ℝ) - k ≤ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hα_div_le : α / α ^ k ≤ (2 : ℝ) ^ (n - 1) := by
    have hsub : α ^ (1 - (k : ℝ)) = α / α ^ k := by
      rw [Real.rpow_sub hα_pos, Real.rpow_one, Real.rpow_natCast]
    exact hsub ▸ (Real.rpow_le_rpow_of_nonpos hα₀_pos hα h_exp_nonpos).trans hpow_le_two
  have h2n_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ ((n - 1) + 1) := by congr 1; omega
      _ = 2 * (2 : ℝ) ^ (n - 1) := pow_succ' 2 (n - 1)
  have h_term_le : α / (2 : ℝ) ^ n ≤ α ^ k / 2 := by
    have h_pos1 : 0 < (2 : ℝ) ^ n := by positivity
    rw [div_le_div_iff₀ h_pos1 (by norm_num)]
    calc α * 2 = (α / α ^ k) * (2 * α ^ k) := by
          have : α ^ k ≠ 0 := pow_ne_zero k hα_pos.ne'; field_simp [this]
      _ ≤ (2 : ℝ) ^ (n - 1) * (2 * α ^ k) := by gcongr
      _ = α ^ k * (2 * (2 : ℝ) ^ (n - 1)) := by ring
      _ = α ^ k * (2 : ℝ) ^ n := by rw [← h2n_eq]
  have h_diff_ge : α₀ ^ k / 2 ≤ α ^ k - α / (2 : ℝ) ^ n := by
    have h1 : α₀ ^ k ≤ α ^ k := pow_le_pow_left₀ hα₀_pos.le hα k; linarith
  have hden_pos : 0 < (2 : ℝ) ^ k - 1 := by
    have : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by norm_num) hk)
    linarith
  rw [epsZero_def]
  have h_eq1 : α ^ k / ((2 : ℝ) ^ k - 1) - α / ((2 : ℝ) ^ n * ((2 : ℝ) ^ k - 1)) =
      (α ^ k - α / (2 : ℝ) ^ n) / ((2 : ℝ) ^ k - 1) := by rw [sub_div, div_div]
  have h_eq2 : α₀ ^ k / (2 * ((2 : ℝ) ^ k - 1)) = (α₀ ^ k / 2) / ((2 : ℝ) ^ k - 1) := by
    field_simp [hden_pos.ne']
  rw [h_eq1, h_eq2]
  exact div_le_div_of_nonneg_right h_diff_ge hden_pos.le

private lemma exp_bound_of_paramN {d n : ℕ} (hd : 2 ≤ d) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hn : ⌈2 * (d : ℝ) ^ 2 * Real.log (32 / δ₀)⌉₊ ≤ n) :
    16 * Real.exp (-(n : ℝ) / (2 * (d : ℝ) ^ 2)) ≤ δ₀ / 2 := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) ^ 2 := by positivity
  have h_ceil : 2 * (d : ℝ) ^ 2 * Real.log (32 / δ₀) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h_div : Real.log (32 / δ₀) ≤ (n : ℝ) / (2 * (d : ℝ) ^ 2) :=
    (le_div_iff₀ hd_pos).mpr (by linarith)
  have h_neg : -(n : ℝ) / (2 * (d : ℝ) ^ 2) ≤ Real.log (δ₀ / 32) := by
    rw [neg_div, Real.log_div hδ₀_pos.ne' (by norm_num),
      Real.log_div (by norm_num) hδ₀_pos.ne'] at *
    linarith
  have h_exp : Real.exp (-(n : ℝ) / (2 * (d : ℝ) ^ 2)) ≤ δ₀ / 32 := by
    calc Real.exp (-(n : ℝ) / (2 * (d : ℝ) ^ 2))
        ≤ Real.exp (Real.log (δ₀ / 32)) := Real.exp_le_exp.mpr h_neg
      _ = δ₀ / 32 := Real.exp_log (by positivity)
  linarith

/-- **Lemma (`l;increment`)**: Under `Additive.BKLMAbelianEmbeddingInverseHypothesis`, for any
$k \ge 2$ and prime $p \ge P_k$, there exist BKLM parameters $K_0 \le k^{C_0 k}$ and $b_0 \ge 1$
(depending only on $k$ and $p$) such that for any $0 < \alpha_0 \le 1$, any subset
$A \subseteq \mathbb{F}_p^n$ containing no valid $k$-tuple with density $|A|/p^n \ge \alpha_0$
and $n \ge N(\alpha_0)$ admits a coordinate subset $S$ of size $|S| \ge n / (2d)$ and a frozen
assignment $u \in \mathbb{F}_p^{S^c}$ whose fiber $A_{\bar S \to u}$ has density at least
$|A|/p^n + \delta_0 / 32$. -/
theorem density_increment
    (hBKLM : Additive.BKLMAbelianEmbeddingInverseHypothesis.{0}) :
    ∃ C₀ : ℕ, ∀ (k : ℕ), 2 ≤ k →
      ∃ K₀ : ℕ, K₀ ≤ k ^ (C₀ * k) ∧
        ∀ (p : ℕ) (hp : Nat.Prime p), have : NeZero p := ⟨hp.ne_zero⟩; paramP k ≤ p →
          ∃ b₀ : ℝ, 1 ≤ b₀ ∧
            ∀ (α₀ : ℝ), 0 < α₀ → α₀ ≤ 1 →
              let C_k : ℝ := 2 * ((k : ℝ) + 2)
              let b : ℝ := (k : ℝ) * b₀
              let δ₀ : ℝ := deltaZero K₀ C_k b α₀
              let d : ℕ := paramD δ₀
              ∀ (n : ℕ) (A : Finset (Fin n → ZMod p)),
                (¬ ∃ x, IsValidKTuple k (paramM k) A x) →
                α₀ ≤ (A.card : ℝ) / (p : ℝ) ^ n →
                paramN k α₀ δ₀ d ≤ n →
                ∃ (S : Finset (Fin n)) (u : {i : Fin n // i ∉ S} → ZMod p),
                  (n : ℝ) / (2 * (d : ℝ)) ≤ (S.card : ℝ) ∧
                  ((A.card : ℝ) / (p : ℝ) ^ n) + δ₀ / 32 ≤
                    ((fiberA A S u).card : ℝ) / (p : ℝ) ^ S.card := by
  obtain ⟨C₀, hAll⟩ := noiseStability_gt_of_allDimensions.{0} hBKLM
  refine ⟨C₀, fun k hk ↦ ?_⟩
  obtain ⟨K₀, hK₀_bnd, hK₀⟩ := hAll k (by omega)
  refine ⟨K₀, hK₀_bnd hk, fun p hp hpP ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hM2 : 2 ≤ paramM k := two_le_paramM k
  have hpM : paramM k < p := (paramM_lt_paramP hk).trans_le hpP
  let γ : ℝ := 1 / (2 * (p : ℝ) * ((paramM k : ℝ) - 1))
  have hγ_pos : 0 < γ := by
    have hm1 : (1 : ℝ) ≤ (paramM k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ paramM k := by exact_mod_cast hM2
      linarith
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    dsimp [γ]; positivity
  obtain ⟨b₀, hb₀, hb₀_spec⟩ := hK₀ γ hγ_pos
  refine ⟨b₀, hb₀, fun α₀ hα₀_pos hα₀_le ↦ ?_⟩
  intro C_k b δ₀ d n A hA hα hn
  have hδ₀_pos : 0 < δ₀ := deltaZero_pos K₀ C_k b α₀
  have hδ₀_half : δ₀ < 1 / 2 := deltaZero_lt_half K₀ hk hb₀ hα₀_pos hα₀_le
  have hδ₀_le_bklm : δ₀ ≤ Additive.bklmDelta K₀ b₀ (epsZero k α₀) :=
    deltaZero_le_bklmDelta_epsZero K₀ hk hb₀ hα₀_pos
  have heps₀ : 0 < epsZero k α₀ := epsZero_pos hk hα₀_pos
  have hn1 : ⌈2 * (d : ℝ) ^ 2 * Real.log (32 / δ₀)⌉₊ ≤ n :=
    (le_max_left _ _).trans (paramN_def k α₀ δ₀ d ▸ hn)
  have hn2 : ⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ + 1 ≤ n :=
    (le_max_right _ _).trans (paramN_def k α₀ δ₀ d ▸ hn)
  have hcorr_lower := epsZero_le_corr_of_paramN hk hα₀_pos hα hn2
  obtain ⟨j, f, hfj, hf_bnd, hf_corr⟩ :=
    exists_balanced_correlation_of_no_validKTuple hk hM2 hpM A hA
  have h_all_bnd : ∀ i x, ‖f i x‖ ≤ 1 := fun i x ↦ by
    by_cases hij : i = j
    · subst hij; rw [hfj]; exact norm_balancedIndicator_le_one A x
    · exact hf_bnd i hij x
  have h_eps_corr := hcorr_lower.trans hf_corr
  have hp_gt : max (paramM k) (quantP (k - 1)) < p :=
    max_lt hpM ((quantP_lt_paramP k).trans_le hpP)
  have hno : ¬ Additive.AdmitsNontrivialAbelianEmbedding
      (progDist k (paramM k) p hM2).support :=
    noAbelianEmbeddings_progDist_of_two_le hk le_rfl hp hp_gt hM2
  have hatom : ∀ x ∈ (progDist k (paramM k) p hM2).support,
      γ ≤ (progDist k (paramM k) p hM2 x).toReal := fun x hx ↦
    atom_ge_of_mem_support_progDist hk hM2 hpM hx
  have hstab_bklm := hb₀_spec (epsZero k α₀) heps₀ (fun _ ↦ ZMod p)
    (progDist k (paramM k) p hM2) hno hatom n f h_all_bnd h_eps_corr j
  rw [map_eval_progDist hM2 j] at hstab_bklm
  have hstab_mono := noiseStability_mono (uniformZModPMF p)
    (Additive.one_sub_bklmDelta_nonneg K₀ b₀ (epsZero k α₀) heps₀.le)
    (Additive.one_sub_bklmDelta_le_one K₀ b₀ (epsZero k α₀))
    (sub_nonneg.mpr (le_trans hδ₀_half.le (by norm_num))) (sub_le_self _ hδ₀_pos.le)
    (by linarith) (f j)
  have hstab_delta : δ₀ < noiseStability (uniformZModPMF p)
      (sub_nonneg.mpr (le_trans hδ₀_half.le (by norm_num)))
      (sub_le_self _ hδ₀_pos.le) (f j) :=
    hδ₀_le_bklm.trans_lt (hstab_bklm.trans_le hstab_mono)
  let ind : (Fin n → ZMod p) → ℝ := fun x ↦ if x ∈ A then 1 else 0
  have hind01 : ∀ x, ind x = 0 ∨ ind x = 1 := fun x ↦ by dsimp [ind]; split_ifs <;> simp
  have hindC : (fun x ↦ (ind x : ℂ)) = fun x ↦ if x ∈ A then (1 : ℂ) else 0 := by
    ext x; dsimp [ind]; split_ifs <;> simp
  have hfj_ind : f j = fun x ↦ (ind x : ℂ) -
      pmfExpectC (prodPMF fun _ : Fin n ↦ uniformZModPMF p) (fun y ↦ (ind y : ℂ)) := by
    ext x; rw [hfj, hindC, pmfExpectC_uniformZModPMF_indicator A]; dsimp [ind]; split_ifs <;> simp
  rw [hfj_ind] at hstab_delta
  have hW := lowWeight_ge_of_noiseStability_gt (uniformZModPMF p) hδ₀_pos hδ₀_half
    ind hind01 hstab_delta (inv_mul_log_le_paramD δ₀)
  have hd2 : 2 ≤ d := two_le_paramD δ₀
  have hn_exp := exp_bound_of_paramN hd2 hδ₀_pos hn1
  obtain ⟨S, u, hS_card, hS_exp⟩ := exists_coordRestriction_expect_ge (uniformZModPMF p)
    ind hind01 hd2 (by positivity : 0 < δ₀ / 2) hW hn_exp
  refine ⟨S, u, hS_card, ?_⟩
  rw [hindC, pmfExpectC_uniformZModPMF_indicator A, Complex.ofReal_re,
    ← fiberA_density A S u] at hS_exp
  linarith

end DensityIncrement


/-! ### Iterated Density Increment and Main Theorem (`Theorem \ref{main thm}`) -/

section MainTheorem

private lemma density_le_one {p n : ℕ} [NeZero p] (A : Finset (Fin n → ZMod p)) :
    (A.card : ℝ) / (p : ℝ) ^ n ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos p)) n
  have h_le : (A.card : ℝ) ≤ (p : ℝ) ^ n := by
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ A)
  exact (div_le_one hp_pos).mpr h_le

private lemma exists_small_fiber_of_no_validKTuple {k p : ℕ} [NeZero p]
    {α₀ δ₀ : ℝ} {d : ℕ} (hα₀_pos : 0 < α₀) (hδ₀_pos : 0 < δ₀) (hd : 2 ≤ d)
    (hStep : ∀ (n' : ℕ) (A' : Finset (Fin n' → ZMod p)),
      (¬ ∃ x, IsValidKTuple k (paramM k) A' x) →
      α₀ ≤ (A'.card : ℝ) / (p : ℝ) ^ n' → paramN k α₀ δ₀ d ≤ n' →
      ∃ (S : Finset (Fin n')) (u : {i : Fin n' // i ∉ S} → ZMod p),
        (n' : ℝ) / (2 * (d : ℝ)) ≤ (S.card : ℝ) ∧
        ((A'.card : ℝ) / (p : ℝ) ^ n') + δ₀ / 32 ≤
          ((fiberA A' S u).card : ℝ) / (p : ℝ) ^ S.card)
    {n : ℕ} (A : Finset (Fin n → ZMod p))
    (hA : ¬ ∃ x, IsValidKTuple k (paramM k) A x)
    (hα : α₀ ≤ (A.card : ℝ) / (p : ℝ) ^ n) :
    ∃ (j : ℕ) (n' : ℕ), j ≤ Nat.floor (32 / δ₀) ∧ n' < paramN k α₀ δ₀ d ∧
      (n : ℝ) ≤ (2 * (d : ℝ)) ^ j * (n' : ℝ) := by
  let J : ℕ := Nat.floor (32 / δ₀)
  have h_ind : ∀ (r j n' : ℕ) (A' : Finset (Fin n' → ZMod p)),
      j + r = J + 1 → (¬ ∃ x, IsValidKTuple k (paramM k) A' x) →
      (n : ℝ) ≤ (2 * (d : ℝ)) ^ j * (n' : ℝ) →
      α₀ + (j : ℝ) * (δ₀ / 32) ≤ (A'.card : ℝ) / (p : ℝ) ^ n' →
      ∃ (j' n'' : ℕ), j' ≤ J ∧ n'' < paramN k α₀ δ₀ d ∧
        (n : ℝ) ≤ (2 * (d : ℝ)) ^ j' * (n'' : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro j n' A' hjr _ _ hdens
      have hj_gt : 32 / δ₀ < (j : ℝ) := by
        rw [show j = J + 1 by omega]; exact_mod_cast Nat.lt_floor_add_one (32 / δ₀)
      have hmul_gt : 1 < (j : ℝ) * (δ₀ / 32) := by
        calc (1 : ℝ) = (32 / δ₀) * (δ₀ / 32) := by field_simp [hδ₀_pos.ne']
          _ < (j : ℝ) * (δ₀ / 32) := by gcongr
      have hle1 : (A'.card : ℝ) / (p : ℝ) ^ n' ≤ 1 := density_le_one A'
      linarith
    | succ r ih =>
      intro j n' A' hjr hA' hn_bnd hdens
      by_cases hlt : n' < paramN k α₀ δ₀ d
      · exact ⟨j, n', by omega, hlt, hn_bnd⟩
      · have hα₀_le' : α₀ ≤ (A'.card : ℝ) / (p : ℝ) ^ n' := by
          have hj_nn : 0 ≤ (j : ℝ) * (δ₀ / 32) := by positivity
          linarith
        obtain ⟨S, u, hS_card, hS_dens⟩ :=
          hStep n' A' hA' hα₀_le' (Nat.le_of_not_lt hlt)
        have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
        have hn'_le : (n' : ℝ) ≤ 2 * (d : ℝ) * (S.card : ℝ) := by
          linarith [(div_le_iff₀ hd_pos).mp hS_card]
        have hn_next : (n : ℝ) ≤ (2 * (d : ℝ)) ^ (j + 1) * (S.card : ℝ) := by
          calc (n : ℝ) ≤ (2 * (d : ℝ)) ^ j * (n' : ℝ) := hn_bnd
            _ ≤ (2 * (d : ℝ)) ^ j * (2 * (d : ℝ) * (S.card : ℝ)) := by gcongr
            _ = (2 * (d : ℝ)) ^ (j + 1) * (S.card : ℝ) := by rw [pow_succ]; ring
        have h_fib_dens : α₀ + ((j + 1 : ℕ) : ℝ) * (δ₀ / 32) ≤
            ((fiberFin A' S u).card : ℝ) / (p : ℝ) ^ S.card := by
          rw [card_fiberFin A' S u]; push_cast; linarith
        exact ih (j + 1) S.card (fiberFin A' S u) (by omega)
          (no_validKTuple_fiber A' hA' S u) hn_next h_fib_dens
  exact h_ind (J + 1) 0 n A (by omega) hA (by simp) (by simpa using hα)

private lemma two_mul_d_pow_mul_paramN_lt (K₀ : ℕ) {k n n' j : ℕ} (hk : 2 ≤ k)
    {b₀ α₀ : ℝ} (hb₀ : 1 ≤ b₀) (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1)
    (hj : j ≤ Nat.floor (32 / deltaZero K₀ (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀))
    (hn' : n' < paramN k α₀ (deltaZero K₀ (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀)
      (paramD (deltaZero K₀ (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀)))
    (hn : (n : ℝ) ≤
      (2 * (paramD (deltaZero K₀ (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀) : ℝ)) ^ j *
        (n' : ℝ)) :
    (n : ℝ) < Nat.iterate Real.exp (K₀ + 2)
      (((9 * (2 * ((k : ℝ) + 2))) / α₀) ^ ((k : ℝ) * b₀)) := by
  let C_k : ℝ := 2 * ((k : ℝ) + 2)
  let b : ℝ := (k : ℝ) * b₀
  let δ₀ : ℝ := deltaZero K₀ C_k b α₀
  let d : ℕ := paramD δ₀
  have hδ₀_pos : 0 < δ₀ := deltaZero_pos K₀ C_k b α₀
  have hδ₀_half : δ₀ < 1 / 2 := deltaZero_lt_half K₀ hk hb₀ hα₀_pos hα₀_le
  have hd2 : 2 ≤ d := two_le_paramD δ₀
  have hx₀_ge8 : (8 : ℝ) ≤ (α₀ / C_k) ^ (-b) := rpow_neg_ge_eight hk hb₀ hα₀_pos hα₀_le
  let x₀ : ℝ := (α₀ / C_k) ^ (-b)
  let X : ℝ := Nat.iterate Real.exp K₀ x₀
  have hX_ge8 : (8 : ℝ) ≤ X := hx₀_ge8.trans (iterate_exp_ge_arg K₀ x₀)
  let U : ℝ := δ₀⁻¹
  have hU_eq : U = Real.exp X := by
    dsimp [U, δ₀, X, x₀]; rw [deltaZero_def, Additive.bklmDelta_def, Real.exp_neg, inv_inv]
  have hU_gt256 : (256 : ℝ) < U := by
    have h28 := two_pow_lt_exp_nat (n := 8) (by omega)
    have hle : Real.exp 8 ≤ U := by rw [hU_eq]; exact Real.exp_le_exp.mpr (by linarith)
    norm_num at h28; linarith
  have hU_ge4 : (4 : ℝ) ≤ U := by linarith
  have hU_ge1 : (1 : ℝ) ≤ U := by linarith
  have hd_le : (d : ℝ) ≤ 2 * U ^ 2 := by
    have h := paramD_le_two_mul_inv_sq hδ₀_pos hδ₀_half
    rwa [one_div] at h
  have hU_pow (m : ℕ) : U ^ m = Real.exp ((m : ℝ) * X) := by
    rw [hU_eq, ← Real.exp_nat_mul]
  have h2d_le : 2 * (d : ℝ) ≤ Real.exp (3 * X) := by
    calc 2 * (d : ℝ) ≤ 4 * U ^ 2 := by linarith
      _ ≤ U * U ^ 2 := mul_le_mul_of_nonneg_right hU_ge4 (sq_nonneg U)
      _ = U ^ 3 := by ring
      _ = Real.exp (3 * X) := by simpa using hU_pow 3
  have hCk_pos : 0 < C_k := by dsimp [C_k]; positivity
  have hx₀_eq : x₀ = (C_k / α₀) ^ b := by
    dsimp [x₀]; rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hb_ge1 : 1 ≤ b := by dsimp [b]; nlinarith
  have hCk_div_le : C_k / α₀ ≤ x₀ := by
    have hge1 : 1 ≤ C_k / α₀ := (le_div_iff₀ hα₀_pos).mpr (by dsimp [C_k]; linarith)
    rw [hx₀_eq]
    calc C_k / α₀ = (C_k / α₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (C_k / α₀) ^ b := Real.rpow_le_rpow_of_exponent_le hge1 hb_ge1
  have hparamN_le : (paramN k α₀ δ₀ d : ℝ) ≤ Real.exp (6 * X) := by
    have hb1_le : (⌈2 * (d : ℝ) ^ 2 * Real.log (32 / δ₀)⌉₊ : ℝ) ≤ 256 * U ^ 5 := by
      have hlog_nn : 0 ≤ Real.log (32 / δ₀) :=
        Real.log_nonneg ((le_div_iff₀ hδ₀_pos).mpr (by linarith))
      have hceil_lt :=
        Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ 2 * (d : ℝ) ^ 2) hlog_nn)
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 32) hδ₀_pos)
      have h32_eq : 32 / δ₀ = 32 * U := by dsimp [U]; ring
      have h2d2_le : 2 * (d : ℝ) ^ 2 ≤ 8 * U ^ 4 := by
        have hsq : (d : ℝ) ^ 2 ≤ (2 * U ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 2
        linarith
      have h1_le_8U4 : 1 ≤ 8 * U ^ 4 := by
        have : (1 : ℝ) ≤ U ^ 4 := one_le_pow₀ hU_ge1
        linarith
      have hprod : 2 * (d : ℝ) ^ 2 * Real.log (32 * U) ≤ 8 * U ^ 4 * (32 * U - 1) := by
        rw [← h32_eq]; exact mul_le_mul h2d2_le hlog_le hlog_nn (by positivity)
      rw [h32_eq] at hceil_lt ⊢; nlinarith
    have hb2_le : (⌈Real.logb 2 (α₀ ^ (1 - (k : ℝ)))⌉₊ + 1 : ℝ) ≤ 256 * U ^ 5 := by
      have h1 := ceil_logb_add_one_le_Ck_div hk hα₀_pos hα₀_le
      have h2 : C_k / α₀ ≤ U := hCk_div_le.trans ((iterate_exp_ge_arg K₀ x₀).trans (by
        rw [hU_eq]; linarith [Real.add_one_le_exp X]))
      have hU5 : U ≤ U ^ 5 := le_self_pow₀ hU_ge1 (by norm_num)
      linarith
    have hmax_le : (paramN k α₀ δ₀ d : ℝ) ≤ 256 * U ^ 5 := by
      rw [paramN_def, Nat.cast_max]; exact max_le hb1_le (by exact_mod_cast hb2_le)
    calc (paramN k α₀ δ₀ d : ℝ) ≤ 256 * U ^ 5 := hmax_le
      _ ≤ U * U ^ 5 := mul_le_mul_of_nonneg_right hU_gt256.le (pow_nonneg (by positivity) 5)
      _ = U ^ 6 := by ring
      _ = Real.exp (6 * X) := by simpa using hU_pow 6
  have hj_le : (j : ℝ) ≤ 32 * U := by
    change j ≤ Nat.floor (32 / δ₀) at hj
    have h1 : (j : ℝ) ≤ 32 / δ₀ :=
      (by exact_mod_cast hj : (j : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    linarith [show 32 / δ₀ = 32 * U by dsimp [U]; ring]
  have h2d_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hpow_le : (2 * (d : ℝ)) ^ j ≤ Real.exp (96 * U * X) := by
    rw [← Real.rpow_natCast]
    calc (2 * (d : ℝ)) ^ (j : ℝ)
        ≤ (2 * (d : ℝ)) ^ (32 * U) := Real.rpow_le_rpow_of_exponent_le h2d_ge1 hj_le
      _ ≤ (Real.exp (3 * X)) ^ (32 * U) :=
          Real.rpow_le_rpow (by positivity) h2d_le (by positivity)
      _ = Real.exp (96 * U * X) := by rw [← Real.exp_mul]; congr 1; ring
  have hn_lt_prod : (n : ℝ) < Real.exp (96 * U * X + 6 * X) := by
    change n' < paramN k α₀ δ₀ d at hn'
    have hn'_real : (n' : ℝ) < (paramN k α₀ δ₀ d : ℝ) := by exact_mod_cast hn'
    calc (n : ℝ) ≤ (2 * (d : ℝ)) ^ j * (n' : ℝ) := hn
      _ < (2 * (d : ℝ)) ^ j * (paramN k α₀ δ₀ d : ℝ) :=
          mul_lt_mul_of_pos_left hn'_real (by positivity)
      _ ≤ Real.exp (96 * U * X) * Real.exp (6 * X) :=
          mul_le_mul hpow_le hparamN_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (96 * U * X + 6 * X) := (Real.exp_add _ _).symm
  have hX_le_U : X ≤ U := by rw [hU_eq]; linarith [Real.add_one_le_exp X]
  have h102_le_exp7 : (102 : ℝ) ≤ Real.exp 7 := by
    have h27 := two_pow_lt_exp_nat (n := 7) (by omega); norm_num at h27; linarith
  have hexp_inner : 96 * U * X + 6 * X ≤ Real.exp (2 * X + 7) := by
    have hU2 : U ^ 2 = Real.exp (2 * X) := by simpa using hU_pow 2
    calc 96 * U * X + 6 * X
        ≤ 96 * U * U + 6 * (U * U) := by
          have := mul_le_mul_of_nonneg_left hX_le_U (by positivity : 0 ≤ 96 * U); nlinarith
      _ = 102 * U ^ 2 := by ring
      _ ≤ Real.exp 7 * Real.exp (2 * X) := by
          rw [← hU2]; exact mul_le_mul_of_nonneg_right h102_le_exp7 (sq_nonneg U)
      _ = Real.exp (2 * X + 7) := by rw [← Real.exp_add, add_comm]
  have h2X7 : 2 * X + 7 ≤ Nat.iterate Real.exp K₀ (((9 * C_k) / α₀) ^ b) := by
    have h9_le : (9 : ℝ) * x₀ ≤ ((9 * C_k) / α₀) ^ b := by
      rw [hx₀_eq, show (9 * C_k) / α₀ = 9 * (C_k / α₀) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      have h9b : (9 : ℝ) ≤ (9 : ℝ) ^ b := by
        calc (9 : ℝ) = (9 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 9).symm
          _ ≤ (9 : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_ge1
      exact mul_le_mul_of_nonneg_right h9b (Real.rpow_nonneg (by positivity) b)
    cases K₀ with
    | zero =>
      change 2 * x₀ + 7 ≤ ((9 * C_k) / α₀) ^ b
      exact (by linarith : 2 * x₀ + 7 ≤ 9 * x₀).trans h9_le
    | succ m =>
      let Y : ℝ := Nat.iterate Real.exp m x₀
      have hY_ge8 : (8 : ℝ) ≤ Y := hx₀_ge8.trans (iterate_exp_ge_arg m x₀)
      have hX_succ : X = Real.exp Y := Function.iterate_succ_apply' Real.exp m x₀
      have h7_le : (7 : ℝ) ≤ Real.exp Y := by
        have h28 := two_pow_lt_exp_nat (n := 8) (by omega); norm_num at h28
        exact (by linarith : (7 : ℝ) ≤ Real.exp 8).trans (Real.exp_le_exp.mpr hY_ge8)
      have h3_le : (3 : ℝ) ≤ Real.exp 2 := by
        have h22 := two_pow_lt_exp_nat (n := 2) (by omega); norm_num at h22; linarith
      have h_step : 2 * X + 7 ≤ Real.exp (2 + Y) := by
        rw [hX_succ]
        calc 2 * Real.exp Y + 7 ≤ 3 * Real.exp Y := by linarith
          _ ≤ Real.exp 2 * Real.exp Y := mul_le_mul_of_nonneg_right h3_le (Real.exp_pos Y).le
          _ = Real.exp (2 + Y) := (Real.exp_add 2 Y).symm
      have h_add : 2 + Y ≤ Nat.iterate Real.exp m (((9 * C_k) / α₀) ^ b) :=
        (add_iterate_exp_le m (by norm_num) (by linarith)).trans
          (iterate_exp_mono_arg m ((by linarith : 2 + x₀ ≤ 9 * x₀).trans h9_le))
      rw [Function.iterate_succ_apply']
      exact h_step.trans (Real.exp_le_exp.mpr h_add)
  have h_final : Real.exp (96 * U * X + 6 * X) ≤
      Nat.iterate Real.exp (K₀ + 2) (((9 * C_k) / α₀) ^ b) := by
    rw [show K₀ + 2 = (K₀ + 1) + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact Real.exp_le_exp.mpr (hexp_inner.trans (Real.exp_le_exp.mpr h2X7))
  exact hn_lt_prod.trans_le h_final

/-- Quantitative bound before logarithm inversion: under
`Additive.BKLMAbelianEmbeddingInverseHypothesis`, for $k \ge 2$ and prime $p \ge P_k$, if
$A \subseteq \mathbb{F}_p^n$ has positive density $\alpha_0 = |A|/p^n > 0$ and no valid
$k$-tuple, then $n < \exp^{(K_0 + 2)}(((9 C_k) / \alpha_0)^b)$ where $C_k = 2(k + 2)$ and
$b = k b_0$. -/
theorem restrictedPolyProg_density_bound_params
    (hBKLM : Additive.BKLMAbelianEmbeddingInverseHypothesis.{0}) :
    ∃ C₀ : ℕ, ∀ (k : ℕ), 2 ≤ k →
      ∃ K₀ : ℕ, K₀ ≤ k ^ (C₀ * k) ∧
        ∀ (p : ℕ), Nat.Prime p → paramP k ≤ p →
          ∃ b₀ : ℝ, 1 ≤ b₀ ∧
            ∀ (n : ℕ) (A : Finset (Fin n → ZMod p)),
              (¬ ∃ x, IsValidKTuple k (paramM k) A x) →
              0 < (A.card : ℝ) / (p : ℝ) ^ n →
              (n : ℝ) < Nat.iterate Real.exp (K₀ + 2)
                (((9 * (2 * ((k : ℝ) + 2))) / ((A.card : ℝ) / (p : ℝ) ^ n)) ^
                  ((k : ℝ) * b₀)) := by
  obtain ⟨C₀, hInc⟩ := density_increment hBKLM
  refine ⟨C₀, fun k hk ↦ ?_⟩
  obtain ⟨K₀, hK₀_bnd, hInc_k⟩ := hInc k hk
  refine ⟨K₀, hK₀_bnd, fun p hp hpP ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b₀, hb₀, hInc_p⟩ := hInc_k p hp hpP
  refine ⟨b₀, hb₀, fun n A hA hα₀_pos ↦ ?_⟩
  let α₀ : ℝ := (A.card : ℝ) / (p : ℝ) ^ n
  have hα₀_le : α₀ ≤ 1 := density_le_one A
  let δ₀ : ℝ := deltaZero K₀ (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀
  obtain ⟨j, n', hj, hn', hn_bnd⟩ := exists_small_fiber_of_no_validKTuple hα₀_pos
    (deltaZero_pos K₀ (2 * ((k : ℝ) + 2)) ((k : ℝ) * b₀) α₀) (two_le_paramD δ₀)
    (hInc_p α₀ hα₀_pos hα₀_le) A hA le_rfl
  exact two_mul_d_pow_mul_paramN_lt K₀ hk hb₀ hα₀_pos hα₀_le hj hn' hn_bnd

private lemma iterate_log_lt_of_lt_iterate_exp :
    ∀ (K : ℕ) {x y : ℝ}, Nat.iterate Real.exp K 1 < y →
      y < Nat.iterate Real.exp K x → Nat.iterate Real.log K y < x
  | 0, _, _, _, hyx => by simpa using hyx
  | K + 1, x, y, h1y, hyx => by
    rw [Function.iterate_succ_apply'] at h1y hyx
    have hexp_pos : 0 < Real.exp (Nat.iterate Real.exp K 1) := Real.exp_pos _
    have h1log : Nat.iterate Real.exp K 1 < Real.log y := by
      rw [← Real.log_exp (Nat.iterate Real.exp K 1)]; exact Real.log_lt_log hexp_pos h1y
    have hlogx : Real.log y < Nat.iterate Real.exp K x := by
      rw [← Real.log_exp (Nat.iterate Real.exp K x)]
      exact Real.log_lt_log (hexp_pos.trans h1y) hyx
    rw [Function.iterate_succ_apply]
    exact iterate_log_lt_of_lt_iterate_exp K h1log hlogx

private lemma one_lt_iterate_log_of_iterate_exp_one_lt :
    ∀ (K : ℕ) {y : ℝ}, Nat.iterate Real.exp K 1 < y → 1 < Nat.iterate Real.log K y
  | 0, _, h1y => by simpa using h1y
  | K + 1, y, h1y => by
    rw [Function.iterate_succ_apply'] at h1y
    have hexp_pos : 0 < Real.exp (Nat.iterate Real.exp K 1) := Real.exp_pos _
    have h1log : Nat.iterate Real.exp K 1 < Real.log y := by
      rw [← Real.log_exp (Nat.iterate Real.exp K 1)]; exact Real.log_lt_log hexp_pos h1y
    rw [Function.iterate_succ_apply]
    exact one_lt_iterate_log_of_iterate_exp_one_lt K h1log

/-- **Theorem (`main thm`)**: Assuming `Additive.BKLMAbelianEmbeddingInverseHypothesis`, for
every $k \ge 2$ there exist parameters $M = \exp(O(k \log k))$,
$P = \exp(\exp(O(k^2 \log k)))$, and $K = k^{O(k)}$ such that for every prime $p \ge P$, there
exist $C, c > 0$ depending only on $k$ and $p$ such that every subset
$A \subseteq \mathbb{F}_p^n$ with $n > \exp^{(K)}(1)$ and
$|A|/p^n \ge C / (\log^{(K)} n)^c$ contains a nontrivial restricted $k$-term polynomial
progression $x, x + P_1(y), \dots, x + P_{k-1}(y)$ with $y \in Y^n \setminus \{\vec{0}\}$ whose
$k$ points are pairwise distinct. -/
theorem restrictedPolyProg_density_bound
    (hBKLM : Additive.BKLMAbelianEmbeddingInverseHypothesis.{0}) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ C₀ : ℕ, ∀ (k : ℕ), 2 ≤ k →
      ∃ (M P K : ℕ), 2 ≤ M ∧ (M : ℝ) ≤ Real.exp (c₁ * (k : ℝ) * Real.log k) ∧
        (P : ℝ) ≤ Real.exp (Real.exp (c₂ * (k : ℝ) ^ 2 * Real.log k)) ∧
        K ≤ k ^ (C₀ * k) ∧
        ∀ (p : ℕ), Nat.Prime p → P ≤ p →
          ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
            ∀ (n : ℕ), Nat.iterate Real.exp K 1 < (n : ℝ) →
              ∀ (A : Finset (Fin n → ZMod p)),
                C / (Nat.iterate Real.log K (n : ℝ)) ^ c ≤ (A.card : ℝ) / (p : ℝ) ^ n →
                HasRestrictedPolyProg k M A ∧
                  (∀ x y, y ∈ restrictedStepSet p M n → y ≠ 0 →
                    (∀ j : Fin k, x + polyStep j y ∈ A) →
                    Function.Injective fun j : Fin k ↦ x + polyStep j y) := by
  obtain ⟨c₁, hc₁, hM_growth⟩ := paramM_growth
  obtain ⟨c₂, hc₂, hP_growth⟩ := paramP_growth
  obtain ⟨C₀, hParams⟩ := restrictedPolyProg_density_bound_params hBKLM
  refine ⟨c₁, c₂, hc₁, hc₂, C₀ + 1, fun k hk ↦ ?_⟩
  obtain ⟨K₀, hK₀_bnd, hParams_k⟩ := hParams k hk
  refine ⟨paramM k, paramP k, K₀ + 2, two_le_paramM k, hM_growth k hk, hP_growth k hk, ?_, ?_⟩
  · have h_add : K₀ + 2 ≤ k ^ (C₀ * k) + 2 := Nat.add_le_add_right hK₀_bnd 2
    have hkk : 4 ≤ k ^ k :=
      (by norm_num : 4 ≤ 2 ^ 2).trans
        ((Nat.pow_le_pow_left hk 2).trans (Nat.pow_le_pow_right (by omega) hk))
    by_cases hC0 : C₀ = 0
    · subst hC0; rw [zero_mul, pow_zero] at h_add; rw [zero_add, one_mul]; omega
    · have hpow_ge : 2 ≤ k ^ (C₀ * k) :=
        hk.trans (Nat.le_self_pow (Nat.mul_ne_zero hC0 (by omega)) k)
      calc K₀ + 2 ≤ k ^ (C₀ * k) + k ^ (C₀ * k) := by omega
        _ = 2 * k ^ (C₀ * k) := by ring
        _ ≤ k * k ^ (C₀ * k) := Nat.mul_le_mul_right _ hk
        _ = k ^ (C₀ * k + 1) := (pow_succ' k (C₀ * k)).symm
        _ ≤ k ^ ((C₀ + 1) * k) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  · intro p hp hpP
    obtain ⟨b₀, hb₀, hParams_p⟩ := hParams_k p hp hpP
    let C : ℝ := 9 * (2 * ((k : ℝ) + 2))
    let b : ℝ := (k : ℝ) * b₀
    let c : ℝ := 1 / b
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hb_ne : b ≠ 0 := by dsimp [b]; positivity
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hc_pos : 0 < c := by dsimp [c]; positivity
    refine ⟨C, c, hC_pos, hc_pos, fun n hn A hA_dens ↦ ?_⟩
    refine ⟨?_, fun x y hy hy0 _ ↦ distinct_points_of_restrictedPolyProg (two_le_paramM k)
      ((paramM_pow_lt_paramP k).trans_le hpP) x hy hy0⟩
    by_contra hnoProg
    have hnoTuple : ¬ ∃ x, IsValidKTuple k (paramM k) A x :=
      (hasRestrictedPolyProg_iff_exists_isValidKTuple hk A).not.mp hnoProg
    let L : ℝ := Nat.iterate Real.log (K₀ + 2) (n : ℝ)
    have hL_gt1 : 1 < L := one_lt_iterate_log_of_iterate_exp_one_lt (K₀ + 2) hn
    have hLc_pos : 0 < L ^ c := Real.rpow_pos_of_pos (by linarith) c
    have hα₀_pos : 0 < (A.card : ℝ) / (p : ℝ) ^ n := by
      have : 0 < C / L ^ c := div_pos hC_pos hLc_pos; linarith
    have hn_lt := hParams_p n A hnoTuple hα₀_pos
    have hL_lt := iterate_log_lt_of_lt_iterate_exp (K₀ + 2) hn hn_lt
    have hLc_lt : L ^ c < C / ((A.card : ℝ) / (p : ℝ) ^ n) := by
      have h1 := Real.rpow_lt_rpow (by linarith) hL_lt hc_pos
      rwa [← Real.rpow_mul (by positivity), show b * c = 1 by dsimp [c]; field_simp [hb_ne],
        Real.rpow_one] at h1
    have h_mul1 := (lt_div_iff₀ hα₀_pos).mp hLc_lt
    have h_mul2 := (div_le_iff₀ hLc_pos).mp hA_dens
    linarith

private lemma lt_iterate_log_of_iterate_exp_lt :
    ∀ (K : ℕ) {x y : ℝ}, 1 ≤ x → Nat.iterate Real.exp K x < y → x < Nat.iterate Real.log K y
  | 0, _, _, _, hxy => by simpa using hxy
  | K + 1, x, y, hx1, hxy => by
    rw [Function.iterate_succ_apply'] at hxy
    have hexp_pos : 0 < Real.exp (Nat.iterate Real.exp K x) := Real.exp_pos _
    have hlog : Nat.iterate Real.exp K x < Real.log y := by
      rw [← Real.log_exp (Nat.iterate Real.exp K x)]; exact Real.log_lt_log hexp_pos hxy
    rw [Function.iterate_succ_apply]
    exact lt_iterate_log_of_iterate_exp_lt K hx1 hlog

/-- For any prime $p$, tower height $K \in \mathbb{N}$, and constants $C, c > 0$, there exist
dimension $n \ge 2$ exceeding $\exp^{(K)}(1)$ and $A = \mathbb{F}_p^n$ satisfying
$C / (\log^{(K)} n)^c \le |A|/p^n$. -/
theorem exists_univ_witness_for_prime (p K : ℕ) (hp : Nat.Prime p) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) :
    ∃ (n : ℕ) (A : Finset (Fin n → ZMod p)),
      2 ≤ n ∧ Nat.iterate Real.exp K 1 < (n : ℝ) ∧
      C / (Nat.iterate Real.log K (n : ℝ)) ^ c ≤ (A.card : ℝ) / (p : ℝ) ^ n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let X : ℝ := max 1 (C ^ (1 / c))
  have hX_ge1 : 1 ≤ X := le_max_left 1 _
  have hX_pos : 0 < X := by positivity
  let n : ℕ := Nat.floor (Nat.iterate Real.exp K X) + 2
  have h_lt_n : Nat.iterate Real.exp K X < (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Nat.iterate Real.exp K X)
    have h2 : (Nat.floor (Nat.iterate Real.exp K X) : ℝ) + 1 ≤ (n : ℝ) := by
      dsimp [n]; push_cast; linarith
    exact h1.trans_le h2
  have h1_lt_n : Nat.iterate Real.exp K 1 < (n : ℝ) :=
    (iterate_exp_mono_arg K hX_ge1).trans_lt h_lt_n
  have hX_lt_log := lt_iterate_log_of_iterate_exp_lt K hX_ge1 h_lt_n
  have hC_lt_logc : C < (Nat.iterate Real.log K (n : ℝ)) ^ c := by
    have hpow := Real.rpow_lt_rpow (by positivity) ((le_max_right 1 _).trans_lt hX_lt_log) hc
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hc.ne', Real.rpow_one] at hpow
  have hdiv_le : C / (Nat.iterate Real.log K (n : ℝ)) ^ c ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos (hX_pos.trans hX_lt_log) c)).mpr hC_lt_logc.le
  have huniv_dens : ((Finset.univ : Finset (Fin n → ZMod p)).card : ℝ) / (p : ℝ) ^ n = 1 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp.pos) n
    simp [Fintype.card_fin, ZMod.card, hp_pos.ne']
  refine ⟨n, Finset.univ, by omega, h1_lt_n, ?_⟩
  linarith [hdiv_le, huniv_dens]

/-- Unconditional non-vacuity helper: for any thresholds $P, K \in \mathbb{N}$ and constants
$C, c > 0$, there exist a prime $p \ge P$, dimension $n \ge 2$ exceeding $\exp^{(K)}(1)$, and
$A = \mathbb{F}_p^n$ satisfying the density hypothesis $C / (\log^{(K)} n)^c \le |A|/p^n$. -/
theorem exists_large_prime_and_univ_witness (P K : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ (p n : ℕ) (A : Finset (Fin n → ZMod p)),
      Nat.Prime p ∧ P ≤ p ∧ 2 ≤ n ∧
      Nat.iterate Real.exp K 1 < (n : ℝ) ∧
      C / (Nat.iterate Real.log K (n : ℝ)) ^ c ≤ (A.card : ℝ) / (p : ℝ) ^ n := by
  obtain ⟨p, hpP, hp⟩ := Nat.exists_infinite_primes P
  obtain ⟨n, A, hn2, h1n, hdens⟩ := exists_univ_witness_for_prime p K hp hC hc
  exact ⟨p, n, A, hp, hpP, hn2, h1n, hdens⟩

/-- Joint non-vacuity check for `restrictedPolyProg_density_bound`: for every $k \ge 2$, the
inner prime, dimension, and density hypotheses are simultaneously inhabited by a nontrivial
finite-field space $\mathbb{F}_p^n$ ($p \ge P$, $n \ge 2$) and subset $A = \mathbb{F}_p^n$,
yielding `HasRestrictedPolyProg k M A`. -/
theorem exists_nonvacuous_restrictedPolyProg_density_bound
    (hBKLM : Additive.BKLMAbelianEmbeddingInverseHypothesis.{0}) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ C₀ : ℕ, ∀ (k : ℕ), 2 ≤ k →
      ∃ (M P K : ℕ), 2 ≤ M ∧ (M : ℝ) ≤ Real.exp (c₁ * (k : ℝ) * Real.log k) ∧
        (P : ℝ) ≤ Real.exp (Real.exp (c₂ * (k : ℝ) ^ 2 * Real.log k)) ∧
        K ≤ k ^ (C₀ * k) ∧
        ∃ (p : ℕ) (C c : ℝ) (n : ℕ) (A : Finset (Fin n → ZMod p)),
          Nat.Prime p ∧ P ≤ p ∧ 0 < C ∧ 0 < c ∧ 2 ≤ n ∧
          Nat.iterate Real.exp K 1 < (n : ℝ) ∧
          C / (Nat.iterate Real.log K (n : ℝ)) ^ c ≤ (A.card : ℝ) / (p : ℝ) ^ n ∧
          HasRestrictedPolyProg k M A := by
  obtain ⟨c₁, c₂, hc₁, hc₂, C₀, hMain⟩ := restrictedPolyProg_density_bound hBKLM
  refine ⟨c₁, c₂, hc₁, hc₂, C₀, fun k hk ↦ ?_⟩
  obtain ⟨M, P, K, hM2, hM_g, hP_g, hK_b, hMain_k⟩ := hMain k hk
  refine ⟨M, P, K, hM2, hM_g, hP_g, hK_b, ?_⟩
  obtain ⟨p, hpP, hp⟩ := Nat.exists_infinite_primes P
  obtain ⟨C, c, hC, hc, hMain_p⟩ := hMain_k p hp hpP
  obtain ⟨n, A, hn2, h1n, hdens⟩ := exists_univ_witness_for_prime p K hp hC hc
  exact ⟨p, C, c, n, A, hp, hpP, hC, hc, hn2, h1n, hdens, (hMain_p n h1n A hdens).1⟩

end MainTheorem

end Papers.arxiv_2610_12831
