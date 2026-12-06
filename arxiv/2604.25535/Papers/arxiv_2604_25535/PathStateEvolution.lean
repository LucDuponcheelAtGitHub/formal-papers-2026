module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_25535.PathRowLaws

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# State Evolution for Path-of-Indices Polynomial Iterates

Uniform single-spin cavity perturbations (Equation (21)), uniform $L^2$ conditional-variance
concentration, uniform $L^b$ row-weighted pseudo-Lipschitz concentration, and Proposition 13
(Equation (20)) for the path-of-indices polynomial iterates $\check{x}^l_{(A)}$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_25535.tendsto_sup_cxIter_remove_sq`: uniform $L^2$ single-spin cavity
  removal bound (Equation (21)).
- `Papers.arxiv_2604_25535.tendsto_sup_condVar_sub_cqIter_sq`: uniform $L^2$ convergence of
  `cxCondVar` to `cqIter`.
- `Papers.arxiv_2604_25535.prop_AMP1_weighted`: uniform $L^b$ concentration for general
  $\ell^1$-bounded, vanishing-$\ell^\infty$ weight vectors.
- `Papers.arxiv_2604_25535.tendsto_sup_row_weighted_cxIter_pl`: uniform $L^b$ convergence of
  row-weighted pseudo-Lipschitz sums with weights $s_{ir}$.
- `Papers.arxiv_2604_25535.tendsto_cxIter_weighted_pl`, `prop_AMP1`: **Proposition 13**
  (Equation (20)) state-evolution convergence over growing spin sets.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3,
  Proposition 13 (`arxiv.tex`,
  lines 1323--1546).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Uniform single-spin cavity removal (Equation (21)) -/

/-- Uniform $L^2$ stability of $\varphi(\check{x}^l_{(B), r})$ under cavity perturbation,
controlled by the square root of the $L^2$ difference of $\check{x}^l_{(B), r}$. -/
theorem integral_pl_sub_sq_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ) {φ : ℝ → ℝ}
    (hφ : IsPseudoLipschitz φ) (l : ℕ) :
    ∃ C ≥ 0, ∀ (n : ℕ), 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → Matrix (Fin n) (Fin n) ℝ),
        IsSKMatrix t (S n) P W → ∀ (B₁ B₂ : Finset (Fin n)) (r : Fin n),
          Integrable (fun ω ↦ (φ (cxIter f (W ω) l B₁ r) - φ (cxIter f (W ω) l B₂ r)) ^ 2) P ∧
            ∫ ω, (φ (cxIter f (W ω) l B₁ r) - φ (cxIter f (W ω) l B₂ r)) ^ 2 ∂P ≤
              C * Real.sqrt (∫ ω, (cxIter f (W ω) l B₁ r - cxIter f (W ω) l B₂ r) ^ 2 ∂P) := by
  obtain ⟨_, Cφ, hCφ, a, _, hlip⟩ := isPseudoLipschitz_iff.mp hφ
  obtain ⟨M1, _, hbd1⟩ := exists_integral_cxIter_even_pow_le hK ht f l 1
  obtain ⟨M2, _, hbd2⟩ := exists_integral_cxIter_even_pow_le hK ht f l 2
  obtain ⟨M8a, _, hbd8a⟩ := exists_integral_cxIter_even_pow_le hK ht f l (4 * a)
  let V_bd : ℝ := 16 * M2 + 6561 * (1 + 2 * M8a)
  let C : ℝ := Cφ ^ 2 * Real.sqrt V_bd + 1
  refine ⟨C, by positivity, fun n hn Ω _ P W hW B₁ B₂ r ↦ ?_⟩
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨h1_1, _⟩ := hbd1 n hn P W hW B₁ r; obtain ⟨h1_2, _⟩ := hbd1 n hn P W hW B₂ r
  obtain ⟨h2_1, hle2_1⟩ := hbd2 n hn P W hW B₁ r; obtain ⟨h2_2, hle2_2⟩ := hbd2 n hn P W hW B₂ r
  obtain ⟨h8a_1, hle8a_1⟩ := hbd8a n hn P W hW B₁ r
  obtain ⟨h8a_2, hle8a_2⟩ := hbd8a n hn P W hW B₂ r
  let X₁ : Ω → ℝ := fun ω ↦ cxIter f (W ω) l B₁ r
  let X₂ : Ω → ℝ := fun ω ↦ cxIter f (W ω) l B₂ r
  let u : Ω → ℝ := fun ω ↦ |X₁ ω - X₂ ω|
  let v : Ω → ℝ := fun ω ↦ |X₁ ω - X₂ ω| * (1 + |X₁ ω| ^ a + |X₂ ω| ^ a) ^ 2
  have hX₁_m : AEStronglyMeasurable X₁ P :=
    ((measurable_cxIter f l B₁ r).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
  have hX₂_m : AEStronglyMeasurable X₂ P :=
    ((measurable_cxIter f l B₂ r).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
  have hu_m : AEStronglyMeasurable u P :=
    continuous_abs.comp_aestronglyMeasurable (hX₁_m.sub hX₂_m)
  have hu2 : Integrable (fun ω ↦ u ω ^ 2) P :=
    ((h1_1.add h1_2).const_mul 2).mono' (hu_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change |X₁ ω - X₂ ω| ^ 2 ≤ 2 * (X₁ ω ^ (2 * 1) + X₂ ω ^ (2 * 1))
      rw [sq_abs, mul_one]; linarith [sq_nonneg (X₁ ω + X₂ ω)])
  have hint_8 := (h2_1.add h2_2).const_mul 8
  have hint_6561 := (((integrable_const 1).add h8a_1).add h8a_2).const_mul 6561
  have hdom_v2 : Integrable (fun ω ↦ 8 * (X₁ ω ^ (2 * 2) + X₂ ω ^ (2 * 2)) +
      6561 * (1 + X₁ ω ^ (2 * (4 * a)) + X₂ ω ^ (2 * (4 * a)))) P := hint_8.add hint_6561
  have hv_le : ∀ ω, v ω ^ 2 ≤ 8 * (X₁ ω ^ (2 * 2) + X₂ ω ^ (2 * 2)) +
      6561 * (1 + X₁ ω ^ (2 * (4 * a)) + X₂ ω ^ (2 * (4 * a))) := fun ω ↦ by
    have hv_eq : v ω ^ 2 = (X₁ ω - X₂ ω) ^ 2 * (1 + |X₁ ω| ^ a + |X₂ ω| ^ a) ^ 4 := by
      dsimp [v]; rw [mul_pow, sq_abs, ← pow_mul]
    have hamgm : (X₁ ω - X₂ ω) ^ 2 * (1 + |X₁ ω| ^ a + |X₂ ω| ^ a) ^ 4 ≤
        (X₁ ω - X₂ ω) ^ 4 + (1 + |X₁ ω| ^ a + |X₂ ω| ^ a) ^ 8 := by
      nlinarith [sq_nonneg ((X₁ ω - X₂ ω) ^ 2 - (1 + |X₁ ω| ^ a + |X₂ ω| ^ a) ^ 4),
        mul_nonneg (sq_nonneg (X₁ ω - X₂ ω))
          (pow_nonneg (by positivity : 0 ≤ 1 + |X₁ ω| ^ a + |X₂ ω| ^ a) 4)]
    have h4 : (X₁ ω - X₂ ω) ^ 4 ≤ 8 * (X₁ ω ^ (2 * 2) + X₂ ω ^ (2 * 2)) := by
      have ha : (X₁ ω - X₂ ω) ^ 2 ≤ 2 * (X₁ ω ^ 2 + X₂ ω ^ 2) := by
        linarith [sq_nonneg (X₁ ω + X₂ ω)]
      have hb : (2 * (X₁ ω ^ 2 + X₂ ω ^ 2)) ^ 2 ≤ 8 * (X₁ ω ^ (2 * 2) + X₂ ω ^ (2 * 2)) := by
        nlinarith [sq_nonneg (X₁ ω ^ 2 - X₂ ω ^ 2),
          show X₁ ω ^ (2 * 2) = (X₁ ω ^ 2) ^ 2 by ring,
          show X₂ ω ^ (2 * 2) = (X₂ ω ^ 2) ^ 2 by ring]
      exact (show (X₁ ω - X₂ ω) ^ 4 = ((X₁ ω - X₂ ω) ^ 2) ^ 2 by ring) ▸
        (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans hb
    have h8 : (1 + |X₁ ω| ^ a + |X₂ ω| ^ a) ^ 8 ≤
        6561 * (1 + X₁ ω ^ (2 * (4 * a)) + X₂ ω ^ (2 * (4 * a))) := by
      have hp : ∀ z : ℝ, (|z| ^ a) ^ 8 = z ^ (2 * (4 * a)) := fun z ↦ by
        rw [← pow_mul, show a * 8 = 2 * (4 * a) by ring, pow_mul, sq_abs, ← pow_mul]
      have htri := add_three_pow_le zero_le_one (pow_nonneg (abs_nonneg (X₁ ω)) a)
        (pow_nonneg (abs_nonneg (X₂ ω)) a) 8
      rw [one_pow, hp, hp] at htri
      exact (by norm_num : (3 : ℝ) ^ 8 = 6561) ▸ htri
    exact hv_eq ▸ hamgm.trans (add_le_add h4 h8)
  have hv_m : AEStronglyMeasurable v P := hu_m.mul
    (((aestronglyMeasurable_const.add ((continuous_abs.pow a).comp_aestronglyMeasurable
      hX₁_m)).add ((continuous_abs.pow a).comp_aestronglyMeasurable hX₂_m)).pow 2)
  have hv2 : Integrable (fun ω ↦ v ω ^ 2) P :=
    hdom_v2.mono' (hv_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hv_le ω)
  obtain ⟨huv_int, huv_le⟩ := integrable_and_abs_integral_mul_le hu_m hv_m hu2 hv2
  have hpt : ∀ ω, (φ (X₁ ω) - φ (X₂ ω)) ^ 2 ≤ Cφ ^ 2 * (u ω * v ω) := fun ω ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlip (X₁ ω) (X₂ ω)) 2
    rw [sq_abs] at h1; exact h1.trans_eq (by simp only [u, v]; ring)
  have hint_φ : Integrable (fun ω ↦ (φ (X₁ ω) - φ (X₂ ω)) ^ 2) P :=
    (huv_int.const_mul (Cφ ^ 2)).mono' (((hφ.continuous.comp_aestronglyMeasurable hX₁_m).sub
      (hφ.continuous.comp_aestronglyMeasurable hX₂_m)).pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hint_φ, (integral_mono hint_φ (huv_int.const_mul (Cφ ^ 2)) hpt).trans ?_⟩
  rw [integral_const_mul]
  have hv2_int_le : ∫ ω, v ω ^ 2 ∂P ≤ V_bd := by
    refine (integral_mono hv2 hdom_v2 hv_le).trans ?_
    rw [integral_add (f := fun ω ↦ 8 * (X₁ ω ^ (2 * 2) + X₂ ω ^ (2 * 2)))
        (g := fun ω ↦ 6561 * (1 + X₁ ω ^ (2 * (4 * a)) + X₂ ω ^ (2 * (4 * a))))
        hint_8 hint_6561,
      integral_const_mul,
      integral_add (f := fun ω ↦ X₁ ω ^ (2 * 2)) (g := fun ω ↦ X₂ ω ^ (2 * 2)) h2_1 h2_2,
      integral_const_mul,
      integral_add (f := fun ω ↦ 1 + X₁ ω ^ (2 * (4 * a)))
        (g := fun ω ↦ X₂ ω ^ (2 * (4 * a))) ((integrable_const 1).add h8a_1) h8a_2,
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ X₁ ω ^ (2 * (4 * a)))
        (integrable_const 1) h8a_1,
      integral_const, probReal_univ, one_smul]
    dsimp [V_bd, X₁, X₂]; linarith [hle2_1, hle2_2, hle8a_1, hle8a_2]
  have hu2_eq : ∫ ω, u ω ^ 2 ∂P = ∫ ω, (X₁ ω - X₂ ω) ^ 2 ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [u, sq_abs])
  calc Cφ ^ 2 * ∫ ω, u ω * v ω ∂P
      ≤ Cφ ^ 2 * |∫ ω, u ω * v ω ∂P| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    _ ≤ Cφ ^ 2 * (Real.sqrt (∫ ω, u ω ^ 2 ∂P) * Real.sqrt (∫ ω, v ω ^ 2 ∂P)) :=
        mul_le_mul_of_nonneg_left huv_le (sq_nonneg _)
    _ ≤ Cφ ^ 2 * (Real.sqrt (∫ ω, (X₁ ω - X₂ ω) ^ 2 ∂P) * Real.sqrt V_bd) := by
        rw [hu2_eq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hv2_int_le) (Real.sqrt_nonneg _)) (sq_nonneg _)
    _ ≤ C * Real.sqrt (∫ ω, (X₁ ω - X₂ ω) ^ 2 ∂P) := by
        have := Real.sqrt_nonneg (∫ ω, (X₁ ω - X₂ ω) ^ 2 ∂P)
        dsimp [C]; linarith

/-- Uniform single-spin cavity removal (Equation (21), `arxiv.tex`, lines 1377--1381,
1426--1430, and 1501--1526): uniformly over all $B \subset [n]$, $i \notin B$, and
$r \notin B \cup \{i\}$, $\mathbb{E}[(\check{x}^l_{(B), r} - \check{x}^l_{(B \cup \{i\}), r})^2]
\to 0$ as $n \to \infty$. -/
theorem tendsto_sup_cxIter_remove_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) (l : ℕ) :
    Tendsto (fun n ↦ ⨆ (B : Finset (Fin n)) (i : {i : Fin n // i ∉ B})
      (r : {r : Fin n // r ∉ insert i.1 B}),
        ∫ ω, (cxIter f (W n ω) l B r.1 - cxIter f (W n ω) l (insert i.1 B) r.1) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  rw [isSKMatrixSeq_def] at hW
  induction l with
  | zero => simp only [cxIter_zero, sub_self]; simp
  | succ l ih =>
      obtain ⟨Cφ, hCφ0, hpl⟩ := integral_pl_sub_sq_le hK ht f (Polynomial.isPseudoLipschitz f) l
      obtain ⟨M2, hM20, hmom2⟩ := exists_integral_pl_cxIter_le hK ht f
        ((Polynomial.isPseudoLipschitz f).sq) l
      let ε_sup : ℕ → ℝ := fun n ↦
        ⨆ (B : Finset (Fin n)) (i : {i : Fin n // i ∉ B}) (r : {r : Fin n // r ∉ insert i.1 B}),
          ∫ ω, (cxIter f (W n ω) l B r.1 - cxIter f (W n ω) l (insert i.1 B) r.1) ^ 2 ∂(P n)
      have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
      have hbound_ev : ∀ᶠ n in atTop,
          ⨆ (B : Finset (Fin n)) (i : {i : Fin n // i ∉ B})
            (r : {r : Fin n // r ∉ insert i.1 B}),
            ∫ ω, (cxIter f (W n ω) (l + 1) B r.1 -
              cxIter f (W n ω) (l + 1) (insert i.1 B) r.1) ^ 2 ∂(P n) ≤
              2 * (t * cRow S * Cφ * Real.sqrt (ε_sup n)) + 2 * (t * Cs * (K n)⁻¹ * M2) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hPn : IsProbabilityMeasure (P n) := (hW n hn).isProbabilityMeasure
        have hVP := hK.isVarianceProfile hn
        have hcRow : 0 ≤ cRow S := hK.cRow_nonneg
        have hCs : 0 < Cs := hK.cs_pos
        have hKn_pos : 0 < K n := hK.isSparsityScale.pos hn
        refine Real.iSup_le (fun B ↦ Real.iSup_le (fun i ↦ Real.iSup_le (fun r ↦ ?_)
          (by positivity)) (by positivity)) (by positivity)
        have hr_B : r.1 ∉ B := fun h ↦ r.2 (Finset.mem_insert_of_mem h)
        have hr_iB : r.1 ∉ insert i.1 B := r.2
        have hir_ne : r.1 ≠ i.1 := fun h ↦ hr_iB (h.symm ▸ Finset.mem_insert_self i.1 B)
        let R' : Finset (Fin n) := Finset.univ.filter (· ∉ insert r.1 (insert i.1 B))
        have hrR' : r.1 ∉ R' := by simp [R']
        have hdecomp : ∀ ω, cxIter f (W n ω) (l + 1) B r.1 -
            cxIter f (W n ω) (l + 1) (insert i.1 B) r.1 =
            (∑ s ∈ R', W n ω r.1 s * (f.eval (cxIter f (W n ω) l (insert r.1 B) s) -
              f.eval (cxIter f (W n ω) l (insert i.1 (insert r.1 B)) s))) +
            W n ω r.1 i.1 * f.eval (cxIter f (W n ω) l (insert r.1 B) i.1) := fun ω ↦ by
          rw [cxIter_succ_of_notMem f (W n ω) l hr_B,
            cxIter_succ_of_notMem f (W n ω) l hr_iB]
          have hsub : insert r.1 (insert i.1 B) = insert i.1 (insert r.1 B) :=
            Finset.insert_comm r.1 i.1 B
          have hpart : Finset.univ.filter (· ∉ insert r.1 B) = insert i.1 R' := by
            ext s; simp only [R', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hs : s = i.1
            · subst hs; simp [hir_ne.symm, i.2]
            · simp [hs]
          have hiR' : i.1 ∉ R' := by simp [R']
          have hflt2 : (∑ s ∈ Finset.univ.filter (· ∉ insert r.1 (insert i.1 B)),
              W n ω r.1 s * f.eval (cxIter f (W n ω) l (insert r.1 (insert i.1 B)) s)) =
              ∑ s ∈ R', W n ω r.1 s *
                f.eval (cxIter f (W n ω) l (insert i.1 (insert r.1 B)) s) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hsub]
          rw [hpart, Finset.sum_insert hiR', hflt2, add_sub_assoc, ← Finset.sum_sub_distrib]
          simp only [← mul_sub, add_comm]
        let c₁ : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ := fun s M ↦
          f.eval (cxIter f M l (insert r.1 B) s) -
            f.eval (cxIter f M l (insert i.1 (insert r.1 B)) s)
        have hc₁_m : ∀ s ∈ R', Measurable (c₁ s) := fun s _ ↦
          (f.continuous.measurable.comp (measurable_cxIter f l (insert r.1 B) s)).sub
            (f.continuous.measurable.comp (measurable_cxIter f l (insert i.1 (insert r.1 B)) s))
        have hc₁_off : ∀ s ∈ R', ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
            (∀ a b, a ≠ r.1 → b ≠ r.1 → W₁ a b = W₂ a b) → c₁ s W₁ = c₁ s W₂ := fun s _ _ _ h ↦ by
          dsimp [c₁]
          rw [cxIter_congr_ne_of_mem f h (Finset.mem_insert_self r.1 B) l s,
            cxIter_congr_ne_of_mem f h
              (Finset.mem_insert_of_mem (Finset.mem_insert_self r.1 B)) l s]
        obtain ⟨hχ₁_int, hχ₁_eq⟩ := integral_skMatrix_row_sum_sq ht hVP (hW n hn) hrR'
          hc₁_m hc₁_off fun s _ ↦
            (hpl n hn (P n) (W n) (hW n hn) (insert r.1 B) (insert i.1 (insert r.1 B)) s).1
        let R₂ : Finset (Fin n) := {i.1}
        have hrR₂ : r.1 ∉ R₂ := by simp [R₂, hir_ne]
        obtain ⟨hχ₂_int, hχ₂_eq⟩ := integral_skMatrix_row_sum_sq ht hVP (hW n hn) hrR₂
          (c := fun _ M ↦ f.eval (cxIter f M l (insert r.1 B) i.1))
          (fun _ _ ↦ f.continuous.measurable.comp (measurable_cxIter f l (insert r.1 B) i.1))
          (fun _ _ _ _ h ↦
            congrArg f.eval (cxIter_congr_ne_of_mem f h (Finset.mem_insert_self r.1 B) l i.1))
          (fun _ _ ↦ (hmom2 n hn (P n) (W n) (hW n hn) (insert r.1 B) i.1).1)
        simp only [R₂, Finset.sum_singleton] at hχ₂_int hχ₂_eq
        have hdom_χ₁ : Integrable (fun ω ↦ 2 * (∑ s ∈ R', W n ω r.1 s * c₁ s (W n ω)) ^ 2)
            (P n) := hχ₁_int.const_mul 2
        have hdom_χ₂ : Integrable (fun ω ↦
            2 * (W n ω r.1 i.1 * f.eval (cxIter f (W n ω) l (insert r.1 B) i.1)) ^ 2) (P n) :=
          hχ₂_int.const_mul 2
        have hdom_χ : Integrable (fun ω ↦
            2 * (∑ s ∈ R', W n ω r.1 s * c₁ s (W n ω)) ^ 2 +
            2 * (W n ω r.1 i.1 * f.eval (cxIter f (W n ω) l (insert r.1 B) i.1)) ^ 2) (P n) :=
          hdom_χ₁.add hdom_χ₂
        have hpt_χ : ∀ ω, (cxIter f (W n ω) (l + 1) B r.1 -
            cxIter f (W n ω) (l + 1) (insert i.1 B) r.1) ^ 2 ≤
            2 * (∑ s ∈ R', W n ω r.1 s * c₁ s (W n ω)) ^ 2 +
            2 * (W n ω r.1 i.1 * f.eval (cxIter f (W n ω) l (insert r.1 B) i.1)) ^ 2 := fun ω ↦ by
          rw [hdecomp ω]
          nlinarith [sq_nonneg ((∑ s ∈ R', W n ω r.1 s * c₁ s (W n ω)) -
            W n ω r.1 i.1 * f.eval (cxIter f (W n ω) l (insert r.1 B) i.1))]
        have hsub_int : Integrable (fun ω ↦ (cxIter f (W n ω) (l + 1) B r.1 -
            cxIter f (W n ω) (l + 1) (insert i.1 B) r.1) ^ 2) (P n) :=
          hdom_χ.mono' ((((measurable_cxIter f (l + 1) B r.1).sub
            (measurable_cxIter f (l + 1) (insert i.1 B) r.1)).pow_const 2).comp_aemeasurable
              (hW n hn).aemeasurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_χ ω)
        have hχ₁_le : ∫ ω, (∑ s ∈ R', W n ω r.1 s * c₁ s (W n ω)) ^ 2 ∂(P n) ≤
            t * cRow S * Cφ * Real.sqrt (ε_sup n) := by
          rw [hχ₁_eq]
          have hc₁_le : ∀ s ∈ R', ∫ ω, (c₁ s (W n ω)) ^ 2 ∂(P n) ≤ Cφ * Real.sqrt (ε_sup n) := by
            intro s hs
            have hs_mem : s ∉ insert i.1 (insert r.1 B) := by
              rw [Finset.insert_comm]; exact (Finset.mem_filter.mp hs).2
            have hi_not : i.1 ∉ insert r.1 B := by simp [hir_ne.symm, i.2]
            have hsup : ∫ ω, (cxIter f (W n ω) l (insert r.1 B) s -
                cxIter f (W n ω) l (insert i.1 (insert r.1 B)) s) ^ 2 ∂(P n) ≤ ε_sup n :=
              (le_ciSup (f := fun r' : {r' : Fin n // r' ∉ insert i.1 (insert r.1 B)} ↦
                  ∫ ω, (cxIter f (W n ω) l (insert r.1 B) r'.1 -
                    cxIter f (W n ω) l (insert i.1 (insert r.1 B)) r'.1) ^ 2 ∂(P n))
                (Set.toFinite _).bddAbove (⟨s, hs_mem⟩ :
                  {r' : Fin n // r' ∉ insert i.1 (insert r.1 B)})).trans
                ((le_ciSup (f := fun i' : {i' : Fin n // i' ∉ insert r.1 B} ↦
                    ⨆ (r' : {r' : Fin n // r' ∉ insert i'.1 (insert r.1 B)}),
                      ∫ ω, (cxIter f (W n ω) l (insert r.1 B) r'.1 -
                        cxIter f (W n ω) l (insert i'.1 (insert r.1 B)) r'.1) ^ 2 ∂(P n))
                  (Set.toFinite _).bddAbove (⟨i.1, hi_not⟩ :
                    {i' : Fin n // i' ∉ insert r.1 B})).trans
                  (le_ciSup (f := fun B' : Finset (Fin n) ↦
                    ⨆ (i' : {i' : Fin n // i' ∉ B'}) (r' : {r' : Fin n // r' ∉ insert i'.1 B'}),
                      ∫ ω, (cxIter f (W n ω) l B' r'.1 -
                        cxIter f (W n ω) l (insert i'.1 B') r'.1) ^ 2 ∂(P n))
                    (Set.toFinite _).bddAbove (insert r.1 B)))
            exact (hpl n hn (P n) (W n) (hW n hn) (insert r.1 B)
              (insert i.1 (insert r.1 B)) s).2.trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsup) hCφ0)
          have hrow : ∑ s ∈ R', S n r.1 s ≤ cRow S :=
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R')
              (fun _ _ _ ↦ hVP.nonneg _ _)).trans
              ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg r.1).trans (hK.rowSumNorm_le_cRow hn)))
          calc t * ∑ s ∈ R', S n r.1 s * ∫ ω, (c₁ s (W n ω)) ^ 2 ∂(P n)
              ≤ t * ∑ s ∈ R', S n r.1 s * (Cφ * Real.sqrt (ε_sup n)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦
                  mul_le_mul_of_nonneg_left (hc₁_le s hs) (hVP.nonneg _ _)) ht
            _ = t * (∑ s ∈ R', S n r.1 s) * (Cφ * Real.sqrt (ε_sup n)) := by
                rw [← Finset.sum_mul]; ring
            _ ≤ t * cRow S * (Cφ * Real.sqrt (ε_sup n)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrow ht) (by positivity)
            _ = t * cRow S * Cφ * Real.sqrt (ε_sup n) := by ring
        have hχ₂_le : ∫ ω, (W n ω r.1 i.1 * f.eval (cxIter f (W n ω) l (insert r.1 B) i.1)) ^ 2
            ∂(P n) ≤ t * Cs * (K n)⁻¹ * M2 := by
          rw [hχ₂_eq]
          have hM2_le : ∫ ω, (f.eval (cxIter f (W n ω) l (insert r.1 B) i.1)) ^ 2 ∂(P n) ≤ M2 :=
            (le_abs_self _).trans (abs_integral_le_integral_abs.trans (by
              simpa only [Real.abs_rpow_of_nonneg (sq_nonneg _)] using
                (hmom2 n hn (P n) (W n) (hW n hn) (insert r.1 B) i.1).2))
          calc t * (S n r.1 i.1 * ∫ ω, f.eval (cxIter f (W n ω) l (insert r.1 B) i.1) ^ 2 ∂(P n))
              ≤ t * (Cs * (K n)⁻¹ * M2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hK.entry_le hn r.1 i.1) hM2_le
                  (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) ht
            _ = t * Cs * (K n)⁻¹ * M2 := by ring
        refine (integral_mono hsub_int hdom_χ hpt_χ).trans ?_
        rw [integral_add (f := fun ω ↦ 2 * (∑ s ∈ R', W n ω r.1 s * c₁ s (W n ω)) ^ 2)
            (g := fun ω ↦
              2 * (W n ω r.1 i.1 * f.eval (cxIter f (W n ω) l (insert r.1 B) i.1)) ^ 2)
            hdom_χ₁ hdom_χ₂,
          integral_const_mul, integral_const_mul]
        linarith
      have hrhs_tendsto : Tendsto
          (fun n ↦ 2 * (t * cRow S * Cφ * Real.sqrt (ε_sup n)) + 2 * (t * Cs * (K n)⁻¹ * M2))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ Real.sqrt (ε_sup n)) atTop (𝓝 0) := by
          simpa only [Real.sqrt_zero] using ih.sqrt
        simpa using ((h1.const_mul (t * cRow S * Cφ)).const_mul 2).add
          ((((hK_inv.const_mul (t * Cs)).mul_const M2)).const_mul 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
        (Eventually.of_forall fun n ↦ iSup_nonneg_of_finite fun _ ↦
          iSup_nonneg_of_finite fun _ ↦ iSup_nonneg_of_finite fun _ ↦
            integral_nonneg fun _ ↦ sq_nonneg _)
        hbound_ev

/-! ### Uniform weighted even-moment bounds and mutual-induction lemmas for Proposition 13 -/

private lemma sub_even_pow_le (k : ℕ) (x y : ℝ) :
    (x - y) ^ (2 * k) ≤ 2 ^ (2 * k) * (x ^ (2 * k) + y ^ (2 * k)) := by
  have hmax : |x - y| ≤ 2 * max |x| |y| :=
    (abs_sub x y).trans (by linarith [le_max_left |x| |y|, le_max_right |x| |y|])
  have hpow : (x - y) ^ (2 * k) ≤ 2 ^ (2 * k) * (max |x| |y|) ^ (2 * k) := by
    rw [pow_mul, ← sq_abs (x - y), ← pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hmax _
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
  have hy : 0 ≤ y ^ (2 * k) := by rw [pow_mul]; positivity
  rcases le_total |x| |y| with hle | hle
  · rw [max_eq_right hle, pow_mul, sq_abs, ← pow_mul]; linarith
  · rw [max_eq_left hle, pow_mul, sq_abs, ← pow_mul]; linarith

private lemma measurable_weighted_cxIter_sub_pl {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (φ : ℝ → ℝ) (hφ : IsPseudoLipschitz φ) (l : ℕ) (B : Finset (Fin n))
    (w : Fin n → ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, w i *
      (φ (cxIter f M l B i) - ∫ ξ, φ (Real.sqrt (cqIter t S f l i) * ξ) ∂gaussianReal 0 1)) :=
  measurable_finset_sum_fun Finset.univ fun i _ ↦
    measurable_const.mul ((hφ.measurable.comp (measurable_cxIter f l B i)).sub measurable_const)

/-- Uniform $2m$-th moment boundedness for arbitrary $\ell^1$-bounded weighted sums of
$\varphi(\check{x}^l_{(B), i}) - \mathbb{E}[\varphi(\widecheck{X}^l_i)]$. -/
theorem exists_integral_weighted_cxIter_sub_even_pow_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ)
    {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (l m : ℕ) {Cw : ℝ} (hCw : 0 ≤ Cw) :
    ∃ M ≥ 0, ∀ (n : ℕ), 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → Matrix (Fin n) (Fin n) ℝ),
        IsSKMatrix t (S n) P W → ∀ (B : Finset (Fin n)) (w : Fin n → ℝ),
          (∑ i : Fin n, |w i| ≤ Cw) →
          Integrable (fun ω ↦ (∑ i : Fin n, w i * (φ (cxIter f (W ω) l B i) -
            ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)) ^ (2 * m)) P ∧
          ∫ ω, (∑ i : Fin n, w i * (φ (cxIter f (W ω) l B i) -
            ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ)
              ∂gaussianReal 0 1)) ^ (2 * m) ∂P ≤ M := by
  rcases m with _ | m
  · refine ⟨1, zero_le_one, fun n _ Ω _ P W hW B w _ ↦ ?_⟩
    have : IsProbabilityMeasure P := hW.isProbabilityMeasure; simp
  · obtain ⟨Q, hQ0, hQ⟩ := exists_cqIter_le hK ht f l
    obtain ⟨Cg, hCg, dg, _, hg_bd⟩ := exists_gauss_pl_bound hφ
    let Cμ : ℝ := Cg * (1 + Q ^ dg)
    have hCμ : 0 ≤ Cμ := by positivity
    obtain ⟨Mφ, hMφ, hbd_φ⟩ := exists_integral_pl_cxIter_le hK ht f (hφ.pow (2 * (m + 1))) l
    let MΔ : ℝ := 2 ^ (2 * (m + 1)) * (Mφ + Cμ ^ (2 * (m + 1)))
    have hMΔ : 0 ≤ MΔ := by positivity
    refine ⟨Cw ^ (2 * (m + 1)) * MΔ, by positivity, fun n hn Ω _ P W hW B w hw ↦ ?_⟩
    have : IsProbabilityMeasure P := hW.isProbabilityMeasure
    let μ : Fin n → ℝ := fun i ↦
      ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1
    let Δ : Fin n → Ω → ℝ := fun i ω ↦ φ (cxIter f (W ω) l B i) - μ i
    have hμ_le : ∀ i : Fin n, |μ i| ≤ Cμ := fun i ↦ by
      obtain ⟨hq0, hqQ⟩ := hQ n hn i
      calc |μ i| ≤ Cg * (1 + (cqIter t (S n) f l i) ^ dg) := (hg_bd hq0).2.2
        _ ≤ Cg * (1 + Q ^ dg) := by gcongr
    have hΔ_int : ∀ i : Fin n, Integrable (fun ω ↦ (Δ i ω) ^ (2 * (m + 1))) P ∧
        ∫ ω, (Δ i ω) ^ (2 * (m + 1)) ∂P ≤ MΔ := fun i ↦ by
      obtain ⟨hint_φ, hle_φ⟩ := hbd_φ n hn P W hW B i
      have hdom : Integrable (fun ω ↦ 2 ^ (2 * (m + 1)) *
          (φ (cxIter f (W ω) l B i) ^ (2 * (m + 1)) + (μ i) ^ (2 * (m + 1)))) P :=
        (hint_φ.add (integrable_const _)).const_mul _
      have hΔ_m : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦
          (φ (cxIter f M l B i) - μ i) ^ (2 * (m + 1))) :=
        ((hφ.measurable.comp (measurable_cxIter f l B i)).sub measurable_const).pow_const _
      have hint_Δ : Integrable (fun ω ↦ (Δ i ω) ^ (2 * (m + 1))) P :=
        hdom.mono' (hΔ_m.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]
            exact sub_even_pow_le (m + 1) _ _)
      refine ⟨hint_Δ, (integral_mono hint_Δ hdom fun ω ↦ sub_even_pow_le (m + 1) _ _).trans ?_⟩
      rw [integral_const_mul, integral_add hint_φ (integrable_const _), integral_const,
        probReal_univ, one_smul]
      have h1 : ∫ ω, φ (cxIter f (W ω) l B i) ^ (2 * (m + 1)) ∂P ≤ Mφ :=
        (le_abs_self _).trans (abs_integral_le_integral_abs.trans hle_φ)
      have h2 : (μ i) ^ (2 * (m + 1)) ≤ Cμ ^ (2 * (m + 1)) := by
        rw [pow_mul, ← sq_abs (μ i), ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (hμ_le i) (2 * (m + 1))
      dsimp [MΔ]; gcongr
    obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral Finset.univ
      (f := fun i ω ↦ |w i| * (Δ i ω) ^ (2 * (m + 1)))
      fun i _ ↦ (hΔ_int i).1.const_mul |w i|
    let k : ℕ := 2 * m + 1
    have hk_eq : k + 1 = 2 * (m + 1) := by omega
    let dom : Ω → ℝ := fun ω ↦ Cw ^ k * ∑ i : Fin n, |w i| * (Δ i ω) ^ (2 * (m + 1))
    have hdom_int : Integrable dom P := hsum_int.const_mul _
    have hpt : ∀ ω, (∑ i : Fin n, w i * Δ i ω) ^ (2 * (m + 1)) ≤ dom ω := fun ω ↦ by
      have h1 : (∑ i : Fin n, w i * Δ i ω) ^ (2 * (m + 1)) ≤
          (∑ i : Fin n, |w i| * |Δ i ω|) ^ (2 * (m + 1)) := by
        rw [pow_mul, ← sq_abs (∑ i : Fin n, w i * Δ i ω), ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul])) (2 * (m + 1))
      have h2 : (∑ i : Fin n, |w i| * |Δ i ω|) ^ (k + 1) ≤
          (∑ i : Fin n, |w i|) ^ k * ∑ i : Fin n, |w i| * |Δ i ω| ^ (k + 1) :=
        weighted_sum_pow_succ_le Finset.univ (fun _ _ ↦ abs_nonneg _)
          (fun _ _ ↦ abs_nonneg _) k
      rw [hk_eq] at h2
      have h3 : (∑ i : Fin n, |w i|) ^ k * ∑ i : Fin n, |w i| * |Δ i ω| ^ (2 * (m + 1)) ≤
          dom ω := by
        have heq : ∑ i : Fin n, |w i| * |Δ i ω| ^ (2 * (m + 1)) =
            ∑ i : Fin n, |w i| * (Δ i ω) ^ (2 * (m + 1)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [pow_mul, sq_abs, ← pow_mul]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hw k)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by rw [pow_mul]; positivity))
      exact h1.trans (h2.trans h3)
    have hZ_m : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (∑ i : Fin n, w i * (φ (cxIter f M l B i) - μ i)) ^ (2 * (m + 1))) :=
      (measurable_weighted_cxIter_sub_pl t (S n) f φ hφ l B w).pow_const _
    have hint_Z : Integrable (fun ω ↦ (∑ i : Fin n, w i * Δ i ω) ^ (2 * (m + 1))) P :=
      hdom_int.mono' (hZ_m.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]; exact hpt ω)
    refine ⟨hint_Z, (integral_mono hint_Z hdom_int hpt).trans ?_⟩
    dsimp only [dom]; rw [integral_const_mul, hsum_eq]
    calc Cw ^ k * ∑ i : Fin n, ∫ ω, |w i| * (Δ i ω) ^ (2 * (m + 1)) ∂P
        ≤ Cw ^ k * ∑ i : Fin n, |w i| * MΔ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (hΔ_int i).2 (abs_nonneg _)) (pow_nonneg hCw k)
      _ = Cw ^ k * (∑ i : Fin n, |w i|) * MΔ := by rw [← Finset.sum_mul]; ring
      _ ≤ Cw ^ k * Cw * MΔ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (pow_nonneg hCw k)) hMΔ
      _ = Cw ^ (2 * (m + 1)) * MΔ := by rw [← pow_succ, hk_eq]

/-- Integrability of $|∑_i w_i (\varphi(\check{x}^l_{(B), i}) -
\mathbb{E}\varphi(\widecheck{X}^l_i))|^b$ for every $n > 0$, cavity set $B$, weights $w$, and
$b > 0$. -/
theorem integrable_weighted_cxIter_sub_rpow
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (f : Polynomial ℝ)
    {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (l : ℕ) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrix t (S n) P W) (B : Finset (Fin n)) (w : Fin n → ℝ)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun ω ↦ |∑ i : Fin n, w i * (φ (cxIter f (W ω) l B i) -
      ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)| ^ b) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let m : ℕ := Nat.ceil b + 1
  have hbm : b ≤ (2 * m : ℕ) := by
    dsimp only [m]; push_cast
    linarith [Nat.le_ceil b, (Nat.cast_nonneg (Nat.ceil b) : (0 : ℝ) ≤ Nat.ceil b)]
  obtain ⟨_, _, hbd⟩ := exists_integral_weighted_cxIter_sub_even_pow_le hK ht f hφ l m
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, w i * (φ (cxIter f (W ω) l B i) -
    ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)
  have hZ_m := ((continuous_abs.rpow_const fun _ ↦ Or.inr hb.le).measurable.comp
    (measurable_weighted_cxIter_sub_pl t (S n) f φ hφ l B w)).comp_aemeasurable hW.aemeasurable
  have hdom : Integrable (fun ω ↦ 1 + Z ω ^ (2 * m)) P :=
    (integrable_const 1).add (hbd n hn P W hW B w le_rfl).1
  refine hdom.mono' hZ_m.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hpow : |Z ω| ^ (2 * m) = Z ω ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
  exact (rpow_le_one_add_pow (abs_nonneg (Z ω)) hb.le hbm).trans_eq (by rw [hpow])

private lemma condVar_sub_cqIter_sq_of_weighted
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) (M l : ℕ)
    (hpl_l : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (B : Finset (Fin n)), B.card ≤ M + 1 →
      ∀ (w : Fin n → ℝ), (∑ i : Fin n, |w i| ≤ cRow S) → (∀ i : Fin n, |w i| ≤ Cs * (K n)⁻¹) →
        ∫ ω, |∑ i : Fin n, w i * ((f.eval (cxIter f (W n ω) l B i)) ^ 2 -
          ∫ ξ, (f.eval (Real.sqrt (cqIter t (S n) f l i) * ξ)) ^ 2 ∂gaussianReal 0 1)| ^ (2 : ℝ)
          ∂(P n) < ε) :
    Tendsto (fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ M}) (i : Fin n),
      ∫ ω, (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  rw [isSKMatrixSeq_def] at hW
  have hcRow : 0 ≤ cRow S := hK.cRow_nonneg
  have hCs : 0 < Cs := hK.cs_pos
  let φ₀ : ℝ → ℝ := fun x ↦ (f.eval x) ^ 2
  have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
  have hdet_tend : Tendsto
      (fun n ↦ 2 * (t * ((M : ℝ) + 1) * (Cs * (K n)⁻¹) * |φ₀ 0|) ^ 2) atTop (𝓝 0) := by
    simpa using (((hK_inv.const_mul Cs).const_mul (t * ((M : ℝ) + 1))).mul_const
      |φ₀ 0|).pow 2 |>.const_mul 2
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := ε / (4 * (t ^ 2 + 1))
  have hη : 0 < η := by positivity
  filter_upwards [eventually_gt_atTop 0, hpl_l η hη,
    hdet_tend.eventually (Iio_mem_nhds (half_pos (half_pos hε)))]
    with n hn hpl_n hdet_n
  have hPn : IsProbabilityMeasure (P n) := (hW n hn).isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg_of_finite fun _ ↦
    iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  have h2t : 2 * t ^ 2 * η ≤ ε / 2 := by
    dsimp [η]
    calc 2 * t ^ 2 * (ε / (4 * (t ^ 2 + 1)))
        ≤ 2 * (t ^ 2 + 1) * (ε / (4 * (t ^ 2 + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp; ring
  refine (Real.iSup_le (fun B ↦ Real.iSup_le (fun i ↦ ?_) (by positivity))
    (by positivity)).trans_lt (show 2 * t ^ 2 * η + ε / 4 < ε by linarith)
  let A : Finset (Fin n) := insert i B.1
  have hA_card : A.card ≤ M + 1 := (Finset.card_insert_le i B.1).trans (by omega)
  let μ : Fin n → ℝ := fun r ↦
    ∫ ξ, φ₀ (Real.sqrt (cqIter t (S n) f l r) * ξ) ∂gaussianReal 0 1
  let Δ : Ω n → Fin n → ℝ := fun ω r ↦ φ₀ (cxIter f (W n ω) l A r) - μ r
  let off : ℝ := t * ∑ r ∈ A, S n i r * φ₀ 0
  have hdecomp : ∀ ω, cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i =
      t * (∑ r : Fin n, S n i r * Δ ω r) - off := fun ω ↦ by
    rw [cxCondVar_def, cqIter_succ, cqIterStep_apply]
    have hA_flt : Finset.univ.filter (fun r ↦ ¬ r ∉ A) = A := by ext r; simp
    have hsplit : (∑ r : Fin n, S n i r * Δ ω r) =
        (∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * Δ ω r) +
          ∑ r ∈ A, S n i r * Δ ω r := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (· ∉ A) (fun r ↦ S n i r * Δ ω r)
      rw [hA_flt] at h; exact h.symm
    have hsub1 : ∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * Δ ω r =
        (∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * φ₀ (cxIter f (W n ω) l A r)) -
          ∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * μ r := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp [Δ]; ring
    have hsub2 : ∑ r ∈ A, S n i r * Δ ω r - ∑ r ∈ A, S n i r * φ₀ 0 =
        - ∑ r ∈ A, S n i r * μ r := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r hr ↦ by dsimp [Δ]; rw [cxIter_of_mem f _ l hr]; ring
    have hsplit_μ : (∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * μ r) + ∑ r ∈ A, S n i r * μ r =
        ∑ r : Fin n, S n i r * μ r := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (· ∉ A) (fun r ↦ S n i r * μ r)
      rwa [hA_flt] at h
    have hsum_all : (∑ r : Fin n, S n i r * Δ ω r) - ∑ r ∈ A, S n i r * φ₀ 0 =
        (∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * φ₀ (cxIter f (W n ω) l A r)) -
          ∑ r : Fin n, S n i r * μ r := by
      rw [hsplit, hsub1]; linarith [hsub2, hsplit_μ]
    calc t * ∑ r ∈ Finset.univ.filter (· ∉ insert i B.1),
            S n i r * f.eval (cxIter f (W n ω) l (insert i B.1) r) ^ 2 -
          t * ∑ j : Fin n, S n i j *
            ∫ ξ, f.eval (Real.sqrt (cqIter t (S n) f l j) * ξ) ^ 2 ∂gaussianReal 0 1
        = t * ((∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * φ₀ (cxIter f (W n ω) l A r)) -
            ∑ r : Fin n, S n i r * μ r) := by
          dsimp [φ₀, μ, A]; rw [mul_sub]
      _ = t * ((∑ r : Fin n, S n i r * Δ ω r) - ∑ r ∈ A, S n i r * φ₀ 0) := by rw [← hsum_all]
      _ = t * (∑ r : Fin n, S n i r * Δ ω r) - off := by dsimp [off]; ring
  have hrow_sum : ∑ r : Fin n, |S n i r| ≤ cRow S :=
    (Finset.sum_congr rfl fun r _ ↦ abs_of_nonneg (hVP.nonneg i r)).symm ▸
      (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn)
  have hrow_entry : ∀ r : Fin n, |S n i r| ≤ Cs * (K n)⁻¹ := fun r ↦
    (abs_of_nonneg (hVP.nonneg i r)).symm ▸ hK.entry_le hn i r
  have hw_le := hpl_n A hA_card (S n i) hrow_sum hrow_entry
  have hint_Z2 : Integrable (fun ω ↦ (∑ r : Fin n, S n i r * Δ ω r) ^ 2) (P n) := by
    simpa only [Real.rpow_two, sq_abs] using
      integrable_weighted_cxIter_sub_rpow hK ht f (Polynomial.isPseudoLipschitz f).sq l
        hn (hW n hn) A (S n i) (by norm_num : (0 : ℝ) < 2)
  have hhw_sq : ∫ ω, (∑ r : Fin n, S n i r * Δ ω r) ^ 2 ∂(P n) < η := by
    simpa only [Real.rpow_two, sq_abs] using hw_le
  have hdom1 : Integrable (fun ω ↦ 2 * t ^ 2 * (∑ r : Fin n, S n i r * Δ ω r) ^ 2) (P n) :=
    hint_Z2.const_mul (2 * t ^ 2)
  have hdom2 : Integrable (fun _ : Ω n ↦ 2 * off ^ 2) (P n) := integrable_const _
  have hpt : ∀ ω, (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2 ≤
      2 * t ^ 2 * (∑ r : Fin n, S n i r * Δ ω r) ^ 2 + 2 * off ^ 2 := fun ω ↦ by
    rw [hdecomp ω]; nlinarith [sq_nonneg (t * ∑ r : Fin n, S n i r * Δ ω r + off)]
  have hV_m : AEStronglyMeasurable
      (fun ω ↦ (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2) (P n) :=
    (((measurable_cxCondVar t (S n) f l B.1 i).sub measurable_const).pow_const
      2).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
  have hsub_int : Integrable
      (fun ω ↦ (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2) (P n) :=
    (hdom1.add hdom2).mono' hV_m (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hoff_le : 2 * off ^ 2 ≤ 2 * (t * ((M : ℝ) + 1) * (Cs * (K n)⁻¹) * |φ₀ 0|) ^ 2 := by
    have habs_off : |off| ≤ t * ((M : ℝ) + 1) * (Cs * (K n)⁻¹) * |φ₀ 0| := by
      dsimp [off]; rw [abs_mul, abs_of_nonneg ht]
      calc t * |∑ r ∈ A, S n i r * φ₀ 0|
          ≤ t * ∑ r ∈ A, |S n i r * φ₀ 0| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht
        _ ≤ t * ∑ _r ∈ A, Cs * (K n)⁻¹ * |φ₀ 0| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hrow_entry r) (abs_nonneg _)) ht
        _ = t * (A.card : ℝ) * (Cs * (K n)⁻¹) * |φ₀ 0| := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ t * ((M : ℝ) + 1) * (Cs * (K n)⁻¹) * |φ₀ 0| := by
            have hAc : (A.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hA_card
            gcongr; exact mul_nonneg hCs.le (inv_nonneg.mpr (hK.isSparsityScale.pos hn).le)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_off 2
    rw [sq_abs] at hsq; linarith
  calc ∫ ω, (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2 ∂(P n)
      ≤ ∫ ω, (2 * t ^ 2 * (∑ r : Fin n, S n i r * Δ ω r) ^ 2 + 2 * off ^ 2) ∂(P n) :=
        integral_mono hsub_int (hdom1.add hdom2) hpt
    _ = 2 * t ^ 2 * ∫ ω, (∑ r : Fin n, S n i r * Δ ω r) ^ 2 ∂(P n) + 2 * off ^ 2 := by
        rw [integral_add (f := fun ω ↦ 2 * t ^ 2 * (∑ r : Fin n, S n i r * Δ ω r) ^ 2)
            (g := fun _ ↦ 2 * off ^ 2) hdom1 hdom2,
          integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * t ^ 2 * η + 2 * (t * ((M : ℝ) + 1) * (Cs * (K n)⁻¹) * |φ₀ 0|) ^ 2 := by
        have h1 : 2 * t ^ 2 * ∫ ω, (∑ r : Fin n, S n i r * Δ ω r) ^ 2 ∂(P n) ≤ 2 * t ^ 2 * η :=
          mul_le_mul_of_nonneg_left hhw_sq.le (by positivity)
        linarith
    _ ≤ 2 * t ^ 2 * η + ε / 4 := by linarith [hdet_n]

private lemma condVar_gauss_pl_sub_sq_of_condVar_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (M' l : ℕ)
    (hcond : Tendsto (fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ M'}) (i : Fin n),
      ∫ ω, (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2 ∂(P n))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ M'}) (i : Fin n),
      ∫ ω, (∫ ξ, φ (Real.sqrt (cxCondVar t (S n) f (W n ω) l B.1 i) * ξ) ∂gaussianReal 0 1 -
        ∫ ξ, φ (Real.sqrt (cqIter t (S n) f (l + 1) i) * ξ) ∂gaussianReal 0 1) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  rw [isSKMatrixSeq_def] at hW
  obtain ⟨C₁, hC₁, a, _, hlip_g⟩ := exists_gauss_pl_sub_le hφ
  obtain ⟨Q, hQ0, hQ⟩ := exists_cqIter_le hK ht f (l + 1)
  obtain ⟨M4a, hM4a, hbd_V4a⟩ := exists_integral_cxCondVar_pow_le hK ht f l (4 * a)
  obtain ⟨M2, _, hbd_V2⟩ := exists_integral_cxCondVar_pow_le hK ht f l 2
  obtain ⟨M1, _, hbd_V1⟩ := exists_integral_cxCondVar_pow_le hK ht f l 1
  let K₂ : ℝ := C₁ ^ 4 * 81 * (1 + M4a + Q ^ (4 * a))
  have hK₂ : 0 ≤ K₂ := by positivity
  let gφ : ℝ → ℝ := fun v ↦ ∫ ξ, φ (Real.sqrt v * ξ) ∂gaussianReal 0 1
  have hgφ_m : Measurable gφ :=
    (StronglyMeasurable.integral_prod_right'
      (hφ.measurable.comp ((Real.continuous_sqrt.measurable.comp measurable_fst).mul
        measurable_snd)).stronglyMeasurable).measurable
  let ε_cond : ℕ → ℝ := fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ M'}) (i : Fin n),
    ∫ ω, (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2 ∂(P n)
  have hbound : ∀ᶠ n in atTop,
      ⨆ (B : {B : Finset (Fin n) // B.card ≤ M'}) (i : Fin n),
        ∫ ω, (gφ (cxCondVar t (S n) f (W n ω) l B.1 i) -
          gφ (cqIter t (S n) f (l + 1) i)) ^ 2 ∂(P n) ≤
        Real.sqrt (ε_cond n) * Real.sqrt K₂ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hPn : IsProbabilityMeasure (P n) := (hW n hn).isProbabilityMeasure
    have hVP := hK.isVarianceProfile hn
    refine Real.iSup_le (fun B ↦ Real.iSup_le (fun i ↦ ?_) (by positivity)) (by positivity)
    let V : Ω n → ℝ := fun ω ↦ cxCondVar t (S n) f (W n ω) l B.1 i
    let q : ℝ := cqIter t (S n) f (l + 1) i
    obtain ⟨hq0, hqQ⟩ := hQ n hn i
    obtain ⟨hV2_int, _⟩ := hbd_V2 n hn (P n) (W n) (hW n hn) B.1 i
    obtain ⟨hV1_int, _⟩ := hbd_V1 n hn (P n) (W n) (hW n hn) B.1 i
    obtain ⟨hV4a_int, hle_V4a⟩ := hbd_V4a n hn (P n) (W n) (hW n hn) B.1 i
    have hV_m : AEStronglyMeasurable V (P n) :=
      ((measurable_cxCondVar t (S n) f l B.1 i).comp_aemeasurable
        (hW n hn).aemeasurable).aestronglyMeasurable
    let f₁ : Ω n → ℝ := fun ω ↦ |V ω - q|
    let f₂ : Ω n → ℝ := fun ω ↦ C₁ ^ 2 * (1 + V ω ^ a + Q ^ a) ^ 2
    have hf₁_m : AEStronglyMeasurable f₁ (P n) :=
      continuous_abs.comp_aestronglyMeasurable (hV_m.sub aestronglyMeasurable_const)
    have hf₂_m : AEStronglyMeasurable f₂ (P n) :=
      ((measurable_const.mul (((measurable_const.add (measurable_id.pow_const a)).add
        measurable_const).pow_const 2)).comp (measurable_cxCondVar t (S n) f l B.1
        i)).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
    have hf₁_sq : Integrable (fun ω ↦ f₁ ω ^ 2) (P n) := by
      have heq : (fun ω ↦ f₁ ω ^ 2) =
          ((fun ω ↦ V ω ^ 2) - fun ω ↦ 2 * q * V ω) + fun _ ↦ q ^ 2 :=
        funext fun ω ↦ by dsimp [f₁]; rw [sq_abs]; ring
      rw [heq]
      exact (hV2_int.sub (by simpa only [pow_one] using hV1_int.const_mul (2 * q))).add
        (integrable_const _)
    have hf₂_dom : ∀ ω, f₂ ω ^ 2 ≤ C₁ ^ 4 * 81 * (1 + V ω ^ (4 * a) + Q ^ (4 * a)) := fun ω ↦ by
      have hV0 := cxCondVar_nonneg ht hVP.nonneg f (W n ω) l B.1 i
      have h3 := add_three_pow_le zero_le_one (pow_nonneg hV0 a) (pow_nonneg hQ0 a) 4
      rw [one_pow, ← pow_mul, ← pow_mul, show a * 4 = 4 * a by ring,
        show (3 : ℝ) ^ 4 = 81 by norm_num] at h3
      have hsq : f₂ ω ^ 2 = C₁ ^ 4 * (1 + V ω ^ a + Q ^ a) ^ 4 := by
        dsimp [f₂]; rw [mul_pow, ← pow_mul]; ring_nf
      rw [hsq, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hC₁.le 4)
    have hint_dom2 : Integrable (fun ω ↦
        C₁ ^ 4 * 81 * (1 + V ω ^ (4 * a) + Q ^ (4 * a))) (P n) :=
      (((integrable_const 1).add hV4a_int).add (integrable_const _)).const_mul _
    have hf₂_sq : Integrable (fun ω ↦ f₂ ω ^ 2) (P n) :=
      hint_dom2.mono' (hf₂_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hf₂_dom ω)
    obtain ⟨hf₁₂_int, hcs⟩ := integrable_and_abs_integral_mul_le hf₁_m hf₂_m hf₁_sq hf₂_sq
    have hpt : ∀ ω, (gφ (V ω) - gφ q) ^ 2 ≤ f₁ ω * f₂ ω := fun ω ↦ by
      have hV0 := cxCondVar_nonneg ht hVP.nonneg f (W n ω) l B.1 i
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlip_g hV0 hq0) 2
      rw [sq_abs, mul_pow, mul_pow, sq_abs] at h1
      have hsq : (Real.sqrt (V ω) - Real.sqrt q) ^ 2 ≤ f₁ ω := by
        simpa only [f₁, abs_sub_comm] using sq_sqrt_sub_sqrt_le hV0 hq0
      have hQa : q ^ a ≤ Q ^ a := pow_le_pow_left₀ hq0 hqQ a
      have hle_f2 : (1 + V ω ^ a + q ^ a) ^ 2 ≤ (1 + V ω ^ a + Q ^ a) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by gcongr) 2
      exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity))
        hle_f2 (sq_nonneg _) (by positivity)).trans_eq (by dsimp [f₂]; ring))
    have hg_m : AEStronglyMeasurable (fun ω ↦ (gφ (V ω) - gφ q) ^ 2) (P n) :=
      (((hgφ_m.comp (measurable_cxCondVar t (S n) f l B.1 i)).sub measurable_const).pow_const
        2).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
    have hg_int : Integrable (fun ω ↦ (gφ (V ω) - gφ q) ^ 2) (P n) :=
      hf₁₂_int.mono' hg_m (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    have hf₁_le : ∫ ω, f₁ ω ^ 2 ∂(P n) ≤ ε_cond n := by
      have heq : ∫ ω, f₁ ω ^ 2 ∂(P n) = ∫ ω, (V ω - q) ^ 2 ∂(P n) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp [f₁]; rw [sq_abs])
      rw [heq]
      exact (le_ciSup (f := fun i' : Fin n ↦
          ∫ ω, (cxCondVar t (S n) f (W n ω) l B.1 i' - cqIter t (S n) f (l + 1) i') ^ 2 ∂(P n))
        (Set.toFinite _).bddAbove i).trans
        (le_ciSup (f := fun B' : {B' : Finset (Fin n) // B'.card ≤ M'} ↦ ⨆ i' : Fin n,
          ∫ ω, (cxCondVar t (S n) f (W n ω) l B'.1 i' - cqIter t (S n) f (l + 1) i') ^ 2 ∂(P n))
          (Set.toFinite _).bddAbove B)
    have hf₂_le : ∫ ω, f₂ ω ^ 2 ∂(P n) ≤ K₂ := by
      refine (integral_mono hf₂_sq hint_dom2 hf₂_dom).trans ?_
      rw [integral_const_mul,
        integral_add (f := fun ω ↦ 1 + V ω ^ (4 * a)) (g := fun _ ↦ Q ^ (4 * a))
          ((integrable_const 1).add hV4a_int) (integrable_const _),
        integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ V ω ^ (4 * a))
          (integrable_const 1) hV4a_int,
        integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul]
      dsimp [K₂, V]; gcongr
    calc ∫ ω, (gφ (V ω) - gφ q) ^ 2 ∂(P n)
        ≤ ∫ ω, f₁ ω * f₂ ω ∂(P n) := integral_mono hg_int hf₁₂_int hpt
      _ ≤ |∫ ω, f₁ ω * f₂ ω ∂(P n)| := le_abs_self _
      _ ≤ Real.sqrt (∫ ω, f₁ ω ^ 2 ∂(P n)) * Real.sqrt (∫ ω, f₂ ω ^ 2 ∂(P n)) := hcs
      _ ≤ Real.sqrt (ε_cond n) * Real.sqrt K₂ :=
          mul_le_mul (Real.sqrt_le_sqrt hf₁_le) (Real.sqrt_le_sqrt hf₂_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrhs : Tendsto (fun n ↦ Real.sqrt (ε_cond n) * Real.sqrt K₂) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (ε_cond n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hcond.sqrt
    simpa using h1.mul_const (Real.sqrt K₂)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ iSup_nonneg_of_finite fun _ ↦ iSup_nonneg_of_finite fun _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)
    hbound

private lemma offdiag_cxIter_succ_mul_tendsto
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (M l : ℕ)
    (hcond : Tendsto (fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ M + 1}) (i : Fin n),
      ∫ ω, (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2 ∂(P n))
      atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (B : Finset (Fin n)), B.card ≤ M → ∀ {i j : Fin n}, i ∉ B → j ∉ B → i ≠ j →
        |∫ ω, (φ (cxIter f (W n ω) (l + 1) B i) -
            ∫ ξ, φ (Real.sqrt (cqIter t (S n) f (l + 1) i) * ξ) ∂gaussianReal 0 1) *
          (φ (cxIter f (W n ω) (l + 1) B j) -
            ∫ ξ, φ (Real.sqrt (cqIter t (S n) f (l + 1) j) * ξ)
              ∂gaussianReal 0 1) ∂(P n)| < ε := by
  have hrem := tendsto_sup_cxIter_remove_sq hK ht hW f (l + 1)
  have hgauss_sub := condVar_gauss_pl_sub_sq_of_condVar_sq hK ht hW f hφ (M + 1) l hcond
  rw [isSKMatrixSeq_def] at hW
  obtain ⟨Cpl, hCpl, hpl_sub⟩ := integral_pl_sub_sq_le hK ht f hφ (l + 1)
  obtain ⟨Mφ2, hMφ2, hbd_φ2⟩ := exists_integral_pl_cxIter_le hK ht f hφ.sq (l + 1)
  obtain ⟨Q, hQ0, hQ⟩ := exists_cqIter_le hK ht f (l + 1)
  obtain ⟨Cg, hCg, dg, _, hg_bd⟩ := exists_gauss_pl_bound hφ
  let Cμ : ℝ := Cg * (1 + Q ^ dg)
  let K_sq : ℝ := 2 * Mφ2 + 2 * Cμ ^ 2
  have hK_sq : 0 < K_sq := by positivity
  let gφ : ℝ → ℝ := fun v ↦ ∫ ξ, φ (Real.sqrt v * ξ) ∂gaussianReal 0 1
  have hgφ_m : Measurable gφ :=
    (StronglyMeasurable.integral_prod_right'
      (hφ.measurable.comp ((Real.continuous_sqrt.measurable.comp measurable_fst).mul
        measurable_snd)).stronglyMeasurable).measurable
  intro ε hε
  let r_rem : ℝ := ε / (4 * Real.sqrt K_sq * (Cpl + 1))
  have hr_rem : 0 < r_rem := by positivity
  let η_rem : ℝ := r_rem ^ 4
  have hη_rem : 0 < η_rem := by positivity
  let η_g : ℝ := ε / 4
  have hη_g : 0 < η_g := by positivity
  filter_upwards [eventually_gt_atTop 0, hrem.eventually (Iio_mem_nhds hη_rem),
    hgauss_sub.eventually (Iio_mem_nhds hη_g)] with n hn hrem_n hgauss_n
  intro B hBM i j hi hj hij
  have hPn : IsProbabilityMeasure (P n) := (hW n hn).isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  let X_i : Ω n → ℝ := fun ω ↦ cxIter f (W n ω) (l + 1) B i
  let X'_i : Ω n → ℝ := fun ω ↦ cxIter f (W n ω) (l + 1) (insert j B) i
  let X_j : Ω n → ℝ := fun ω ↦ cxIter f (W n ω) (l + 1) B j
  let X'_j : Ω n → ℝ := fun ω ↦ cxIter f (W n ω) (l + 1) (insert i B) j
  let μ_i : ℝ := gφ (cqIter t (S n) f (l + 1) i)
  let μ_j : ℝ := gφ (cqIter t (S n) f (l + 1) j)
  let V'_i : Ω n → ℝ := fun ω ↦ cxCondVar t (S n) f (W n ω) l (insert j B) i
  let V'_j : Ω n → ℝ := fun ω ↦ cxCondVar t (S n) f (W n ω) l (insert i B) j
  have hi_not : i ∉ insert j B := by simp [hi, hij]
  have hj_not : j ∉ insert i B := by simp [hj, hij.symm]
  have hA_int : Integrable (fun ω ↦ (φ (X_i ω) - φ (X'_i ω)) ^ 2) (P n) :=
    (hpl_sub n hn (P n) (W n) (hW n hn) B (insert j B) i).1
  have hD_int : Integrable (fun ω ↦ (φ (X_j ω) - φ (X'_j ω)) ^ 2) (P n) :=
    (hpl_sub n hn (P n) (W n) (hW n hn) B (insert i B) j).1
  have hrem_le : ∀ {a b : Fin n}, a ∉ B → b ∉ insert a B →
      ∫ ω, (φ (cxIter f (W n ω) (l + 1) B b) -
        φ (cxIter f (W n ω) (l + 1) (insert a B) b)) ^ 2 ∂(P n) ≤
        Cpl * Real.sqrt η_rem := fun {a b} ha hb ↦ by
    refine (hpl_sub n hn (P n) (W n) (hW n hn) B (insert a B) b).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hCpl)
    have h1 : ∫ ω, (cxIter f (W n ω) (l + 1) B b -
          cxIter f (W n ω) (l + 1) (insert a B) b) ^ 2 ∂(P n) ≤
        ⨆ (B' : Finset (Fin n)) (i' : {i' : Fin n // i' ∉ B'})
          (r' : {r' : Fin n // r' ∉ insert i'.1 B'}),
          ∫ ω, (cxIter f (W n ω) (l + 1) B' r'.1 -
            cxIter f (W n ω) (l + 1) (insert i'.1 B') r'.1) ^ 2 ∂(P n) :=
      (le_ciSup (f := fun r' : {r' : Fin n // r' ∉ insert a B} ↦
          ∫ ω, (cxIter f (W n ω) (l + 1) B r'.1 -
            cxIter f (W n ω) (l + 1) (insert a B) r'.1) ^ 2 ∂(P n))
        (Set.toFinite _).bddAbove (⟨b, hb⟩ : {r' : Fin n // r' ∉ insert a B})).trans
        ((le_ciSup (f := fun i' : {i' : Fin n // i' ∉ B} ↦
            ⨆ (r' : {r' : Fin n // r' ∉ insert i'.1 B}),
              ∫ ω, (cxIter f (W n ω) (l + 1) B r'.1 -
                cxIter f (W n ω) (l + 1) (insert i'.1 B) r'.1) ^ 2 ∂(P n))
          (Set.toFinite _).bddAbove (⟨a, ha⟩ : {i' : Fin n // i' ∉ B})).trans
          (le_ciSup (f := fun B' : Finset (Fin n) ↦
              ⨆ (i' : {i' : Fin n // i' ∉ B'}) (r' : {r' : Fin n // r' ∉ insert i'.1 B'}),
                ∫ ω, (cxIter f (W n ω) (l + 1) B' r'.1 -
                  cxIter f (W n ω) (l + 1) (insert i'.1 B') r'.1) ^ 2 ∂(P n))
            (Set.toFinite _).bddAbove B))
    exact h1.trans hrem_n.le
  have hA_le : ∫ ω, (φ (X_i ω) - φ (X'_i ω)) ^ 2 ∂(P n) ≤ Cpl * Real.sqrt η_rem :=
    hrem_le hj hi_not
  have hD_le : ∫ ω, (φ (X_j ω) - φ (X'_j ω)) ^ 2 ∂(P n) ≤ Cpl * Real.sqrt η_rem :=
    hrem_le hi hj_not
  have hB_sq_int : ∀ (B' : Finset (Fin n)) (r : Fin n),
      Integrable (fun ω ↦ (φ (cxIter f (W n ω) (l + 1) B' r) -
        gφ (cqIter t (S n) f (l + 1) r)) ^ 2) (P n) ∧
      ∫ ω, (φ (cxIter f (W n ω) (l + 1) B' r) - gφ (cqIter t (S n) f (l + 1) r)) ^ 2 ∂(P n) ≤
        K_sq := fun B' r ↦ by
    obtain ⟨h_int, h_le⟩ := hbd_φ2 n hn (P n) (W n) (hW n hn) B' r
    obtain ⟨hq0, hqQ⟩ := hQ n hn r
    have hμ_le : |gφ (cqIter t (S n) f (l + 1) r)| ≤ Cμ :=
      (hg_bd hq0).2.2.trans (by dsimp [Cμ]; gcongr)
    have hdom : Integrable (fun ω ↦ 2 * φ (cxIter f (W n ω) (l + 1) B' r) ^ 2 + 2 * Cμ ^ 2)
        (P n) := (h_int.const_mul 2).add (integrable_const _)
    have hpt : ∀ ω, (φ (cxIter f (W n ω) (l + 1) B' r) - gφ (cqIter t (S n) f (l + 1) r)) ^ 2 ≤
        2 * φ (cxIter f (W n ω) (l + 1) B' r) ^ 2 + 2 * Cμ ^ 2 := fun ω ↦ by
      have h1 : (φ (cxIter f (W n ω) (l + 1) B' r) - gφ (cqIter t (S n) f (l + 1) r)) ^ 2 ≤
          2 * φ (cxIter f (W n ω) (l + 1) B' r) ^ 2 +
            2 * gφ (cqIter t (S n) f (l + 1) r) ^ 2 := by
        nlinarith [sq_nonneg (φ (cxIter f (W n ω) (l + 1) B' r) +
          gφ (cqIter t (S n) f (l + 1) r))]
      have h2 : gφ (cqIter t (S n) f (l + 1) r) ^ 2 ≤ Cμ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hμ_le 2
      linarith
    have hm : AEStronglyMeasurable (fun ω ↦
        (φ (cxIter f (W n ω) (l + 1) B' r) - gφ (cqIter t (S n) f (l + 1) r)) ^ 2) (P n) :=
      (((hφ.measurable.comp (measurable_cxIter f (l + 1) B' r)).sub measurable_const).pow_const
        2).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
    have hint : Integrable (fun ω ↦
        (φ (cxIter f (W n ω) (l + 1) B' r) - gφ (cqIter t (S n) f (l + 1) r)) ^ 2) (P n) :=
      hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    rw [integral_add (f := fun ω ↦ 2 * φ (cxIter f (W n ω) (l + 1) B' r) ^ 2)
        (g := fun _ ↦ 2 * Cμ ^ 2) (h_int.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hφ2_le : ∫ ω, φ (cxIter f (W n ω) (l + 1) B' r) ^ 2 ∂(P n) ≤ Mφ2 :=
      (le_abs_self _).trans (abs_integral_le_integral_abs.trans (by
        simpa only [Real.abs_rpow_of_nonneg (sq_nonneg _)] using h_le))
    dsimp [K_sq]; linarith
  have hm_sub : ∀ (B' : Finset (Fin n)) (r : Fin n) (c : ℝ),
      AEStronglyMeasurable (fun ω ↦ φ (cxIter f (W n ω) (l + 1) B' r) - c) (P n) :=
    fun B' r _ ↦ ((hφ.measurable.comp (measurable_cxIter f (l + 1) B' r)).sub
      measurable_const).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
  have hm_diff : ∀ (B₁ B₂ : Finset (Fin n)) (r : Fin n),
      AEStronglyMeasurable (fun ω ↦ φ (cxIter f (W n ω) (l + 1) B₁ r) -
        φ (cxIter f (W n ω) (l + 1) B₂ r)) (P n) :=
    fun B₁ B₂ r ↦ ((hφ.measurable.comp (measurable_cxIter f (l + 1) B₁ r)).sub
      (hφ.measurable.comp (measurable_cxIter f (l + 1) B₂ r))).comp_aemeasurable
        (hW n hn).aemeasurable |>.aestronglyMeasurable
  obtain ⟨hT1_int, hT1_cs⟩ := integrable_and_abs_integral_mul_le (hm_diff B (insert j B) i)
    (hm_sub B j μ_j) hA_int (hB_sq_int B j).1
  obtain ⟨hT2_int, hT2_cs⟩ := integrable_and_abs_integral_mul_le (hm_sub (insert j B) i μ_i)
    (hm_diff B (insert i B) j) (hB_sq_int (insert j B) i).1 hD_int
  obtain ⟨hT3_int, _⟩ := integrable_and_abs_integral_mul_le (hm_sub (insert j B) i μ_i)
    (hm_sub (insert i B) j μ_j) (hB_sq_int (insert j B) i).1 (hB_sq_int (insert i B) j).1
  have hCpl_rt : Real.sqrt (Cpl * Real.sqrt η_rem) * Real.sqrt K_sq ≤ ε / 4 := by
    have h1 : Cpl * Real.sqrt η_rem ≤ ((Cpl + 1) * r_rem) ^ 2 := by
      have hsq_r : Real.sqrt η_rem = r_rem ^ 2 := by
        dsimp [η_rem]; rw [show r_rem ^ 4 = (r_rem ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [hsq_r, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hCpl]) (sq_nonneg _)
    calc Real.sqrt (Cpl * Real.sqrt η_rem) * Real.sqrt K_sq
        ≤ Real.sqrt (((Cpl + 1) * r_rem) ^ 2) * Real.sqrt K_sq :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)
      _ = ((Cpl + 1) * r_rem) * Real.sqrt K_sq := by rw [Real.sqrt_sq (by positivity)]
      _ = ε / 4 := by dsimp [r_rem]; field_simp [hK_sq.ne', show Cpl + 1 ≠ 0 by positivity]
  have hT1_le : |∫ ω, (φ (X_i ω) - φ (X'_i ω)) * (φ (X_j ω) - μ_j) ∂(P n)| ≤ ε / 4 :=
    hT1_cs.trans ((mul_le_mul (Real.sqrt_le_sqrt hA_le)
      (Real.sqrt_le_sqrt (hB_sq_int B j).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
      hCpl_rt)
  have hT2_le : |∫ ω, (φ (X'_i ω) - μ_i) * (φ (X_j ω) - φ (X'_j ω)) ∂(P n)| ≤ ε / 4 :=
    hT2_cs.trans ((mul_le_mul (Real.sqrt_le_sqrt (hB_sq_int (insert j B) i).2)
      (Real.sqrt_le_sqrt hD_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
      (by rw [mul_comm]; exact hCpl_rt))
  have hgV_sq_le : ∀ (B' : Finset (Fin n)) (hB' : B'.card ≤ M + 1) (r : Fin n),
      Integrable (fun ω ↦ (gφ (cxCondVar t (S n) f (W n ω) l B' r) -
        gφ (cqIter t (S n) f (l + 1) r)) ^ 2) (P n) ∧
      ∫ ω, (gφ (cxCondVar t (S n) f (W n ω) l B' r) -
        gφ (cqIter t (S n) f (l + 1) r)) ^ 2 ∂(P n) ≤ η_g := fun B' hB' r ↦ by
    obtain ⟨Cg', _, dg', _, hg'_bd⟩ := exists_gauss_pl_bound hφ
    have hVg_m : AEStronglyMeasurable
        (fun ω ↦ gφ (cxCondVar t (S n) f (W n ω) l B' r) - gφ (cqIter t (S n) f (l + 1) r))
        (P n) :=
      ((hgφ_m.comp (measurable_cxCondVar t (S n) f l B' r)).sub
        measurable_const).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
    have hV_sq := integrable_sq_one_add_cxCondVar_pow hK ht hn (hW n hn) f l dg' Cg' B' r
    obtain ⟨hq0, hqQ⟩ := hQ n hn r
    have hμ_le : |gφ (cqIter t (S n) f (l + 1) r)| ≤ Cg' * (1 + Q ^ dg') :=
      (hg'_bd hq0).2.2.trans (by gcongr)
    have hdom : Integrable (fun ω ↦
        2 * (Cg' * (1 + (cxCondVar t (S n) f (W n ω) l B' r) ^ dg')) ^ 2 +
        2 * (Cg' * (1 + Q ^ dg')) ^ 2) (P n) := (hV_sq.const_mul 2).add (integrable_const _)
    have hpt : ∀ ω, (gφ (cxCondVar t (S n) f (W n ω) l B' r) -
        gφ (cqIter t (S n) f (l + 1) r)) ^ 2 ≤
        2 * (Cg' * (1 + (cxCondVar t (S n) f (W n ω) l B' r) ^ dg')) ^ 2 +
        2 * (Cg' * (1 + Q ^ dg')) ^ 2 := fun ω ↦ by
      have hv0 := cxCondVar_nonneg ht hVP.nonneg f (W n ω) l B' r
      have h1 : (gφ (cxCondVar t (S n) f (W n ω) l B' r) - gφ (cqIter t (S n) f (l + 1) r)) ^ 2 ≤
          2 * gφ (cxCondVar t (S n) f (W n ω) l B' r) ^ 2 +
          2 * gφ (cqIter t (S n) f (l + 1) r) ^ 2 := by
        nlinarith [sq_nonneg (gφ (cxCondVar t (S n) f (W n ω) l B' r) +
          gφ (cqIter t (S n) f (l + 1) r))]
      have h2 : gφ (cxCondVar t (S n) f (W n ω) l B' r) ^ 2 ≤
          (Cg' * (1 + (cxCondVar t (S n) f (W n ω) l B' r) ^ dg')) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg'_bd hv0).2.2 2
      have h3 : gφ (cqIter t (S n) f (l + 1) r) ^ 2 ≤ (Cg' * (1 + Q ^ dg')) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hμ_le 2
      linarith
    refine ⟨hdom.mono' (hVg_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω), ?_⟩
    exact ((le_ciSup (f := fun r' : Fin n ↦
        ∫ ω, (gφ (cxCondVar t (S n) f (W n ω) l B' r') -
          gφ (cqIter t (S n) f (l + 1) r')) ^ 2 ∂(P n)) (Set.toFinite _).bddAbove r).trans
      (le_ciSup (f := fun B₀ : {B₀ : Finset (Fin n) // B₀.card ≤ M + 1} ↦ ⨆ r' : Fin n,
        ∫ ω, (gφ (cxCondVar t (S n) f (W n ω) l B₀.1 r') -
          gφ (cqIter t (S n) f (l + 1) r')) ^ 2 ∂(P n))
        (Set.toFinite _).bddAbove (⟨B', hB'⟩ : {B₀ : Finset (Fin n) // B₀.card ≤ M + 1}))).trans
      hgauss_n.le
  obtain ⟨hgVi_sq, hgVi_le⟩ :=
    hgV_sq_le (insert j B) ((Finset.card_insert_le j B).trans (by omega)) i
  obtain ⟨hgVj_sq, hgVj_le⟩ :=
    hgV_sq_le (insert i B) ((Finset.card_insert_le i B).trans (by omega)) j
  have hVi_m : AEStronglyMeasurable (fun ω ↦ gφ (V'_i ω) - μ_i) (P n) :=
    ((hgφ_m.comp (measurable_cxCondVar t (S n) f l (insert j B) i)).sub
      measurable_const).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
  have hVj_m : AEStronglyMeasurable (fun ω ↦ gφ (V'_j ω) - μ_j) (P n) :=
    ((hgφ_m.comp (measurable_cxCondVar t (S n) f l (insert i B) j)).sub
      measurable_const).comp_aemeasurable (hW n hn).aemeasurable |>.aestronglyMeasurable
  obtain ⟨hg_mul_int, hg_cs⟩ :=
    integrable_and_abs_integral_mul_le hVi_m hVj_m hgVi_sq hgVj_sq
  have h2d := integral_skMatrix_two_cxIter_succ_mul hK ht hn (hW n hn) f hφ hφ l hi hj hij
  obtain ⟨hXi_int, hgVi_int, h1d_i⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht hn (hW n hn)
    f hφ l hi_not (ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ rfl) (integrable_const _)
  obtain ⟨hXj_int, hgVj_int, h1d_j⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht hn (hW n hn)
    f hφ l hj_not (ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ rfl) (integrable_const _)
  simp only [one_mul] at hXi_int hgVi_int h1d_i hXj_int hgVj_int h1d_j
  have hXX'_m : AEStronglyMeasurable (fun ω ↦ φ (X'_i ω)) (P n) :=
    (hφ.measurable.comp (measurable_cxIter f (l + 1) (insert j B) i)).comp_aemeasurable
      (hW n hn).aemeasurable |>.aestronglyMeasurable
  have hXY'_m : AEStronglyMeasurable (fun ω ↦ φ (X'_j ω)) (P n) :=
    (hφ.measurable.comp (measurable_cxIter f (l + 1) (insert i B) j)).comp_aemeasurable
      (hW n hn).aemeasurable |>.aestronglyMeasurable
  obtain ⟨hX'_prod_int, _⟩ := integrable_and_abs_integral_mul_le hXX'_m hXY'_m
    (hbd_φ2 n hn (P n) (W n) (hW n hn) (insert j B) i).1
    (hbd_φ2 n hn (P n) (W n) (hW n hn) (insert i B) j).1
  have hraw_sq : ∀ (B' : Finset (Fin n)) (r : Fin n) (c : ℝ),
      Integrable (fun ω ↦ (gφ (cxCondVar t (S n) f (W n ω) l B' r) - c) ^ 2) (P n) →
      AEStronglyMeasurable (fun ω ↦ gφ (cxCondVar t (S n) f (W n ω) l B' r)) (P n) ∧
        Integrable (fun ω ↦ gφ (cxCondVar t (S n) f (W n ω) l B' r) ^ 2) (P n) := by
    intro B' r c hsq
    have hm : AEStronglyMeasurable (fun ω ↦ gφ (cxCondVar t (S n) f (W n ω) l B' r)) (P n) :=
      (hgφ_m.comp (measurable_cxCondVar t (S n) f l B' r)).comp_aemeasurable
        (hW n hn).aemeasurable |>.aestronglyMeasurable
    refine ⟨hm, ((hsq.const_mul 2).add (integrable_const (2 * c ^ 2))).mono' (hm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (gφ (cxCondVar t (S n) f (W n ω) l B' r) - 2 * c)])⟩
  obtain ⟨hgVi_raw_m, hgVi_raw_sq⟩ := hraw_sq (insert j B) i μ_i hgVi_sq
  obtain ⟨hgVj_raw_m, hgVj_raw_sq⟩ := hraw_sq (insert i B) j μ_j hgVj_sq
  obtain ⟨hgV_prod_int, _⟩ :=
    integrable_and_abs_integral_mul_le hgVi_raw_m hgVj_raw_m hgVi_raw_sq hgVj_raw_sq
  have hT3_eq : ∫ ω, (φ (X'_i ω) - μ_i) * (φ (X'_j ω) - μ_j) ∂(P n) =
      ∫ ω, (gφ (V'_i ω) - μ_i) * (gφ (V'_j ω) - μ_j) ∂(P n) := by
    have h1m1 : Integrable (fun ω ↦ μ_i * φ (X'_j ω)) (P n) := hXj_int.const_mul _
    have h1m2 : Integrable (fun ω ↦ μ_j * φ (X'_i ω)) (P n) := hXi_int.const_mul _
    have h2prod : Integrable (fun ω ↦ gφ (V'_i ω) * gφ (V'_j ω)) (P n) := hgV_prod_int
    have h2m1 : Integrable (fun ω ↦ μ_i * gφ (V'_j ω)) (P n) := hgVj_int.const_mul _
    have h2m2 : Integrable (fun ω ↦ μ_j * gφ (V'_i ω)) (P n) := hgVi_int.const_mul _
    have h1a : Integrable (fun ω ↦ φ (X'_i ω) * φ (X'_j ω) - μ_i * φ (X'_j ω)) (P n) :=
      hX'_prod_int.sub h1m1
    have h1b : Integrable
        (fun ω ↦ (φ (X'_i ω) * φ (X'_j ω) - μ_i * φ (X'_j ω)) - μ_j * φ (X'_i ω)) (P n) :=
      h1a.sub h1m2
    have h2a : Integrable (fun ω ↦ gφ (V'_i ω) * gφ (V'_j ω) - μ_i * gφ (V'_j ω)) (P n) :=
      h2prod.sub h2m1
    have h2b : Integrable
        (fun ω ↦ (gφ (V'_i ω) * gφ (V'_j ω) - μ_i * gφ (V'_j ω)) - μ_j * gφ (V'_i ω)) (P n) :=
      h2a.sub h2m2
    have hexp₁ : (fun ω ↦ (φ (X'_i ω) - μ_i) * (φ (X'_j ω) - μ_j)) = fun ω ↦
        ((φ (X'_i ω) * φ (X'_j ω) - μ_i * φ (X'_j ω)) - μ_j * φ (X'_i ω)) + μ_i * μ_j :=
      funext fun ω ↦ by ring
    have hexp₂ : (fun ω ↦ (gφ (V'_i ω) - μ_i) * (gφ (V'_j ω) - μ_j)) = fun ω ↦
        ((gφ (V'_i ω) * gφ (V'_j ω) - μ_i * gφ (V'_j ω)) - μ_j * gφ (V'_i ω)) + μ_i * μ_j :=
      funext fun ω ↦ by ring
    rw [hexp₁, hexp₂,
      integral_add h1b (integrable_const _), integral_sub h1a h1m2,
      integral_sub hX'_prod_int h1m1,
      integral_add h2b (integrable_const _), integral_sub h2a h2m2,
      integral_sub h2prod h2m1]
    simp only [integral_const_mul]
    dsimp only [X'_i, X'_j, V'_i, V'_j, gφ]
    rw [h2d, h1d_i, h1d_j]
  have hT3_le : |∫ ω, (φ (X'_i ω) - μ_i) * (φ (X'_j ω) - μ_j) ∂(P n)| ≤ ε / 4 := by
    rw [hT3_eq]
    calc |∫ ω, (gφ (V'_i ω) - μ_i) * (gφ (V'_j ω) - μ_j) ∂(P n)|
        ≤ Real.sqrt (∫ ω, (gφ (V'_i ω) - μ_i) ^ 2 ∂(P n)) *
          Real.sqrt (∫ ω, (gφ (V'_j ω) - μ_j) ^ 2 ∂(P n)) := hg_cs
      _ ≤ Real.sqrt η_g * Real.sqrt η_g :=
          mul_le_mul (Real.sqrt_le_sqrt hgVi_le) (Real.sqrt_le_sqrt hgVj_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ε / 4 := by dsimp [η_g]; exact Real.mul_self_sqrt (by positivity)
  have hsplit_all : (fun ω ↦ (φ (X_i ω) - μ_i) * (φ (X_j ω) - μ_j)) = fun ω ↦
      ((φ (X_i ω) - φ (X'_i ω)) * (φ (X_j ω) - μ_j) +
        (φ (X'_i ω) - μ_i) * (φ (X_j ω) - φ (X'_j ω))) +
      (φ (X'_i ω) - μ_i) * (φ (X'_j ω) - μ_j) := by ext ω; ring
  change |∫ ω, (φ (X_i ω) - μ_i) * (φ (X_j ω) - μ_j) ∂(P n)| < ε
  rw [hsplit_all,
    integral_add (f := fun ω ↦ (φ (X_i ω) - φ (X'_i ω)) * (φ (X_j ω) - μ_j) +
      (φ (X'_i ω) - μ_i) * (φ (X_j ω) - φ (X'_j ω)))
      (g := fun ω ↦ (φ (X'_i ω) - μ_i) * (φ (X'_j ω) - μ_j)) (hT1_int.add hT2_int) hT3_int,
    integral_add (f := fun ω ↦ (φ (X_i ω) - φ (X'_i ω)) * (φ (X_j ω) - μ_j))
      (g := fun ω ↦ (φ (X'_i ω) - μ_i) * (φ (X_j ω) - φ (X'_j ω))) hT1_int hT2_int]
  have htri1 := abs_add_le (∫ ω, (φ (X_i ω) - φ (X'_i ω)) * (φ (X_j ω) - μ_j) ∂(P n) +
    ∫ ω, (φ (X'_i ω) - μ_i) * (φ (X_j ω) - φ (X'_j ω)) ∂(P n))
    (∫ ω, (φ (X'_i ω) - μ_i) * (φ (X'_j ω) - μ_j) ∂(P n))
  have htri2 := abs_add_le (∫ ω, (φ (X_i ω) - φ (X'_i ω)) * (φ (X_j ω) - μ_j) ∂(P n))
    (∫ ω, (φ (X'_i ω) - μ_i) * (φ (X_j ω) - φ (X'_j ω)) ∂(P n))
  linarith

private lemma prop_AMP1_weighted_all
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) (l : ℕ) :
    ∀ (M : ℕ) {Cw : ℝ} (_ : 0 ≤ Cw)
      {δ : ℕ → ℝ} (_ : ∀ᶠ n in atTop, 0 ≤ δ n) (_ : Tendsto δ atTop (𝓝 0))
      {φ : ℝ → ℝ} (_ : IsPseudoLipschitz φ) {b : ℝ} (_ : 0 < b),
      ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ (B : Finset (Fin n)), B.card ≤ M →
        ∀ (w : Fin n → ℝ), (∑ i : Fin n, |w i| ≤ Cw) → (∀ i : Fin n, |w i| ≤ δ n) →
          ∫ ω, |∑ i : Fin n, w i * (φ (cxIter f (W n ω) l B i) -
            ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)| ^ b ∂(P n) < ε := by
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  induction l with
  | zero =>
      intro M Cw hCw δ hδ0 hδ φ hφ b hb ε hε
      filter_upwards [eventually_gt_atTop 0] with n hn B _ w _ _
      have hPn : IsProbabilityMeasure (P n) := (hW' n hn).isProbabilityMeasure
      have hzero : (fun ω ↦ |∑ i : Fin n, w i * (φ (cxIter f (W n ω) 0 B i) -
          ∫ ξ, φ (Real.sqrt (cqIter t (S n) f 0 i) * ξ) ∂gaussianReal 0 1)| ^ b) =
          fun _ ↦ 0 := funext fun ω ↦ by
        simp [cxIter_zero, cqIter_zero, integral_const, Real.zero_rpow hb.ne']
      rw [hzero, integral_zero]; exact hε
  | succ l ih =>
      intro M Cw hCw δ hδ0 hδ φ hφ b hb
      have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
      have hK_inv_nn : ∀ᶠ n in atTop, 0 ≤ Cs * (K n)⁻¹ := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact mul_nonneg hK.cs_pos.le (inv_nonneg.mpr (hK.isSparsityScale.pos hn).le)
      have hK_lim : Tendsto (fun n ↦ Cs * (K n)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using hK_inv.const_mul Cs
      have hpl_cond : ∀ ε' > 0, ∀ᶠ n in atTop,
          ∀ (B : Finset (Fin n)), B.card ≤ (M + 1) + 1 →
          ∀ (w : Fin n → ℝ), (∑ i : Fin n, |w i| ≤ cRow S) → (∀ i : Fin n, |w i| ≤ Cs * (K n)⁻¹) →
            ∫ ω, |∑ i : Fin n, w i * ((f.eval (cxIter f (W n ω) l B i)) ^ 2 -
              ∫ ξ, (f.eval (Real.sqrt (cqIter t (S n) f l i) * ξ)) ^ 2
                ∂gaussianReal 0 1)| ^ (2 : ℝ) ∂(P n) < ε' :=
        ih (M + 2) hK.cRow_nonneg hK_inv_nn hK_lim
          (Polynomial.isPseudoLipschitz f).sq (by norm_num : (0 : ℝ) < 2)
      have hcond := condVar_sub_cqIter_sq_of_weighted hK ht hW f (M + 1) l hpl_cond
      have hoff := offdiag_cxIter_succ_mul_tendsto hK ht hW f hφ M l hcond
      obtain ⟨MΔ2, hMΔ2, hbd_Δ2⟩ := exists_integral_weighted_cxIter_sub_even_pow_le hK ht f hφ
        (l + 1) 1 (Cw := 1) zero_le_one
      obtain ⟨Q, _, hQ⟩ := exists_cqIter_le hK ht f (l + 1)
      obtain ⟨Cg, hCg, dg, _, hg_bd⟩ := exists_gauss_pl_bound hφ
      let C₀ : ℝ := |φ 0| + Cg * (1 + Q ^ dg)
      have hC₀ : 0 ≤ C₀ := by positivity
      let ι : ℕ → Type _ := fun n ↦
        {p : Finset (Fin n) × (Fin n → ℝ) //
          p.1.card ≤ M ∧ (∑ i : Fin n, |p.2 i| ≤ Cw) ∧ (∀ i : Fin n, |p.2 i| ≤ δ n)}
      let Z : ∀ n, ι n → Ω n → ℝ := fun n α ω ↦ ∑ i : Fin n, α.1.2 i *
        (φ (cxIter f (W n ω) (l + 1) α.1.1 i) -
          ∫ ξ, φ (Real.sqrt (cqIter t (S n) f (l + 1) i) * ξ) ∂gaussianReal 0 1)
      have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n) :=
        (eventually_gt_atTop 0).mono fun n hn ↦ (hW' n hn).isProbabilityMeasure
      have hmeas : ∀ᶠ n in atTop, ∀ α : ι n, AEStronglyMeasurable (Z n α) (P n) :=
        (eventually_gt_atTop 0).mono fun n hn α ↦
          ((measurable_weighted_cxIter_sub_pl t (S n) f φ hφ (l + 1) α.1.1
            α.1.2).comp_aemeasurable (hW' n hn).aemeasurable).aestronglyMeasurable
      have hmom : ∀ m : ℕ, ∃ M_m ≥ 0, ∀ᶠ n in atTop, ∀ α : ι n,
          Integrable (fun ω ↦ (Z n α ω) ^ (2 * m)) (P n) ∧
            ∫ ω, (Z n α ω) ^ (2 * m) ∂(P n) ≤ M_m := fun m ↦ by
        obtain ⟨M_m, hM_m, hbd_m⟩ :=
          exists_integral_weighted_cxIter_sub_even_pow_le hK ht f hφ (l + 1) m hCw
        exact ⟨M_m, hM_m, (eventually_gt_atTop 0).mono fun n hn α ↦
          hbd_m n hn (P n) (W n) (hW' n hn) α.1.1 α.1.2 α.2.2.1⟩
      have hsq : ∀ η > 0, ∀ᶠ n in atTop, ∀ α : ι n, ∫ ω, (Z n α ω) ^ 2 ∂(P n) < η := by
        intro η hη
        let η_off : ℝ := η / (8 * (Cw ^ 2 + 1))
        have hη_off : 0 < η_off := by positivity
        have hdet1 : Tendsto (fun n ↦ 2 * ((M : ℝ) * δ n * C₀) ^ 2) atTop (𝓝 0) := by
          simpa using (((hδ.const_mul (M : ℝ)).mul_const C₀).pow 2).const_mul 2
        have hdiag_t : Tendsto (fun n ↦ 2 * (Cw * δ n * MΔ2)) atTop (𝓝 0) := by
          simpa using ((hδ.const_mul Cw).mul_const MΔ2).const_mul 2
        filter_upwards [eventually_gt_atTop 0, hδ0, hoff η_off hη_off,
          hdet1.eventually (Iio_mem_nhds (by linarith : 0 < η / 4)),
          hdiag_t.eventually (Iio_mem_nhds (by linarith : 0 < η / 4))]
          with n hn hδn hoff_n hdet1_n hdiag_n α
        have hPn : IsProbabilityMeasure (P n) := (hW' n hn).isProbabilityMeasure
        obtain ⟨⟨B, w⟩, hBM, hw_sum, hw_max⟩ := α
        let μ : Fin n → ℝ := fun i ↦
          ∫ ξ, φ (Real.sqrt (cqIter t (S n) f (l + 1) i) * ξ) ∂gaussianReal 0 1
        let Δ : Ω n → Fin n → ℝ := fun ω i ↦ φ (cxIter f (W n ω) (l + 1) B i) - μ i
        let R : Finset (Fin n) := Finset.univ.filter (· ∉ B)
        let S₁ : ℝ := ∑ i ∈ B, w i * (φ 0 - μ i)
        let S₂ : Ω n → ℝ := fun ω ↦ ∑ i ∈ R, w i * Δ ω i
        have hsplit : ∀ ω, Z n ⟨(B, w), hBM, hw_sum, hw_max⟩ ω = S₁ + S₂ ω := fun ω ↦ by
          dsimp [Z, S₁, S₂, Δ, μ]
          have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
            (· ∉ B) (fun i ↦ w i * (φ (cxIter f (W n ω) (l + 1) B i) - μ i))).symm
          have hflt : Finset.univ.filter (fun i ↦ ¬ i ∉ B) = B := by ext i; simp
          rw [hflt] at hpart
          have hB_eq : ∑ i ∈ B, w i * (φ (cxIter f (W n ω) (l + 1) B i) - μ i) =
              ∑ i ∈ B, w i * (φ 0 - μ i) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [cxIter_of_mem f _ (l + 1) hi]
          rw [hpart, hB_eq]; ring
        have hΔ_sq : ∀ i : Fin n, Integrable (fun ω ↦ (Δ ω i) ^ 2) (P n) ∧
            ∫ ω, (Δ ω i) ^ 2 ∂(P n) ≤ MΔ2 := fun i ↦ by
          let ei : Fin n → ℝ := Pi.single i (1 : ℝ)
          have hw_single : ∑ j : Fin n, |ei j| ≤ 1 := by
            have hs : ∀ j : Fin n, |ei j| = if j = i then 1 else 0 := fun j ↦ by
              by_cases hj : j = i <;> simp [ei, hj]
            simp [hs]
          have hsum : ∀ ω, (∑ j : Fin n, ei j * (φ (cxIter f (W n ω) (l + 1) B j) -
              ∫ ξ, φ (Real.sqrt (cqIter t (S n) f (l + 1) j) * ξ) ∂gaussianReal 0 1)) =
              Δ ω i := fun ω ↦ by
            rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [ei, hj])
              (fun hi ↦ absurd (Finset.mem_univ i) hi)]
            simp [ei, Δ, μ]
          simpa only [hsum, mul_one] using hbd_Δ2 n hn (P n) (W n) (hW' n hn) B ei hw_single
        have hΔ_m : ∀ i : Fin n, AEStronglyMeasurable (fun ω ↦ Δ ω i) (P n) := fun i ↦
          ((hφ.measurable.comp (measurable_cxIter f (l + 1) B i)).sub
            measurable_const).comp_aemeasurable (hW' n hn).aemeasurable |>.aestronglyMeasurable
        have hΔ_prod_int : ∀ i j : Fin n, Integrable (fun ω ↦ Δ ω i * Δ ω j) (P n) := fun i j ↦
          (integrable_and_abs_integral_mul_le (hΔ_m i) (hΔ_m j) (hΔ_sq i).1 (hΔ_sq j).1).1
        have hS₂_sq_eq : (fun ω ↦ S₂ ω ^ 2) = fun ω ↦
            ∑ i ∈ R, ∑ j ∈ R, (w i * w j) * (Δ ω i * Δ ω j) := funext fun ω ↦ by
          dsimp [S₂]; rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        have hS₂_pair_int : ∀ i ∈ R, Integrable (fun ω ↦
            ∑ j ∈ R, (w i * w j) * (Δ ω i * Δ ω j)) (P n) := fun i _ ↦
          (integrable_sum_and_integral R fun j _ ↦ (hΔ_prod_int i j).const_mul (w i * w j)).1
        have hS₂_int : Integrable (fun ω ↦ S₂ ω ^ 2) (P n) := by
          rw [hS₂_sq_eq]; exact (integrable_sum_and_integral R hS₂_pair_int).1
        have hS₂_int_eq : ∫ ω, S₂ ω ^ 2 ∂(P n) =
            ∑ i ∈ R, ∑ j ∈ R, w i * w j * ∫ ω, Δ ω i * Δ ω j ∂(P n) := by
          rw [hS₂_sq_eq, (integrable_sum_and_integral R hS₂_pair_int).2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(integrable_sum_and_integral R fun j _ ↦
            (hΔ_prod_int i j).const_mul (w i * w j)).2]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
        have hS₁_le : 2 * S₁ ^ 2 ≤ 2 * ((M : ℝ) * δ n * C₀) ^ 2 := by
          have hμ_le : ∀ i : Fin n, |μ i| ≤ Cg * (1 + Q ^ dg) := fun i ↦ by
            have hq := hQ n hn i
            exact (hg_bd hq.1).2.2.trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (pow_le_pow_left₀ hq.1 hq.2 dg)) hCg.le)
          have hS₁_abs : |S₁| ≤ (M : ℝ) * δ n * C₀ := by
            calc |S₁| ≤ ∑ i ∈ B, |w i * (φ 0 - μ i)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ B, δ n * C₀ := Finset.sum_le_sum fun i _ ↦ by
                  rw [abs_mul]; exact mul_le_mul (hw_max i)
                    ((abs_sub _ _).trans (add_le_add le_rfl (hμ_le i))) (abs_nonneg _) hδn
              _ = (B.card : ℝ) * (δ n * C₀) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (M : ℝ) * δ n * C₀ := by
                  have hBc : (B.card : ℝ) ≤ M := by exact_mod_cast hBM
                  exact (mul_le_mul_of_nonneg_right hBc (mul_nonneg hδn hC₀)).trans_eq (by ring)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hS₁_abs 2; rw [sq_abs] at hsq; linarith
        have hS₂_le : ∫ ω, S₂ ω ^ 2 ∂(P n) ≤ Cw * δ n * MΔ2 + Cw ^ 2 * η_off := by
          rw [hS₂_int_eq]
          have hsplit_i : ∀ i ∈ R, (∑ j ∈ R, w i * w j * ∫ ω, Δ ω i * Δ ω j ∂(P n)) =
              w i ^ 2 * ∫ ω, (Δ ω i) ^ 2 ∂(P n) +
                ∑ j ∈ R.erase i, w i * w j * ∫ ω, Δ ω i * Δ ω j ∂(P n) := fun i hi ↦ by
            rw [← Finset.add_sum_erase R (fun j ↦ w i * w j * ∫ ω, Δ ω i * Δ ω j ∂(P n)) hi]
            congr 1; simp only [sq, mul_assoc]
          rw [Finset.sum_congr rfl hsplit_i, Finset.sum_add_distrib]
          have hdiag_le : ∑ i ∈ R, w i ^ 2 * ∫ ω, (Δ ω i) ^ 2 ∂(P n) ≤ Cw * δ n * MΔ2 := by
            calc ∑ i ∈ R, w i ^ 2 * ∫ ω, (Δ ω i) ^ 2 ∂(P n)
                ≤ ∑ i ∈ R, (|w i| * δ n) * MΔ2 := Finset.sum_le_sum fun i _ ↦ by
                  have hw2 : w i ^ 2 ≤ |w i| * δ n := by
                    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_left (hw_max i) (abs_nonneg _)
                  exact mul_le_mul hw2 (hΔ_sq i).2 (integral_nonneg fun _ ↦ sq_nonneg _)
                    (mul_nonneg (abs_nonneg _) hδn)
              _ ≤ ∑ i : Fin n, (|w i| * δ n) * MΔ2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun _ _ _ ↦ by
                    positivity
              _ = (∑ i : Fin n, |w i|) * δ n * MΔ2 := by simp_rw [← Finset.sum_mul]
              _ ≤ Cw * δ n * MΔ2 := by gcongr
          have hoff_le : ∑ i ∈ R, ∑ j ∈ R.erase i, w i * w j * ∫ ω, Δ ω i * Δ ω j ∂(P n) ≤
              Cw ^ 2 * η_off := by
            calc ∑ i ∈ R, ∑ j ∈ R.erase i, w i * w j * ∫ ω, Δ ω i * Δ ω j ∂(P n)
                ≤ ∑ i ∈ R, ∑ j ∈ R.erase i, |w i| * |w j| * η_off :=
                  Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
                    have hcov := (hoff_n B hBM (Finset.mem_filter.mp hi).2
                      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
                      (Finset.ne_of_mem_erase hj).symm).le
                    refine (le_abs_self _).trans ?_
                    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hcov (by positivity)
              _ ≤ ∑ i : Fin n, ∑ j : Fin n, |w i| * |w j| * η_off :=
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
                    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity).trans
                    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                      ((Finset.erase_subset i R).trans (Finset.subset_univ R))
                      fun _ _ _ ↦ by positivity)
              _ = (∑ i : Fin n, |w i|) ^ 2 * η_off := by
                  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
              _ ≤ Cw ^ 2 * η_off :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀
                    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hw_sum 2) hη_off.le
          linarith
        have hZ_int : Integrable (fun ω ↦ Z n ⟨(B, w), hBM, hw_sum, hw_max⟩ ω ^ 2) (P n) := by
          have h1 := ((exists_integral_weighted_cxIter_sub_even_pow_le hK ht f hφ (l + 1) 1
            hCw).choose_spec.2 n hn (P n) (W n) (hW' n hn) B w hw_sum).1
          exact (show (fun ω ↦ Z n ⟨(B, w), hBM, hw_sum, hw_max⟩ ω ^ 2) = fun ω ↦
              (∑ i : Fin n, w i * (φ (cxIter f (W n ω) (l + 1) B i) - μ i)) ^ (2 * 1) from
            funext fun _ ↦ by dsimp [Z, μ]) ▸ h1
        have hdom : Integrable (fun ω ↦ 2 * S₁ ^ 2 + 2 * S₂ ω ^ 2) (P n) :=
          (integrable_const _).add (hS₂_int.const_mul 2)
        have hpt : ∀ ω, Z n ⟨(B, w), hBM, hw_sum, hw_max⟩ ω ^ 2 ≤ 2 * S₁ ^ 2 + 2 * S₂ ω ^ 2 :=
          fun ω ↦ by rw [hsplit ω]; nlinarith [sq_nonneg (S₁ - S₂ ω)]
        have hCw2_η : 2 * (Cw ^ 2 * η_off) ≤ η / 4 := by
          dsimp [η_off]
          calc 2 * (Cw ^ 2 * (η / (8 * (Cw ^ 2 + 1))))
              ≤ 2 * ((Cw ^ 2 + 1) * (η / (8 * (Cw ^ 2 + 1)))) := by gcongr; linarith
            _ = η / 4 := by field_simp; ring
        calc ∫ ω, Z n ⟨(B, w), hBM, hw_sum, hw_max⟩ ω ^ 2 ∂(P n)
            ≤ ∫ ω, (2 * S₁ ^ 2 + 2 * S₂ ω ^ 2) ∂(P n) := integral_mono hZ_int hdom hpt
          _ = 2 * S₁ ^ 2 + 2 * ∫ ω, S₂ ω ^ 2 ∂(P n) := by
              rw [integral_add (f := fun _ ↦ 2 * S₁ ^ 2) (g := fun ω ↦ 2 * S₂ ω ^ 2)
                  (integrable_const _) (hS₂_int.const_mul 2),
                integral_const, probReal_univ, one_smul, integral_const_mul]
          _ ≤ 2 * ((M : ℝ) * δ n * C₀) ^ 2 + 2 * (Cw * δ n * MΔ2 + Cw ^ 2 * η_off) := by linarith
          _ < η := by linarith [hdet1_n, hdiag_n]
      intro ε hε
      filter_upwards [eventually_forall_integral_abs_rpow_lt_of_sq hprob hmeas hmom hsq hb ε hε]
        with n hn B hBM w hw_sum hw_max
      exact hn ⟨(B, w), hBM, hw_sum, hw_max⟩

/-! ### Public state-evolution theorems (`condVar`, row-weighted, Proposition 13) -/

/-- General weighted state-evolution concentration (`Proposition 13` in weighted form): uniformly
over all cavity sets $B \subset [n]$ of bounded cardinality $|B| \le M$ and all weight vectors
$w \in \mathbb{R}^n$ with $\|w\|_1 \le C_w$ and $\|w\|_\infty \le \delta_n \to 0$,
$\mathbb{E}|\sum_i w_i (\varphi(\check{x}^l_{(B), i}) - \mathbb{E}\varphi(\widecheck{X}^l_i))|^b
\to 0$ for every $\varphi \in \mathrm{PL}$ and $b > 0$. -/
theorem prop_AMP1_weighted
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) (M l : ℕ) {Cw : ℝ} (hCw : 0 ≤ Cw)
    {δ : ℕ → ℝ} (hδ0 : ∀ᶠ n in atTop, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) {b : ℝ} (hb : 0 < b) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ (B : Finset (Fin n)), B.card ≤ M →
      ∀ (w : Fin n → ℝ), (∑ i : Fin n, |w i| ≤ Cw) → (∀ i : Fin n, |w i| ≤ δ n) →
        ∫ ω, |∑ i : Fin n, w i * (φ (cxIter f (W n ω) l B i) -
          ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)| ^ b ∂(P n) < ε :=
  prop_AMP1_weighted_all hK ht hW f l M hCw hδ0 hδ hφ hb

/-- Uniform $L^2$ convergence of the conditional variance `cxCondVar t (S n) f (W n ω) l B i` to
the deterministic polynomial state-evolution variance `cqIter t (S n) f (l + 1) i` across all
cavity sets $B$ of cardinality $|B| \le M$ and all indices $i \in [n]$. -/
theorem tendsto_sup_condVar_sub_cqIter_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) (M l : ℕ) :
    Tendsto (fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ M}) (i : Fin n),
      ∫ ω, (cxCondVar t (S n) f (W n ω) l B.1 i - cqIter t (S n) f (l + 1) i) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
  have hK_inv_nn : ∀ᶠ n in atTop, 0 ≤ Cs * (K n)⁻¹ :=
    (eventually_gt_atTop 0).mono fun _ hn ↦
      mul_nonneg hK.cs_pos.le (inv_nonneg.mpr (hK.isSparsityScale.pos hn).le)
  exact condVar_sub_cqIter_sq_of_weighted hK ht hW f M l
    (prop_AMP1_weighted hK ht hW f (M + 1) l hK.cRow_nonneg hK_inv_nn
      (by simpa only [mul_zero] using hK_inv.const_mul Cs)
      (Polynomial.isPseudoLipschitz f).sq (by norm_num : (0 : ℝ) < 2))

/-- Uniform $L^b$ convergence of row-weighted pseudo-Lipschitz averages
$\sum_r s^{(n)}_{ir} (\varphi(\check{x}^l_{(B), r}) - \mathbb{E}\varphi(\widecheck{X}^l_r))$
across all cavity sets $B$ with $|B| \le M$ and all rows $i \in [n]$. -/
theorem tendsto_sup_row_weighted_cxIter_pl
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) (M l : ℕ) {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ M}) (i : Fin n),
      ∫ ω, |∑ r : Fin n, S n i r * (φ (cxIter f (W n ω) l B.1 r) -
        ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l r) * ξ) ∂gaussianReal 0 1)| ^ b ∂(P n))
      atTop (𝓝 0) := by
  have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
  have hK_inv_nn : ∀ᶠ n in atTop, 0 ≤ Cs * (K n)⁻¹ :=
    (eventually_gt_atTop 0).mono fun _ hn ↦
      mul_nonneg hK.cs_pos.le (inv_nonneg.mpr (hK.isSparsityScale.pos hn).le)
  have hpw := prop_AMP1_weighted hK ht hW f M l hK.cRow_nonneg hK_inv_nn
    (by simpa only [mul_zero] using hK_inv.const_mul Cs) hφ hb
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop 0, hpw (ε / 2) (half_pos hε)] with n hn hpw_n
  have hVP := hK.isVarianceProfile hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg_of_finite fun _ ↦
    iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  refine (Real.iSup_le (fun B ↦ Real.iSup_le (fun i ↦ ?_) (by positivity))
    (by positivity)).trans_lt (half_lt_self hε)
  have hrow_sum : ∑ r : Fin n, |S n i r| ≤ cRow S :=
    (Finset.sum_congr rfl fun r _ ↦ abs_of_nonneg (hVP.nonneg i r)).symm ▸
      (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn)
  have hrow_entry : ∀ r : Fin n, |S n i r| ≤ Cs * (K n)⁻¹ := fun r ↦
    (abs_of_nonneg (hVP.nonneg i r)).symm ▸ hK.entry_le hn i r
  exact (hpw_n B.1 B.2 (S n i) hrow_sum hrow_entry).le

/-- Weighted state-evolution convergence over growing sets $\mathcal{S}^{(n)} \subset [n]$ with
bounded-cardinality cavity sets $|A^{(n)}| \le M$ and bounded weights $|\beta^{(n)}_i| \le 1$. -/
theorem tendsto_cxIter_weighted_pl
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (M l : ℕ)
    (Sset : ∀ n : ℕ, Finset (Fin n))
    (hSset : Tendsto (fun n ↦ ((Sset n).card : ℝ)) atTop atTop)
    (β : ∀ n : ℕ, Fin n → ℝ) (hβ : ∀ n : ℕ, ∀ i ∈ Sset n, |β n i| ≤ 1)
    (A : ∀ n : ℕ, Finset (Fin n)) (hA : ∀ᶠ n in atTop, (A n).card ≤ M)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ ∫ ω, |((Sset n).card : ℝ)⁻¹ * ∑ i ∈ Sset n,
      (β n i * φ (cxIter f (W n ω) l (A n) i) -
        β n i * ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)| ^ b ∂(P n))
      atTop (𝓝 0) := by
  have hδ : Tendsto (fun n ↦ ((Sset n).card : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hSset
  have hδ0 : ∀ᶠ n in atTop, 0 ≤ ((Sset n).card : ℝ)⁻¹ :=
    Eventually.of_forall fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hpw := prop_AMP1_weighted hK ht hW f M l zero_le_one hδ0 hδ hφ hb
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hSset.eventually_ge_atTop 1, hpw ε hε, hA] with n hcard hpw_n hAn
  let w : Fin n → ℝ := fun i ↦ if i ∈ Sset n then ((Sset n).card : ℝ)⁻¹ * β n i else 0
  have hcard_pos : (0 : ℝ) < (Sset n).card := by linarith
  have hw_sum : ∑ i : Fin n, |w i| ≤ 1 := by
    have h1 : ∑ i : Fin n, |w i| = ∑ i ∈ Sset n, ((Sset n).card : ℝ)⁻¹ * |β n i| := by
      rw [← Finset.sum_subset (Finset.subset_univ (Sset n)) (fun i _ hi ↦ by simp [w, hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [w, hi, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    rw [h1]
    calc ∑ i ∈ Sset n, ((Sset n).card : ℝ)⁻¹ * |β n i|
        ≤ ∑ _i ∈ Sset n, ((Sset n).card : ℝ)⁻¹ * 1 := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hβ n i hi) (inv_nonneg.mpr hcard_pos.le)
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']
  have hw_max : ∀ i : Fin n, |w i| ≤ ((Sset n).card : ℝ)⁻¹ := fun i ↦ by
    by_cases hi : i ∈ Sset n
    · simp only [w, hi, ↓reduceIte, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hcard_pos.le) (hβ n i hi)
    · simp only [w, hi, ↓reduceIte, abs_zero]
      exact inv_nonneg.mpr hcard_pos.le
  have heq : (fun ω ↦ ∑ i : Fin n, w i * (φ (cxIter f (W n ω) l (A n) i) -
        ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)) =
      fun ω ↦ ((Sset n).card : ℝ)⁻¹ * ∑ i ∈ Sset n,
        (β n i * φ (cxIter f (W n ω) l (A n) i) -
          β n i * ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1) := by
    ext ω
    have hflt : ∑ i : Fin n, w i * (φ (cxIter f (W n ω) l (A n) i) -
        ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1) =
        ∑ i ∈ Sset n, w i * (φ (cxIter f (W n ω) l (A n) i) -
          ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Sset n))]
      intro i _ hi; simp [w, hi]
    rw [hflt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [w, hi, ↓reduceIte]; ring
  have hint_eq : ∫ ω, |((Sset n).card : ℝ)⁻¹ * ∑ i ∈ Sset n,
      (β n i * φ (cxIter f (W n ω) l (A n) i) -
        β n i * ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)| ^ b ∂(P n) =
      ∫ ω, |∑ i : Fin n, w i * (φ (cxIter f (W n ω) l (A n) i) -
        ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)| ^ b ∂(P n) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      congrArg (fun x ↦ |x| ^ b) (congrFun heq ω).symm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _), hint_eq]
  exact hpw_n (A n) hAn w hw_sum hw_max

/-- **Proposition 13** (Equation (20), `arxiv.tex`, lines 1323--1343):
for any pseudo-Lipschitz $\varphi \in \mathrm{PL}$, any $k, l \in \mathbb{N}$, any sequence of spin
sets $\mathcal{S}^{(n)} \subset [n]$ with $|\mathcal{S}^{(n)}| \to \infty$, any weights
$|\beta^{(n)}_i| \le 1$, any cavity sets $A^{(n)}_l \subset [n]$ with $|A^{(n)}_l| = k - l$
eventually in $n$ (avoiding the finite-$n$ vacuity at $n < k - l$), and any $b > 0$,
$\mathbb{E}\left| |\mathcal{S}^{(n)}|^{-1} \sum_{i \in \mathcal{S}^{(n)}}
  (\beta^{(n)}_i \varphi(\check{x}^{(n), l}_{(A_l^{(n)}), i}) -
   \beta^{(n)}_i \mathbb{E}\varphi(\widecheck{X}^{(n), l}_i)) \right|^b \to 0$. -/
theorem prop_AMP1
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) (hW : IsSKMatrixSeq t S P W)
    (f : Polynomial ℝ) {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (k l : ℕ)
    (Sset : ∀ n : ℕ, Finset (Fin n))
    (hSset : Tendsto (fun n ↦ ((Sset n).card : ℝ)) atTop atTop)
    (β : ∀ n : ℕ, Fin n → ℝ) (hβ : ∀ n : ℕ, ∀ i ∈ Sset n, |β n i| ≤ 1)
    (A : ∀ n : ℕ, Finset (Fin n)) (hA : ∀ᶠ n in atTop, (A n).card = k - l)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ ∫ ω, |((Sset n).card : ℝ)⁻¹ * ∑ i ∈ Sset n,
      (β n i * φ (cxIter f (W n ω) l (A n) i) -
        β n i * ∫ ξ, φ (Real.sqrt (cqIter t (S n) f l i) * ξ) ∂gaussianReal 0 1)| ^ b ∂(P n))
      atTop (𝓝 0) :=
  tendsto_cxIter_weighted_pl hK ht hW f hφ k l Sset hSset β hβ A
    (hA.mono fun _ hn ↦ hn.le.trans (Nat.sub_le k l)) hb

end Papers.arxiv_2604_25535
