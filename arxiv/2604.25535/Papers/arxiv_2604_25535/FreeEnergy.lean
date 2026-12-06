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

public import Papers.arxiv_2604_25535.FreeEnergyTheorem

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Asymptotic Free Energy and Banded Toeplitz Reduction

Top-level free-energy module re-exporting `replicaOverlap`, `lemma_R12`, `theorem_freeEnergy`,
`cRow_eq_one_of_doublyStochastic`, `asympFreeEnergy_eq_bistoFreeEnergy`, and `corollary_bisto`,
and proving **Corollary 4** for banded Toeplitz variance profiles via
circulant completion, product-Gaussian coupling, and Jensen's inequality.

## Main declarations

- `Papers.arxiv_2604_25535.banded_sum_one_eq_zero`: impossibility of
  $\sum_{k=0}^{n-1} \psi^{(n)}(k) = 1/2$ at $n = 1$ (or whenever $K_n < 1$) under
  $\mathrm{supp}(\psi^{(n)}) \subseteq \{1, \ldots, K_n\}$.
- `Papers.arxiv_2604_25535.corollary_band`: **Corollary 4**: for a
  banded Toeplitz variance profile $s^{(n)}_{ij} = \psi^{(n)}(|i - j|)$ with
  $\mathrm{supp}(\psi^{(n)}) \subseteq \{1, \ldots, K_n\}$, $\psi^{(n)}(i) \le C_s / K_n$,
  $\sum_i \psi^{(n)}(i) = 1/2$ eventually in $n$, $K_n \to \infty$, $K_n / n \to 0$, and
  $0 < t < \log 2$, the SK free energy converges to the scalar high-temperature limit
  $\log 2 + \mathbb{E}\log\cosh(\sqrt{q}\xi + h) + \frac{t}{4}(1 - q/t)^2$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 1 (`arxiv.tex`, lines 391--398): Corollary 4.
  - Appendix B (`arxiv.tex`, lines 2115--2158): proof of Corollary 4.

## Formalization Notes

- At $n = 1$ (and whenever $K_n < 1$), $\mathrm{supp}(\psi^{(n)}) \subseteq \{1, \ldots, K_n\}$
  forces $\sum_{k=0}^{n-1} \psi^{(n)}(k) = 0 \ne 1/2$ (`banded_sum_one_eq_zero`); hence
  `corollary_band` assumes $\sum_{k=0}^{n-1} \psi^{(n)}(k) = 1/2$ eventually
  (`∀ᶠ n in atTop`).
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Product-Gaussian exponential moment and log-partition integrability -/

private lemma integrable_and_integral_exp_sum_mul_fin_gaussianReal :
    ∀ (m : ℕ) (a : Fin m → ℝ),
      Integrable (fun z : Fin m → ℝ ↦ Real.exp (∑ i : Fin m, a i * z i))
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) ∧
        (∫ z : Fin m → ℝ, Real.exp (∑ i : Fin m, a i * z i)
            ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)) =
          Real.exp ((∑ i : Fin m, a i ^ 2) / 2)
  | 0, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, zero_div]
      exact ⟨integrable_const 1, by simp⟩
  | m + 1, a => by
      have ih := integrable_and_integral_exp_sum_mul_fin_gaussianReal m (fun j ↦ a j.succ)
      let μ₀ : Measure ℝ := gaussianReal 0 1
      let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ₀
      let μ : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ μ₀
      let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e μ (μ₀.prod ν) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₀) 0
      let f : ℝ → ℝ := fun x ↦ Real.exp (a 0 * x)
      let g : (Fin m → ℝ) → ℝ := fun y ↦ Real.exp (∑ j : Fin m, a j.succ * y j)
      have hf_int : Integrable f μ₀ := integrable_exp_mul_gaussianReal (a 0)
      have hg_int : Integrable g ν := ih.1
      have hf_val : ∫ x, f x ∂μ₀ = Real.exp (a 0 ^ 2 / 2) := by
        have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (a 0)
        simpa [f, μ₀, ProbabilityTheory.mgf] using hmgf
      have he_eq : (fun z : Fin (m + 1) → ℝ ↦ Real.exp (∑ i : Fin (m + 1), a i * z i)) =
          (fun p : ℝ × (Fin m → ℝ) ↦ f p.1 * g p.2) ∘ e := by
        ext z
        have he_eval : e z = (z 0, fun j : Fin m ↦ z j.succ) := by
          refine Prod.ext (by simp [e, MeasurableEquiv.piFinSuccAbove_apply]) (funext fun j ↦ ?_)
          simp [e, MeasurableEquiv.piFinSuccAbove_apply]
          rfl
        dsimp only [Function.comp_apply, f, g]
        rw [he_eval, Fin.sum_univ_succ, Real.exp_add]
      refine ⟨?_, ?_⟩
      · rw [he_eq]
        exact hmp.integrable_comp_of_integrable (hf_int.mul_prod hg_int)
      · rw [he_eq]
        change ∫ z, (fun p : ℝ × (Fin m → ℝ) ↦ f p.1 * g p.2) (e z) ∂μ = _
        rw [hmp.integral_comp' (fun p : ℝ × (Fin m → ℝ) ↦ f p.1 * g p.2),
          integral_prod_mul, hf_val, ih.2, ← Real.exp_add, Fin.sum_univ_succ]
        congr 1
        ring

private lemma integrable_and_integral_exp_sum_mul_pi_gaussianReal
    {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Integrable (fun z : ι → ℝ ↦ Real.exp (∑ i : ι, a i * z i))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ∧
      (∫ z : ι → ℝ, Real.exp (∑ i : ι, a i * z i)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) =
        Real.exp ((∑ i : ι, a i ^ 2) / 2) := by
  let m : ℕ := Fintype.card ι
  let f : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let μ_fin : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let μ_ι : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let e : (Fin m → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) f
  have hmp : MeasurePreserving e μ_fin μ_ι :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 1) f
  have hfin := integrable_and_integral_exp_sum_mul_fin_gaussianReal m (fun j ↦ a (f j))
  have he_eq : (fun z : ι → ℝ ↦ Real.exp (∑ i : ι, a i * z i)) =
      (fun w : Fin m → ℝ ↦ Real.exp (∑ j : Fin m, a (f j) * w j)) ∘ e.symm := by
    ext z
    dsimp only [Function.comp_apply]
    congr 1
    rw [← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : e (e.symm z) (f j) = z (f j) := congrFun (e.apply_symm_apply z) (f j)
    have h2 : e (e.symm z) (f j) = (e.symm z) j :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι ↦ ℝ) f (e.symm z) j
    rw [← h2, h1]
  have hsq : ∑ i : ι, a i ^ 2 = ∑ j : Fin m, a (f j) ^ 2 := (Equiv.sum_comp f _).symm
  refine ⟨?_, ?_⟩
  · rw [he_eq]
    exact (hmp.symm e).integrable_comp_of_integrable hfin.1
  · rw [he_eq, hsq]
    change ∫ z, (fun w : Fin m → ℝ ↦ Real.exp (∑ j : Fin m, a (f j) * w j)) (e.symm z)
        ∂μ_ι = _
    rw [(hmp.symm e).integral_comp' (fun w : Fin m → ℝ ↦ Real.exp (∑ j : Fin m, a (f j) * w j))]
    exact hfin.2

private lemma integrable_log_skPartition_canonical {n : ℕ} (t : ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Integrable (fun g : UpperTriIdx n → ℝ ↦
        Real.log (skPartition (canonicalSKMatrix t S₀ g) h))
      (stdUpperGaussianMeasure n) := by
  have hmeas_log : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
      Real.log (skPartition M h) := by
    simp_rw [skPartition_eq_sum]
    exact ((continuous_sum_finset _ fun σ _ ↦ by
      simp_rw [skHamiltonian_eq]
      exact Real.continuous_exp.comp ((continuous_const.mul
        (continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
          ((show Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j from
            (continuous_apply j).comp (continuous_apply i)).mul
            continuous_const).mul continuous_const)).add continuous_const)).log
      fun M ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').measurable
  let μ := stdUpperGaussianMeasure n
  have hW_int : ∀ i j : Fin n,
      Integrable (fun g : UpperTriIdx n → ℝ ↦ |canonicalSKMatrix t S₀ g i j|) μ := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have heq : (fun g : UpperTriIdx n → ℝ ↦ |canonicalSKMatrix t S₀ g i j|) =
          fun g ↦ Real.sqrt (t * S₀ i j) * |g ⟨(i, j), hlt⟩| := by
        ext g
        simp only [canonicalSKMatrix_apply_of_lt _ _ _ hlt, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [μ]
      rw [heq, stdUpperGaussianMeasure_def]
      exact (integrable_pi_gaussianReal_abs_coord (⟨(i, j), hlt⟩ : UpperTriIdx n)).const_mul _
    · have heq : (fun g : UpperTriIdx n → ℝ ↦ |canonicalSKMatrix t S₀ g i i|) = fun _ ↦ 0 := by
        ext g; simp
      rw [heq]; exact integrable_const 0
    · have heq : (fun g : UpperTriIdx n → ℝ ↦ |canonicalSKMatrix t S₀ g i j|) =
          fun g ↦ Real.sqrt (t * S₀ j i) * |g ⟨(j, i), hgt⟩| := by
        ext g
        simp only [canonicalSKMatrix_apply_of_gt _ _ _ hgt, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      dsimp only [μ]
      rw [heq, stdUpperGaussianMeasure_def]
      exact (integrable_pi_gaussianReal_abs_coord (⟨(j, i), hgt⟩ : UpperTriIdx n)).const_mul _
  have hsumW : Integrable (fun g : UpperTriIdx n → ℝ ↦
      ∑ i : Fin n, ∑ j : Fin n, |canonicalSKMatrix t S₀ g i j|) μ :=
    integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hW_int i j
  have hbound_int : Integrable (fun g : UpperTriIdx n → ℝ ↦
      (n : ℝ) * Real.log 2 +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, |canonicalSKMatrix t S₀ g i j|) +
        (n : ℝ) * |h| + 0) μ :=
    ((integrable_const ((n : ℝ) * Real.log 2)).fun_add (hsumW.const_mul (1 / 2 : ℝ))
      |>.fun_add (integrable_const ((n : ℝ) * |h|))).fun_add (integrable_const 0)
  refine hbound_int.mono'
    (hmeas_log.comp (measurable_canonicalSKMatrix t S₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, ← interpPartition_one (canonicalSKMatrix t S₀ g) h 0]
  have hle := abs_log_interpPartition_le (n := n) (u := 1) ⟨zero_le_one, le_rfl⟩
    (canonicalSKMatrix t S₀ g) h 0
  simpa using hle

/-! ### Banded Toeplitz circulant completion and Corollary 4 -/

private lemma sum_skGibbsMeasure_real_singleton {n : ℕ}
    (W₀ : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    ∑ σ : Fin n → Bool, (skGibbsMeasure W₀ h).real {σ} = 1 := by
  simp_rw [skGibbsMeasure_real_singleton, ← Finset.sum_div, ← skPartition_eq_sum]
  exact div_self (skPartition_pos W₀ h).ne'

private lemma banded_circulant_coupling_bounds {n : ℕ} (hn : 2 ≤ n)
    {ψf : ℕ → ℝ} {K t : ℝ} (ht0 : 0 ≤ t) (hK0 : 0 ≤ K)
    (h2K : 2 * K < (n : ℝ)) (hψ_nn : ∀ k : ℕ, 0 ≤ ψf k)
    (hψ_sum : ∑ k : Fin n, ψf k.1 = 1 / 2)
    (hψ_supp : ∀ k : ℕ, k = 0 ∨ K < (k : ℝ) → ψf k = 0)
    (h : ℝ) :
    let S_band : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ ψf (Int.natAbs ((i : ℤ) - j))
    let S_wrap : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else ψf (n - Int.natAbs ((i : ℤ) - j))
    let S_circ : Matrix (Fin n) (Fin n) ℝ := S_band + S_wrap
    skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_band) h ≤
      skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_circ) h ∧
    skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_circ) h ≤
      skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_band) h +
        (t / 4) * (K / (n : ℝ)) := by
  classical
  let S_band : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ψf (Int.natAbs ((i : ℤ) - j))
  let S_wrap : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else ψf (n - Int.natAbs ((i : ℤ) - j))
  let S_circ : Matrix (Fin n) (Fin n) ℝ := S_band + S_wrap
  have hn_pos : 0 < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hS_band_symm : S_band.IsSymm := by
    ext i j; simp only [S_band, Matrix.transpose_apply, Matrix.of_apply]
    rw [show Int.natAbs ((j : ℤ) - i) = Int.natAbs ((i : ℤ) - j) by
      rw [← Int.natAbs_neg]; ring_nf]
  have hS_wrap_symm : S_wrap.IsSymm := by
    ext i j; simp only [S_wrap, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [show Int.natAbs ((j : ℤ) - i) = Int.natAbs ((i : ℤ) - j) by
        rw [← Int.natAbs_neg]; ring_nf]
  have hS_band_diag : ∀ i : Fin n, S_band i i = 0 := fun i ↦ by
    simp [S_band, hψ_supp 0 (.inl rfl)]
  have hS_wrap_diag : ∀ i : Fin n, S_wrap i i = 0 := fun i ↦ by simp [S_wrap]
  let p : UpperTriIdx n → Prop := fun e ↦
    e.1.2.1 - e.1.1.1 ≤ n - (e.1.2.1 - e.1.1.1)
  have hwrap_zero_of_p : ∀ e : UpperTriIdx n, p e → S_wrap e.1.1 e.1.2 = 0 := by
    intro e hp
    have hlt : e.1.1 < e.1.2 := e.2
    have hne : e.1.1 ≠ e.1.2 := hlt.ne
    have hnat : Int.natAbs ((e.1.1 : ℤ) - e.1.2) = e.1.2.1 - e.1.1.1 := by omega
    have hgtK : K < ((n - (e.1.2.1 - e.1.1.1) : ℕ) : ℝ) := by
      have h2 : n ≤ 2 * (n - (e.1.2.1 - e.1.1.1)) := by
        dsimp only [p] at hp; omega
      have h2r : (n : ℝ) ≤ 2 * ((n - (e.1.2.1 - e.1.1.1) : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    simp only [S_wrap, Matrix.of_apply, hne, ↓reduceIte, hnat]
    exact hψ_supp _ (Or.inr hgtK)
  have hband_zero_of_not_p : ∀ e : UpperTriIdx n, ¬ p e → S_band e.1.1 e.1.2 = 0 := by
    intro e hnp
    have hlt : e.1.1 < e.1.2 := e.2
    have hnat : Int.natAbs ((e.1.1 : ℤ) - e.1.2) = e.1.2.1 - e.1.1.1 := by omega
    have hgtK : K < ((e.1.2.1 - e.1.1.1 : ℕ) : ℝ) := by
      have h2 : n < 2 * (e.1.2.1 - e.1.1.1) := by
        dsimp only [p] at hnp; omega
      have h2r : (n : ℝ) < 2 * ((e.1.2.1 - e.1.1.1 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    simp only [S_band, Matrix.of_apply, hnat]
    exact hψ_supp _ (Or.inr hgtK)
  have hsqrt_split : ∀ i j : Fin n,
      Real.sqrt (t * S_circ i j) =
        Real.sqrt (t * S_band i j) + Real.sqrt (t * S_wrap i j) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · let e : UpperTriIdx n := ⟨(i, j), hlt⟩
      by_cases hp : p e
      · have hw : S_wrap i j = 0 := hwrap_zero_of_p e hp
        simp [S_circ, hw]
      · have hb : S_band i j = 0 := hband_zero_of_not_p e hp
        simp [S_circ, hb]
    · simp [S_circ, hS_band_diag i, hS_wrap_diag i]
    · let e : UpperTriIdx n := ⟨(j, i), hgt⟩
      rw [show S_circ i j = S_circ j i by
        simp [S_circ, hS_band_symm.apply j i, hS_wrap_symm.apply j i],
        hS_band_symm.apply j i, hS_wrap_symm.apply j i]
      by_cases hp : p e
      · have hw : S_wrap j i = 0 := hwrap_zero_of_p e hp
        simp [S_circ, hw]
      · have hb : S_band j i = 0 := hband_zero_of_not_p e hp
        simp [S_circ, hb]
  have hmat_split : ∀ g : UpperTriIdx n → ℝ,
      canonicalSKMatrix t S_circ g =
        canonicalSKMatrix t S_band g + canonicalSKMatrix t S_wrap g := by
    intro g
    ext i j
    simp only [Matrix.add_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [canonicalSKMatrix_apply_of_lt _ _ _ hlt, hsqrt_split i j, add_mul]
    · simp
    · simp only [canonicalSKMatrix_apply_of_gt _ _ _ hgt, hsqrt_split j i, add_mul]
  let e_split : (UpperTriIdx n → ℝ) ≃ᵐ
      ({e : UpperTriIdx n // p e} → ℝ) × ({e : UpperTriIdx n // ¬ p e} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIdx n ↦ ℝ) p
  let μ₁ : Measure ({e : UpperTriIdx n // p e} → ℝ) :=
    Measure.pi fun _ : {e : UpperTriIdx n // p e} ↦ gaussianReal 0 1
  let μ₂ : Measure ({e : UpperTriIdx n // ¬ p e} → ℝ) :=
    Measure.pi fun _ : {e : UpperTriIdx n // ¬ p e} ↦ gaussianReal 0 1
  have hmp : MeasurePreserving e_split (stdUpperGaussianMeasure n) (μ₁.prod μ₂) := by
    rw [stdUpperGaussianMeasure_def]
    exact measurePreserving_piEquivPiSubtypeProd
      (fun _ : UpperTriIdx n ↦ gaussianReal 0 1) p
  let W₁ (g₁ : {e : UpperTriIdx n // p e} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    canonicalSKMatrix t S_band (fun e ↦ if hp : p e then g₁ ⟨e, hp⟩ else 0)
  let E₂ (g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ) (σ : Fin n → Bool) : ℝ :=
    ∑ e : {e : UpperTriIdx n // ¬ p e},
      Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * g₂ e *
        (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))
  let Z₁ (g₁ : {e : UpperTriIdx n // p e} → ℝ) : ℝ := skPartition (W₁ g₁) h
  let Z_circ (g₁ : {e : UpperTriIdx n // p e} → ℝ)
      (g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ) : ℝ :=
    ∑ σ : Fin n → Bool, Real.exp (skHamiltonian (W₁ g₁) h σ + E₂ g₂ σ)
  have hW_eq : ∀ (g₁ : {e : UpperTriIdx n // p e} → ℝ)
      (g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ),
      canonicalSKMatrix t S_band (e_split.symm (g₁, g₂)) = W₁ g₁ := by
    intro g₁ g₂
    ext i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [W₁, canonicalSKMatrix_apply_of_lt _ _ _ hlt, e_split,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hp : p ⟨(i, j), hlt⟩
      · simp [hp]
      · simp [hp, hband_zero_of_not_p ⟨(i, j), hlt⟩ hp]
    · simp [W₁]
    · simp only [W₁, canonicalSKMatrix_apply_of_gt _ _ _ hgt, e_split,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hp : p ⟨(j, i), hgt⟩
      · simp [hp]
      · simp [hp, hband_zero_of_not_p ⟨(j, i), hgt⟩ hp]
  have hH_circ_eq : ∀ (g₁ : {e : UpperTriIdx n // p e} → ℝ)
      (g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ) (σ : Fin n → Bool),
      skHamiltonian (canonicalSKMatrix t S_circ (e_split.symm (g₁, g₂))) h σ =
        skHamiltonian (W₁ g₁) h σ + E₂ g₂ σ := by
    intro g₁ g₂ σ
    rw [hmat_split, hW_eq, skHamiltonian_eq, skHamiltonian_eq]
    have hadd_quad :
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (W₁ g₁ + canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂))) i j *
            isingSpin (σ i) * isingSpin (σ j) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          W₁ g₁ i j * isingSpin (σ i) * isingSpin (σ j) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂)) i j *
            isingSpin (σ i) * isingSpin (σ j) := by
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
    have hsym_wrap : ∀ i j : Fin n,
        canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂)) i j *
          isingSpin (σ i) * isingSpin (σ j) =
        canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂)) j i *
          isingSpin (σ j) * isingSpin (σ i) := fun i j ↦ by
      rw [(isSymm_canonicalSKMatrix t S_wrap _).apply i j]; ring
    have hdiag_wrap : ∀ i : Fin n,
        canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂)) i i *
          isingSpin (σ i) * isingSpin (σ i) = 0 := fun i ↦ by
      rw [canonicalSKMatrix_apply_self, zero_mul, zero_mul]
    have hE_eq :
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂)) i j *
            isingSpin (σ i) * isingSpin (σ j) =
        E₂ g₂ σ := by
      rw [sum_symm_diag_zero_eq_two_mul_upperTri hsym_wrap hdiag_wrap,
        show (1 / 2 : ℝ) * (2 * ∑ e : UpperTriIdx n, _) =
          ∑ e : UpperTriIdx n,
            canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂)) e.1.1 e.1.2 *
              isingSpin (σ e.1.1) * isingSpin (σ e.1.2) by ring]
      rw [← Fintype.sum_subtype_add_sum_subtype p]
      have hp_zero : ∑ e : {e : UpperTriIdx n // p e},
          canonicalSKMatrix t S_wrap (e_split.symm (g₁, g₂)) e.1.1.1 e.1.1.2 *
            isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ by
          rw [canonicalSKMatrix_apply_of_lt _ _ _ e.1.2, hwrap_zero_of_p e.1 e.2]
          simp
      rw [hp_zero, zero_add]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [canonicalSKMatrix_apply_of_lt _ _ _ e.1.2,
        show (⟨(e.1.1.1, e.1.1.2), e.1.2⟩ : UpperTriIdx n) = e.1 from rfl]
      dsimp only [e_split]
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      dsimp only
      rw [dite_eq_right e.2]
      ring
    rw [hadd_quad, hE_eq]
    ring
  have hZ_circ_eq : ∀ (g₁ : {e : UpperTriIdx n // p e} → ℝ)
      (g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ),
      skPartition (canonicalSKMatrix t S_circ (e_split.symm (g₁, g₂))) h = Z_circ g₁ g₂ := by
    intro g₁ g₂
    rw [skPartition_eq_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ congrArg Real.exp (hH_circ_eq g₁ g₂ σ)
  have hZ_circ_pos : ∀ g₁ g₂, 0 < Z_circ g₁ g₂ := fun g₁ g₂ ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hint_band_log : Integrable (fun g₁ ↦ Real.log (Z₁ g₁)) μ₁ := by
    have h0 := integrable_log_skPartition_canonical t S_band h
    have hcomp := (hmp.symm e_split).integrable_comp_of_integrable h0
    have hpeq : (fun p : ({e : UpperTriIdx n // p e} → ℝ) × ({e : UpperTriIdx n // ¬ p e} → ℝ) ↦
          Real.log (skPartition (canonicalSKMatrix t S_band (e_split.symm p)) h)) =
        fun p ↦ Real.log (Z₁ p.1) := by
      ext ⟨g₁, g₂⟩; simp [Z₁, hW_eq g₁ g₂]
    change Integrable (fun q ↦
        Real.log (skPartition (canonicalSKMatrix t S_band (e_split.symm q)) h))
      (μ₁.prod μ₂) at hcomp
    rw [hpeq] at hcomp
    simpa [integral_const, probReal_univ] using hcomp.integral_prod_left
  have hint_circ_prod :
      Integrable (fun p : ({e : UpperTriIdx n // p e} → ℝ) × ({e : UpperTriIdx n // ¬ p e} → ℝ) ↦
        Real.log (Z_circ p.1 p.2)) (μ₁.prod μ₂) := by
    have h0 := integrable_log_skPartition_canonical t S_circ h
    have hcomp := (hmp.symm e_split).integrable_comp_of_integrable h0
    refine hcomp.congr (Filter.Eventually.of_forall fun ⟨g₁, g₂⟩ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hZ_circ_eq g₁ g₂]
  have hint_circ_g₂ : ∀ g₁ : {e : UpperTriIdx n // p e} → ℝ,
      Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
        Real.log (Z_circ g₁ g₂)) μ₂ := by
    intro g₁
    have hcont_Z : Continuous fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦ Z_circ g₁ g₂ :=
      continuous_sum_finset _ fun σ _ ↦ Real.continuous_exp.comp (continuous_const.add
        (continuous_sum_finset _ fun e _ ↦
          (continuous_const.mul (continuous_apply e)).mul continuous_const))
    have hmeas_log : Measurable fun g₂ ↦ Real.log (Z_circ g₁ g₂) :=
      (hcont_Z.log fun g₂ ↦ (hZ_circ_pos g₁ g₂).ne').measurable
    let B₀ : ℝ := ∑ σ : Fin n → Bool, |skHamiltonian (W₁ g₁) h σ|
    have hB_int : Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
        (n : ℝ) * Real.log 2 + (B₀ + ∑ e : {e : UpperTriIdx n // ¬ p e},
          Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * |g₂ e|)) μ₂ :=
      (integrable_const ((n : ℝ) * Real.log 2)).fun_add
        ((integrable_const B₀).fun_add
          (integrable_sum_finset Finset.univ fun e _ ↦
            (integrable_pi_gaussianReal_abs_coord e).const_mul _))
    refine hB_int.mono' hmeas_log.aestronglyMeasurable (Filter.Eventually.of_forall fun g₂ ↦ ?_)
    let B : ℝ := B₀ + ∑ e : {e : UpperTriIdx n // ¬ p e},
      Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * |g₂ e|
    have hpt_bdd : ∀ σ : Fin n → Bool, |skHamiltonian (W₁ g₁) h σ + E₂ g₂ σ| ≤ B := fun σ ↦ by
      have hH_le : |skHamiltonian (W₁ g₁) h σ| ≤ B₀ :=
        Finset.single_le_sum (f := fun τ ↦ |skHamiltonian (W₁ g₁) h τ|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
      have hE_le : |E₂ g₂ σ| ≤ ∑ e : {e : UpperTriIdx n // ¬ p e},
          Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * |g₂ e| := by
        dsimp only [E₂]
        calc |∑ e : {e : UpperTriIdx n // ¬ p e}, _|
            ≤ ∑ e : {e : UpperTriIdx n // ¬ p e},
                |Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * g₂ e *
                  (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ e : {e : UpperTriIdx n // ¬ p e},
                Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * |g₂ e| := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
                abs_isingSpin, abs_isingSpin, mul_one, mul_one]
      exact (abs_add_le _ _).trans (add_le_add hH_le hE_le)
    have hlo : (2 : ℝ) ^ n * Real.exp (-B) ≤ Z_circ g₁ g₂ := by
      calc (2 : ℝ) ^ n * Real.exp (-B)
          = ∑ _σ : Fin n → Bool, Real.exp (-B) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ Z_circ g₁ g₂ := Finset.sum_le_sum fun σ _ ↦
            Real.exp_le_exp.mpr (neg_le_of_abs_le (hpt_bdd σ))
    have hhi : Z_circ g₁ g₂ ≤ (2 : ℝ) ^ n * Real.exp B := by
      calc Z_circ g₁ g₂
          ≤ ∑ _σ : Fin n → Bool, Real.exp B :=
            Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr (le_of_abs_le (hpt_bdd σ))
        _ = (2 : ℝ) ^ n * Real.exp B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlog_lo : (n : ℝ) * Real.log 2 - B ≤ Real.log (Z_circ g₁ g₂) := by
      have h1 := Real.log_le_log (by positivity) hlo
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow,
        Real.log_exp, ← sub_eq_add_neg] at h1
    have hlog_hi : Real.log (Z_circ g₁ g₂) ≤ (n : ℝ) * Real.log 2 + B := by
      have h1 := Real.log_le_log (hZ_circ_pos g₁ g₂) hhi
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
    have hlog2 : 0 ≤ (n : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg one_le_two)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hF_band_eq :
      skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_band) h =
        (n : ℝ)⁻¹ * ∫ g₁ : {e : UpperTriIdx n // p e} → ℝ, Real.log (Z₁ g₁) ∂μ₁ := by
    rw [skFreeEnergy_def]
    congr 1
    rw [← (hmp.symm e_split).integral_comp'
      (fun g ↦ Real.log (skPartition (canonicalSKMatrix t S_band g) h))]
    have heq : (fun q : ({e : UpperTriIdx n // p e} → ℝ) × ({e : UpperTriIdx n // ¬ p e} → ℝ) ↦
          Real.log (skPartition (canonicalSKMatrix t S_band (e_split.symm q)) h)) =
        fun q ↦ Real.log (Z₁ q.1) * (1 : ℝ) := by
      ext ⟨g₁, g₂⟩; simp [Z₁, hW_eq g₁ g₂]
    change ∫ q, Real.log (skPartition (canonicalSKMatrix t S_band (e_split.symm q)) h)
        ∂(μ₁.prod μ₂) = _
    rw [heq, integral_prod_mul (fun g₁ ↦ Real.log (Z₁ g₁)) (fun _ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one]
  have hF_circ_eq :
      skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_circ) h =
        (n : ℝ)⁻¹ * ∫ g₁ : {e : UpperTriIdx n // p e} → ℝ,
          ∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, Real.log (Z_circ g₁ g₂) ∂μ₂ ∂μ₁ := by
    rw [skFreeEnergy_def]
    congr 1
    rw [← (hmp.symm e_split).integral_comp'
      (fun g ↦ Real.log (skPartition (canonicalSKMatrix t S_circ g) h))]
    have heq : (fun q : ({e : UpperTriIdx n // p e} → ℝ) × ({e : UpperTriIdx n // ¬ p e} → ℝ) ↦
          Real.log (skPartition (canonicalSKMatrix t S_circ (e_split.symm q)) h)) =
        fun q ↦ Real.log (Z_circ q.1 q.2) := by
      ext ⟨g₁, g₂⟩; exact congrArg Real.log (hZ_circ_eq g₁ g₂)
    change ∫ q, Real.log (skPartition (canonicalSKMatrix t S_circ (e_split.symm q)) h)
        ∂(μ₁.prod μ₂) = _
    rw [heq, integral_prod _ hint_circ_prod]
  have hint_out_circ :
      Integrable (fun g₁ : {e : UpperTriIdx n // p e} → ℝ ↦
        ∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, Real.log (Z_circ g₁ g₂) ∂μ₂) μ₁ :=
    hint_circ_prod.integral_prod_left
  have hcoord : ∀ e : {e : UpperTriIdx n // ¬ p e},
      Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦ g₂ e) μ₂ := fun e ↦
    (integrable_pi_gaussianReal_abs_coord e).mono'
      (measurable_pi_apply e).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g₂ ↦ by simp [Real.norm_eq_abs])
  have hE_int : ∀ σ : Fin n → Bool,
      Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦ E₂ g₂ σ) μ₂ := fun σ ↦
    integrable_sum_finset Finset.univ fun e _ ↦ by
      have heq : (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
            Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * g₂ e *
              (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))) =
          fun g₂ ↦ (Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) *
            (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))) * g₂ e := by ext g₂; ring
      rw [heq]
      exact (hcoord e).const_mul _
  have hE_mean_zero : ∀ σ : Fin n → Bool,
      ∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, E₂ g₂ σ ∂μ₂ = 0 := fun σ ↦ by
    dsimp only [E₂]
    rw [integral_finsetSum Finset.univ fun e _ ↦ by
      have heq : (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
            Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * g₂ e *
              (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))) =
          fun g₂ ↦ (Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) *
            (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))) * g₂ e := by ext g₂; ring
      rw [heq]
      exact (hcoord e).const_mul _]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have heq : (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
          Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) * g₂ e *
            (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))) =
        fun g₂ ↦ (Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) *
          (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))) * g₂ e := by ext g₂; ring
    rw [heq, integral_const_mul]
    have hmp_e := measurePreserving_eval (fun _ : {e : UpperTriIdx n // ¬ p e} ↦
      gaussianReal 0 1) e
    have heval : ∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, g₂ e ∂μ₂ = 0 := by
      have hm : AEMeasurable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦ g₂ e) μ₂ :=
        (measurable_pi_apply e).aemeasurable
      have hg : AEStronglyMeasurable (fun y : ℝ ↦ y) (Measure.map (fun g₂ ↦ g₂ e) μ₂) :=
        aestronglyMeasurable_id
      have h1 := integral_map hm hg
      rw [hmp_e.map_eq, integral_id_gaussianReal] at h1
      exact h1.symm
    rw [heval, mul_zero]
  have hlower_pt : ∀ g₁ : {e : UpperTriIdx n // p e} → ℝ,
      Real.log (Z₁ g₁) ≤
        ∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, Real.log (Z_circ g₁ g₂) ∂μ₂ := by
    intro g₁
    have hZ₁_pos : 0 < Z₁ g₁ := skPartition_pos (W₁ g₁) h
    have hpt : ∀ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ,
        Real.log (Z₁ g₁) + ∑ σ : Fin n → Bool,
          (skGibbsMeasure (W₁ g₁) h).real {σ} * E₂ g₂ σ ≤ Real.log (Z_circ g₁ g₂) := by
      intro g₂
      have hjensen := convexOn_exp.map_sum_le
        (t := (Finset.univ : Finset (Fin n → Bool)))
        (w := fun σ ↦ (skGibbsMeasure (W₁ g₁) h).real {σ})
        (p := fun σ ↦ E₂ g₂ σ)
        (fun σ _ ↦ ENNReal.toReal_nonneg)
        (sum_skGibbsMeasure_real_singleton (W₁ g₁) h)
        (fun _ _ ↦ Set.mem_univ _)
      have hsum_eq : ∑ σ : Fin n → Bool,
          (skGibbsMeasure (W₁ g₁) h).real {σ} • Real.exp (E₂ g₂ σ) = Z_circ g₁ g₂ / Z₁ g₁ := by
        simp_rw [smul_eq_mul, skGibbsMeasure_real_singleton, div_mul_eq_mul_div, ← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Real.exp_add]
      simp_rw [smul_eq_mul] at hjensen hsum_eq
      rw [hsum_eq] at hjensen
      have hlog := Real.log_le_log (Real.exp_pos _) hjensen
      rw [Real.log_exp, Real.log_div (hZ_circ_pos g₁ g₂).ne' hZ₁_pos.ne'] at hlog
      linarith
    have hint_gibbs : Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
        Real.log (Z₁ g₁) + ∑ σ : Fin n → Bool,
          (skGibbsMeasure (W₁ g₁) h).real {σ} * E₂ g₂ σ) μ₂ :=
      (integrable_const _).add (integrable_finsetSum Finset.univ fun σ _ ↦
        (hE_int σ).const_mul _)
    have hmono := integral_mono hint_gibbs (hint_circ_g₂ g₁) hpt
    have hmean_lhs : (∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ,
        (Real.log (Z₁ g₁) + ∑ σ : Fin n → Bool,
          (skGibbsMeasure (W₁ g₁) h).real {σ} * E₂ g₂ σ) ∂μ₂) = Real.log (Z₁ g₁) := by
      rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun σ _ ↦
          (hE_int σ).const_mul _),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun σ _ ↦ (hE_int σ).const_mul _]
      simp_rw [integral_const_mul, hE_mean_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rwa [hmean_lhs] at hmono
  have hlower : skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_band) h ≤
      skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_circ) h := by
    rw [hF_band_eq, hF_circ_eq]
    exact mul_le_mul_of_nonneg_left (integral_mono hint_band_log hint_out_circ hlower_pt)
      (inv_nonneg.mpr hn'.le)
  have hwrap_nn : ∀ i j : Fin n, 0 ≤ S_wrap i j := fun i j ↦ by
    dsimp only [S_wrap, Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · exact hψ_nn _
  let v : ℝ := ∑ e : {e : UpperTriIdx n // ¬ p e}, t * S_wrap e.1.1.1 e.1.1.2
  have hv_le : v ≤ t * K / 2 := by
    have hv_eq : v = t * ∑ e : {e : UpperTriIdx n // ¬ p e}, S_wrap e.1.1.1 e.1.1.2 := by
      dsimp only [v]; rw [← Finset.mul_sum]
    let k₀ : ℕ := Nat.floor K
    have hk₀_le : (k₀ : ℝ) ≤ K := Nat.floor_le hK0
    have hK_lt : K < ((k₀ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one K
    have hsub_le : ∑ e : {e : UpperTriIdx n // ¬ p e}, S_wrap e.1.1.1 e.1.1.2 ≤
        ∑ e : UpperTriIdx n, S_wrap e.1.1 e.1.2 := by
      have hadd := Fintype.sum_subtype_add_sum_subtype p
        (fun e : UpperTriIdx n ↦ S_wrap e.1.1 e.1.2)
      have h0 : 0 ≤ ∑ e : {e : UpperTriIdx n // p e}, S_wrap e.1.1.1 e.1.1.2 :=
        Finset.sum_nonneg fun e _ ↦ hwrap_nn _ _
      linarith
    have hall_eq : ∑ e : UpperTriIdx n, S_wrap e.1.1 e.1.2 =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then ψf (n - (j.1 - i.1)) else 0 := by
      let s : Finset (Fin n × Fin n) := Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2
      have hs : ∑ e : UpperTriIdx n, S_wrap e.1.1 e.1.2 =
          ∑ q ∈ s, S_wrap q.1 q.2 :=
        (Finset.sum_subtype s
          (fun q ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q)))
          (fun q ↦ S_wrap q.1 q.2)).symm
      rw [hs, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      split_ifs with hlt
      · have hne : i ≠ j := hlt.ne
        have hnat : Int.natAbs ((i : ℤ) - j) = j.1 - i.1 := by omega
        simp [S_wrap, hne, hnat]
      · rfl
    have hrow_zero : ∀ i : Fin n, k₀ ≤ i.1 →
        ∑ j : Fin n, (if i < j then ψf (n - (j.1 - i.1)) else 0) = 0 := fun i hi ↦
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hlt
        · have hjlt : j.1 < n := j.2
          have hge : k₀ + 1 ≤ n - (j.1 - i.1) := by omega
          have hgtK : K < ((n - (j.1 - i.1) : ℕ) : ℝ) :=
            hK_lt.trans_le (by exact_mod_cast hge)
          exact hψ_supp _ (Or.inr hgtK)
        · rfl
    have hrow_le : ∀ i : Fin n,
        ∑ j : Fin n, (if i < j then ψf (n - (j.1 - i.1)) else 0) ≤ 1 / 2 := fun i ↦ by
      let s_i : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i < j
      rw [← Finset.sum_filter]
      let f_i : Fin n → Fin n := fun j ↦
        if hlt : i < j then ⟨n - (j.1 - i.1), by omega⟩ else ⟨0, hn_pos⟩
      have hinj : Set.InjOn f_i (s_i : Set (Fin n)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : i < j₁ := (Finset.mem_filter.mp hj₁).2
        have h2 : i < j₂ := (Finset.mem_filter.mp hj₂).2
        dsimp only [f_i] at heq
        rw [dite_eq_left h1, dite_eq_left h2, Fin.ext_iff] at heq
        dsimp only at heq
        exact Fin.ext (by omega)
      have hmap : ∑ j ∈ s_i, ψf (n - (j.1 - i.1)) =
          ∑ k ∈ s_i.image f_i, ψf k.1 := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : i < j := (Finset.mem_filter.mp hj).2
        simp [f_i, hlt]
      rw [hmap, ← hψ_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hψ_nn k.1
    have hsplit_i : (∑ i : Fin n, ∑ j : Fin n, if i < j then ψf (n - (j.1 - i.1)) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₀),
          ∑ j : Fin n, if i < j then ψf (n - (j.1 - i.1)) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k₀)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < k₀),
          ∑ j : Fin n, (if i < j then ψf (n - (j.1 - i.1)) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hrow_zero i (not_lt.mp (Finset.mem_filter.mp hi).2)
      rw [hzero, add_zero]
    have hcard_le : (Finset.univ.filter (fun i : Fin n ↦ i.1 < k₀)).card ≤ k₀ := by
      let S_f := Finset.univ.filter (fun i : Fin n ↦ i.1 < k₀)
      have hsub : S_f.image Fin.val ⊆ Finset.range k₀ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      rw [← Finset.card_image_of_injective S_f Fin.val_injective]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_range k₀)
    have hsum_wrap : ∑ e : {e : UpperTriIdx n // ¬ p e}, S_wrap e.1.1.1 e.1.1.2 ≤
        K * (1 / 2) := by
      calc ∑ e : {e : UpperTriIdx n // ¬ p e}, S_wrap e.1.1.1 e.1.1.2
          ≤ ∑ e : UpperTriIdx n, S_wrap e.1.1 e.1.2 := hsub_le
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₀),
              ∑ j : Fin n, if i < j then ψf (n - (j.1 - i.1)) else 0 := hall_eq.trans hsplit_i
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k₀), (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hrow_le i
        _ = ((Finset.univ.filter (fun i : Fin n ↦ i.1 < k₀)).card : ℝ) * (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k₀ : ℝ) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ ≤ K * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hk₀_le (by positivity)
    calc v = t * ∑ e : {e : UpperTriIdx n // ¬ p e}, S_wrap e.1.1.1 e.1.1.2 := hv_eq
      _ ≤ t * (K * (1 / 2)) := mul_le_mul_of_nonneg_left hsum_wrap ht0
      _ = t * K / 2 := by ring
  have hupper_pt : ∀ g₁ : {e : UpperTriIdx n // p e} → ℝ,
      (∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, Real.log (Z_circ g₁ g₂) ∂μ₂) ≤
        Real.log (Z₁ g₁) + v / 2 := by
    intro g₁
    have hZ₁_pos : 0 < Z₁ g₁ := skPartition_pos (W₁ g₁) h
    let c₀ : ℝ := Z₁ g₁ * Real.exp (v / 2)
    have hc₀_pos : 0 < c₀ := mul_pos hZ₁_pos (Real.exp_pos _)
    have hterm_mgf : ∀ σ : Fin n → Bool,
        Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦ Real.exp (E₂ g₂ σ)) μ₂ ∧
        (∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, Real.exp (E₂ g₂ σ) ∂μ₂) =
          Real.exp (v / 2) := fun σ ↦ by
      let a : {e : UpperTriIdx n // ¬ p e} → ℝ := fun e ↦
        Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) *
          (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))
      have hE_eq : ∀ g₂, E₂ g₂ σ = ∑ e, a e * g₂ e := fun g₂ ↦
        Finset.sum_congr rfl fun e _ ↦ by dsimp only [a]; ring
      have ha_sq : ∑ e : {e : UpperTriIdx n // ¬ p e}, a e ^ 2 = v :=
        Finset.sum_congr rfl fun e _ ↦ by
          dsimp only [a]
          have hnn : 0 ≤ t * S_wrap e.1.1.1 e.1.1.2 := mul_nonneg ht0 (hwrap_nn _ _)
          have hs1 : isingSpin (σ e.1.1.1) ^ 2 = 1 := isingSpin_sq _
          have hs2 : isingSpin (σ e.1.1.2) ^ 2 = 1 := isingSpin_sq _
          calc (Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) *
                (isingSpin (σ e.1.1.1) * isingSpin (σ e.1.1.2))) ^ 2
              = Real.sqrt (t * S_wrap e.1.1.1 e.1.1.2) ^ 2 *
                  (isingSpin (σ e.1.1.1) ^ 2 * isingSpin (σ e.1.1.2) ^ 2) := by ring
            _ = t * S_wrap e.1.1.1 e.1.1.2 := by rw [Real.sq_sqrt hnn, hs1, hs2, mul_one, mul_one]
      have hmgf := integrable_and_integral_exp_sum_mul_pi_gaussianReal a
      simp_rw [← hE_eq] at hmgf
      rwa [ha_sq] at hmgf
    have hZ_circ_int : Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
        Z_circ g₁ g₂) μ₂ := by
      have heq : (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦ Z_circ g₁ g₂) =
          fun g₂ ↦ ∑ σ : Fin n → Bool,
            Real.exp (skHamiltonian (W₁ g₁) h σ) * Real.exp (E₂ g₂ σ) := by
        ext g₂; refine Finset.sum_congr rfl fun σ _ ↦ Real.exp_add _ _
      rw [heq]
      exact integrable_finsetSum Finset.univ fun σ _ ↦ (hterm_mgf σ).1.const_mul _
    have hZ_circ_exp :
        (∫ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ, Z_circ g₁ g₂ ∂μ₂) = c₀ := by
      have heq : (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦ Z_circ g₁ g₂) =
          fun g₂ ↦ ∑ σ : Fin n → Bool,
            Real.exp (skHamiltonian (W₁ g₁) h σ) * Real.exp (E₂ g₂ σ) := by
        ext g₂; refine Finset.sum_congr rfl fun σ _ ↦ Real.exp_add _ _
      rw [heq, integral_finsetSum Finset.univ fun σ _ ↦ (hterm_mgf σ).1.const_mul _]
      simp_rw [integral_const_mul, (hterm_mgf _).2, ← Finset.sum_mul, ← skPartition_eq_sum]
      dsimp only [c₀, Z₁]
    have hpt_le : ∀ g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ,
        Real.log (Z_circ g₁ g₂) - (Real.log (Z₁ g₁) + v / 2) ≤ Z_circ g₁ g₂ / c₀ - 1 := by
      intro g₂
      have hc₀_log : Real.log c₀ = Real.log (Z₁ g₁) + v / 2 := by
        rw [Real.log_mul hZ₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [← hc₀_log, ← Real.log_div (hZ_circ_pos g₁ g₂).ne' hc₀_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hZ_circ_pos g₁ g₂) hc₀_pos)
    have hint_l : Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
        Real.log (Z_circ g₁ g₂) - (Real.log (Z₁ g₁) + v / 2)) μ₂ :=
      (hint_circ_g₂ g₁).sub (integrable_const _)
    have hint_r : Integrable (fun g₂ : {e : UpperTriIdx n // ¬ p e} → ℝ ↦
        Z_circ g₁ g₂ / c₀ - 1) μ₂ :=
      (hZ_circ_int.div_const c₀).sub (integrable_const 1)
    have hmono := integral_mono hint_l hint_r hpt_le
    rw [integral_sub (hint_circ_g₂ g₁) (integrable_const _),
      integral_sub (hZ_circ_int.div_const c₀) (integrable_const 1),
      integral_div, hZ_circ_exp, div_self hc₀_pos.ne'] at hmono
    simp_rw [integral_const, probReal_univ, one_smul] at hmono
    linarith
  have hupper : skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_circ) h ≤
      skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t S_band) h +
        (t / 4) * (K / (n : ℝ)) := by
    rw [hF_circ_eq, hF_band_eq]
    have hint_ub : Integrable (fun g₁ : {e : UpperTriIdx n // p e} → ℝ ↦
        Real.log (Z₁ g₁) + v / 2) μ₁ := hint_band_log.add (integrable_const _)
    have hmono := integral_mono hint_out_circ hint_ub hupper_pt
    rw [integral_add hint_band_log (integrable_const _),
      integral_const, probReal_univ, one_smul] at hmono
    have h1 : (n : ℝ)⁻¹ * ∫ g₁, ∫ g₂, Real.log (Z_circ g₁ g₂) ∂μ₂ ∂μ₁ ≤
        (n : ℝ)⁻¹ * (∫ g₁, Real.log (Z₁ g₁) ∂μ₁ + v / 2) :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hn'.le)
    have h2 : (n : ℝ)⁻¹ * (v / 2) ≤ (t / 4) * (K / (n : ℝ)) := by
      have hdiv : (n : ℝ)⁻¹ * (v / 2) ≤ (n : ℝ)⁻¹ * ((t * K / 2) / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv_le zero_le_two)
          (inv_nonneg.mpr hn'.le)
      calc (n : ℝ)⁻¹ * (v / 2)
          ≤ (n : ℝ)⁻¹ * ((t * K / 2) / 2) := hdiv
        _ = (t / 4) * (K / (n : ℝ)) := by ring
    linarith
  exact ⟨hlower, hupper⟩

/-- At $n = 1$ (and for any $n > 0$ with $K_n < 1$), a banded kernel $\psi^{(n)}$ supported in
$\{1, \ldots, K_n\}$ vanishes on `Fin n`, so $\sum_{k \in \mathrm{Fin}\,n} \psi^{(n)}(k) = 0 \ne
1/2$; this explains the `∀ᶠ n in atTop` hypothesis in `corollary_band`
(`arxiv.tex`, lines 391--398). -/
theorem banded_sum_one_eq_zero {ψ : ℕ → ℕ → ℝ} {K : ℕ → ℝ} {n : ℕ} (_hn : 0 < n)
    (hK : n = 1 ∨ K n < 1)
    (hψ_supp : ∀ k : ℕ, k = 0 ∨ K n < (k : ℝ) → ψ n k = 0) :
    ∑ k : Fin n, ψ n k.1 = 0 ∧ ∑ k : Fin n, ψ n k.1 ≠ (1 / 2 : ℝ) := by
  have hsum : ∑ k : Fin n, ψ n k.1 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ hψ_supp k.1 ?_
    rcases hK with rfl | hKlt
    · exact .inl (Nat.lt_one_iff.mp k.isLt)
    · by_cases hk0 : k.1 = 0
      · exact .inl hk0
      · right
        have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        linarith
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- **Corollary 4** (`arxiv.tex`, lines 391--398 and Appendix B,
lines 2115--2158): for a banded Toeplitz variance profile $s^{(n)}_{ij} = \psi^{(n)}(|i - j|)$
with $\psi^{(n)} \ge 0$, $\psi^{(n)}(i) \le C_s / K_n$, $\sum_i \psi^{(n)}(i) = 1/2$ eventually
(noting $\sum_i \psi^{(n)}(i) = 0 \ne 1/2$ at $n = 1$ and whenever $K_n < 1$; see
`banded_sum_one_eq_zero`), $\mathrm{supp}(\psi^{(n)}) \subseteq \{1, \ldots, K_n\}$,
$K_n \to \infty$, $K_n / n \to 0$, and $0 < t < \log 2$, the free energy $F_n$ converges to the
scalar high-temperature limit `bistoFreeEnergy t h (scalarOverlapSol t h)`. -/
theorem corollary_band {ψ : ℕ → ℕ → ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : IsSparsityScale K)
    (hK_div : Tendsto (fun n : ℕ ↦ K n / (n : ℝ)) atTop (𝓝 0))
    (hCs : 0 < Cs) (ht_pos : 0 < t) (ht_log : t < Real.log 2)
    (hψ_nn : ∀ n k : ℕ, 0 ≤ ψ n k)
    (hψ_le : ∀ n : ℕ, 0 < n → ∀ k < n, ψ n k ≤ Cs * (K n)⁻¹)
    (hψ_sum : ∀ᶠ n in atTop, ∑ k : Fin n, ψ n k.1 = 1 / 2)
    (hψ_supp : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k = 0 ∨ K n < (k : ℝ) → ψ n k = 0)
    (h : ℝ) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t (fun n ↦ Matrix.of fun i j : Fin n ↦
      ψ n (Int.natAbs ((i : ℤ) - j))) P W) :
    Tendsto (fun n ↦ skFreeEnergy (P n) (W n) h) atTop
      (𝓝 (bistoFreeEnergy t h (scalarOverlapSol t h))) := by
  let S_band (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ψ n (Int.natAbs ((i : ℤ) - j))
  let S_wrap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else ψ n (n - Int.natAbs ((i : ℤ) - j))
  let S_circ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := S_band n + S_wrap n
  let S_unif (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else ((n : ℝ) - 1)⁻¹
  have hK_half : ∀ᶠ n in atTop, K n / (n : ℝ) < 1 / 2 :=
    hK_div.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hK_half.and hψ_sum).and (eventually_ge_atTop 2))
  let S' (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
    if n < 2 then 0 else if n < N₀ then S_unif n else S_circ n
  have hS_band_vp : IsVarianceProfileSeq S_band := by
    rw [isVarianceProfileSeq_iff]
    intro n hn
    rw [isVarianceProfile_iff]
    refine ⟨?_, fun i j ↦ hψ_nn n _, fun i ↦ ?_⟩
    · ext i j; simp only [S_band, Matrix.transpose_apply, Matrix.of_apply]
      rw [show Int.natAbs ((j : ℤ) - i) = Int.natAbs ((i : ℤ) - j) by
        rw [← Int.natAbs_neg]; ring_nf]
    · simp [S_band, hψ_supp n hn 0 (.inl rfl)]
  have hS_circ_id : ∀ {n : ℕ}, 0 < n → ∀ i j : Fin n,
      S_circ n i j = ψ n (j - i).1 + ψ n (i - j).1 := by
    intro n hn i j
    have : NeZero n := ⟨hn.ne'⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := hlt.ne
      have hnat : Int.natAbs ((i : ℤ) - j) = j.1 - i.1 := by omega
      have hji : (j - i).1 = j.1 - i.1 := Fin.coe_sub_iff_le.mpr hlt.le
      have hij : (i - j).1 = n - (j.1 - i.1) := by
        rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
      simp [S_circ, S_band, S_wrap, hne, hnat, hji, hij]
    · simp [S_circ, S_band, S_wrap, hψ_supp n hn 0 (.inl rfl)]
    · have hne : i ≠ j := hgt.ne'
      have hnat : Int.natAbs ((i : ℤ) - j) = i.1 - j.1 := by omega
      have hij : (i - j).1 = i.1 - j.1 := Fin.coe_sub_iff_le.mpr hgt.le
      have hji : (j - i).1 = n - (i.1 - j.1) := by
        rw [Fin.coe_sub_iff_lt.mpr hgt]; omega
      simp only [S_circ, Matrix.add_apply, S_band, S_wrap, Matrix.of_apply, hne, ↓reduceIte,
        hnat, hij, hji]
      ring
  have hS_circ_symm : ∀ n : ℕ, (S_circ n).IsSymm := fun n ↦ by
    ext i j
    simp only [S_circ, Matrix.transpose_apply, Matrix.add_apply, S_band, S_wrap, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [show Int.natAbs ((j : ℤ) - i) = Int.natAbs ((i : ℤ) - j) by
        rw [← Int.natAbs_neg]; ring_nf]
  have hS_circ_ds : ∀ {n : ℕ}, N₀ ≤ n → S_circ n ∈ doublyStochastic ℝ (Fin n) := by
    intro n hn
    have hn_ge2 : 2 ≤ n := (hN₀ n hn).2
    have hn_pos : 0 < n := by omega
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hsum : ∑ k : Fin n, ψ n k.1 = 1 / 2 := (hN₀ n hn).1.2
    rw [mem_doublyStochastic_iff_sum]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, S_circ n i j = 1 := fun i ↦ by
      simp_rw [hS_circ_id hn_pos i]
      have h1 : (∑ j : Fin n, ψ n (j - i).1) = ∑ k : Fin n, ψ n k.1 :=
        Equiv.sum_comp (Equiv.subRight i) (fun k : Fin n ↦ ψ n k.1)
      have h2 : (∑ j : Fin n, ψ n (i - j).1) = ∑ k : Fin n, ψ n k.1 :=
        Equiv.sum_comp (Equiv.subLeft i) (fun k : Fin n ↦ ψ n k.1)
      rw [Finset.sum_add_distrib, h1, h2, hsum]
      norm_num
    refine ⟨fun i j ↦ add_nonneg (hψ_nn n _) (by
        dsimp only [S_wrap, Matrix.of_apply]; split_ifs <;> [exact le_rfl; exact hψ_nn n _]),
      hrow, fun j ↦ ?_⟩
    simpa only [(hS_circ_symm n).apply j] using hrow j
  have hS_unif_ds : ∀ {n : ℕ}, 2 ≤ n → S_unif n ∈ doublyStochastic ℝ (Fin n) := by
    intro n hn
    rw [mem_doublyStochastic_iff_sum]
    have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hnn : ∀ i j : Fin n, 0 ≤ S_unif n i j := fun i j ↦ by
      dsimp only [S_unif, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr hn_sub.le
    have hrow : ∀ i : Fin n, ∑ j : Fin n, S_unif n i j = 1 := fun i ↦ by
      dsimp only [S_unif, Matrix.of_apply]
      have hsub : ∑ j : Fin n, (if i = j then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) =
          (∑ _j : Fin n, ((n : ℝ) - 1)⁻¹) - ((n : ℝ) - 1)⁻¹ := by
        have h1 : ∀ j : Fin n, (if i = j then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) =
            ((n : ℝ) - 1)⁻¹ - (if i = j then ((n : ℝ) - 1)⁻¹ else 0) := fun j ↦ by
          split_ifs <;> ring
        simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℝ) - 1 ≠ 0 := hn_sub.ne'
      field_simp [hn_ne]
    refine ⟨hnn, hrow, fun j ↦ ?_⟩
    have hsymm : (S_unif n).IsSymm := by
      ext i k; simp only [S_unif, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hik : i = k <;> simp [hik, eq_comm]
    simpa only [hsymm.apply j] using hrow j
  have hS'_ds : ∀ n : ℕ, 2 ≤ n → S' n ∈ doublyStochastic ℝ (Fin n) := by
    intro n hn
    have hnot2 : ¬ n < 2 := not_lt.mpr hn
    dsimp only [S']
    simp only [hnot2, ↓reduceIte]
    split_ifs with hlt
    · exact hS_unif_ds hn
    · exact hS_circ_ds (not_lt.mp hlt)
  have hS'_vp : IsVarianceProfileSeq S' := by
    rw [isVarianceProfileSeq_iff]
    intro n hn
    rw [isVarianceProfile_iff]
    dsimp only [S']
    split_ifs with hn2 hlt
    · refine ⟨by ext i j; simp, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩
    · have hn_ge2 : 2 ≤ n := not_lt.mp hn2
      have hds := hS_unif_ds hn_ge2
      refine ⟨?_, fun _ _ ↦ nonneg_of_mem_doublyStochastic hds, fun i ↦ by simp [S_unif]⟩
      ext i j; simp only [S_unif, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · have hge : N₀ ≤ n := not_lt.mp hlt
      have hds := hS_circ_ds hge
      refine ⟨hS_circ_symm n, fun _ _ ↦ nonneg_of_mem_doublyStochastic hds, fun i ↦ ?_⟩
      simp [S_circ, (isVarianceProfileSeq_iff.mp hS_band_vp n hn).diag_zero i, S_wrap]
  have hS'_entry : ∀ n : ℕ, 0 < n → ∀ i j : Fin n,
      S' n i j ≤ max Cs (max (N₀ : ℝ) 1) * (K n)⁻¹ := by
    intro n hn i j
    have : NeZero n := ⟨hn.ne'⟩
    have hK_pos : 0 < K n := hK.pos hn
    have hC_pos : 0 < max Cs (max (N₀ : ℝ) 1) :=
      lt_max_of_lt_left hCs
    dsimp only [S']
    split_ifs with hn2 hlt
    · simp only [Matrix.zero_apply]
      exact mul_nonneg hC_pos.le (inv_nonneg.mpr hK_pos.le)
    · have hn_ge2 : 2 ≤ n := not_lt.mp hn2
      have hn_sub1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge2
        linarith
      have hunif_le : S_unif n i j ≤ 1 := by
        dsimp only [S_unif, Matrix.of_apply]
        split_ifs
        · exact zero_le_one
        · exact inv_le_one_of_one_le₀ hn_sub1
      have hKn_le : K n ≤ (N₀ : ℝ) := (hK.le_natCast hn).trans (by exact_mod_cast hlt.le)
      have hone_le : 1 ≤ max Cs (max (N₀ : ℝ) 1) * (K n)⁻¹ := by
        calc (1 : ℝ) = K n * (K n)⁻¹ := (mul_inv_cancel₀ hK_pos.ne').symm
          _ ≤ (N₀ : ℝ) * (K n)⁻¹ :=
              mul_le_mul_of_nonneg_right hKn_le (inv_nonneg.mpr hK_pos.le)
          _ ≤ max Cs (max (N₀ : ℝ) 1) * (K n)⁻¹ :=
              mul_le_mul_of_nonneg_right
                ((le_max_left _ _).trans (le_max_right Cs _)) (inv_nonneg.mpr hK_pos.le)
      exact hunif_le.trans hone_le
    · have hge : N₀ ≤ n := not_lt.mp hlt
      have hK_half_n : K n / (n : ℝ) < 1 / 2 := (hN₀ n hge).1.1
      have h2K : 2 * K n < (n : ℝ) := by
        have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [div_lt_iff₀ hn'] at hK_half_n
        linarith
      rw [hS_circ_id hn i j]
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, Fin.val_zero, hψ_supp n hn 0 (.inl rfl), add_zero]
        exact mul_nonneg hC_pos.le (inv_nonneg.mpr hK_pos.le)
      · have hsum_diff : (j - i).1 + (i - j).1 = n := by
          rcases lt_trichotomy i j with hlt' | heq' | hgt'
          · rw [Fin.coe_sub_iff_le.mpr hlt'.le, Fin.coe_sub_iff_lt.mpr hlt']; omega
          · exact False.elim (hij heq')
          · rw [Fin.coe_sub_iff_le.mpr hgt'.le, Fin.coe_sub_iff_lt.mpr hgt']; omega
        have hcase : K n < ((j - i).1 : ℝ) ∨ K n < ((i - j).1 : ℝ) := by
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          have hadd : ((j - i).1 : ℝ) + ((i - j).1 : ℝ) ≤ 2 * K n := by linarith
          have hsum_r : ((j - i).1 : ℝ) + ((i - j).1 : ℝ) = n := by exact_mod_cast hsum_diff
          linarith
        rcases hcase with h1 | h2
        · rw [hψ_supp n hn _ (Or.inr h1), zero_add]
          exact (hψ_le n hn _ (i - j).2).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hK_pos.le))
        · rw [hψ_supp n hn _ (Or.inr h2), add_zero]
          exact (hψ_le n hn _ (j - i).2).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hK_pos.le))
  have hS'_bdd : BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦ rowSumNorm (S' n.1)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.lt_or_ge n.1 2 with hn2 | hn2
    · have hn1 : n.1 = 1 := by omega
      have hvp1 := isVarianceProfileSeq_iff.mp hS'_vp 1 zero_lt_one
      rw [rowSumNorm_le_iff _ zero_le_one]
      intro i
      rcases n with ⟨m, hm⟩
      dsimp only at hn1 i ⊢
      subst hn1
      have hi0 : i = (0 : Fin 1) := Subsingleton.elim i 0
      subst hi0
      simp [hvp1.diag_zero 0]
    · have hds := hS'_ds n.1 hn2
      rw [rowSumNorm_le_iff _ zero_le_one]
      intro i
      exact (calc ∑ j : Fin n.1, |S' n.1 i j|
          = ∑ j : Fin n.1, S' n.1 i j :=
            Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)
        _ = 1 := sum_row_of_mem_doublyStochastic hds i).le
  have hS'_assK : SatisfiesAssK S' K (max Cs (max (N₀ : ℝ) 1)) := by
    rw [satisfiesAssK_iff]
    exact ⟨hS'_vp, hK, lt_max_of_lt_left hCs, hS'_entry, hS'_bdd⟩
  have hcan_seq : IsSKMatrixSeq t S' (fun n ↦ stdUpperGaussianMeasure n)
      (fun n ↦ canonicalSKMatrix t (S' n)) := by
    rw [isSKMatrixSeq_def]
    intro n hn
    exact isSKMatrix_canonicalSKMatrix ht_pos.le (isVarianceProfileSeq_iff.mp hS'_vp n hn)
  have hlim_S' : Tendsto (fun n ↦ skFreeEnergy (stdUpperGaussianMeasure n)
      (canonicalSKMatrix t (S' n)) h) atTop (𝓝 (bistoFreeEnergy t h (scalarOverlapSol t h))) :=
    corollary_bisto hS'_assK ht_pos ht_log hS'_ds h hcan_seq
  have hlim_circ : Tendsto (fun n ↦ skFreeEnergy (stdUpperGaussianMeasure n)
      (canonicalSKMatrix t (S_circ n)) h) atTop
      (𝓝 (bistoFreeEnergy t h (scalarOverlapSol t h))) := by
    refine hlim_S'.congr' ?_
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hn_ge2 : 2 ≤ n := (hN₀ n hn).2
    have hnot2 : ¬ n < 2 := not_lt.mpr hn_ge2
    have hnotN : ¬ n < N₀ := not_lt.mpr hn
    have heq : S' n = S_circ n := by
      dsimp only [S']
      simp only [hnot2, hnotN, ↓reduceIte]
    dsimp only
    rw [heq]
  have hdiff_zero : Tendsto (fun n ↦ skFreeEnergy (P n) (W n) h -
      skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_circ n)) h)
      atTop (𝓝 0) := by
    have htail : Tendsto (fun n : ℕ ↦ (t / 4) * (K n / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := t / 4)).mul hK_div
    rw [Metric.tendsto_atTop] at htail ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := htail ε hε
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    have hge0 : N₀ ≤ n := le_of_max_le_left hn
    have hge1 : N₁ ≤ n := le_of_max_le_right hn
    have hn_ge2 : 2 ≤ n := (hN₀ n hge0).2
    have hn_pos : 0 < n := by omega
    have hK_half_n : K n / (n : ℝ) < 1 / 2 := (hN₀ n hge0).1.1
    have h2K : 2 * K n < (n : ℝ) := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [div_lt_iff₀ hn'] at hK_half_n
      linarith
    have hW_law := ((isSKMatrixSeq_def t S_band P W).mp hW n hn_pos).hasLaw_canonical
      ht_pos.le (isVarianceProfileSeq_iff.mp hS_band_vp n hn_pos)
    have hmeas_log_sk : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
        Real.log (skPartition M h) := by
      simp_rw [skPartition_eq_sum]
      exact ((continuous_sum_finset _ fun σ _ ↦ by
        simp_rw [skHamiltonian_eq]
        exact Real.continuous_exp.comp ((continuous_const.mul
          (continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
            ((show Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j from
              (continuous_apply j).comp (continuous_apply i)).mul
              continuous_const).mul continuous_const)).add continuous_const)).log
        fun M ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').measurable
    have hF_law : skFreeEnergy (P n) (W n) h =
        skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_band n)) h := by
      rw [skFreeEnergy_def, skFreeEnergy_def]
      congr 1
      change ∫ ω, ((fun M ↦ Real.log (skPartition M h)) ∘ W n) ω ∂(P n) = _
      rw [hW_law.integral_comp hmeas_log_sk.aestronglyMeasurable,
        integral_map (measurable_canonicalSKMatrix t (S_band n)).aemeasurable
          hmeas_log_sk.aestronglyMeasurable]
    have hbounds :
        skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_band n)) h ≤
          skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_circ n)) h ∧
        skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_circ n)) h ≤
          skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_band n)) h +
            (t / 4) * (K n / (n : ℝ)) :=
      banded_circulant_coupling_bounds (n := n) hn_ge2 ht_pos.le
        (hK.pos hn_pos).le h2K (hψ_nn n) (hN₀ n hge0).1.2 (hψ_supp n hn_pos) h
    have htail_bound := hN₁ n hge1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (div_nonneg (hK.pos hn_pos).le (Nat.cast_nonneg n)))] at htail_bound
    rw [Real.dist_eq, sub_zero, hF_law]
    have habs : |skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_band n)) h -
        skFreeEnergy (stdUpperGaussianMeasure n) (canonicalSKMatrix t (S_circ n)) h| ≤
        (t / 4) * (K n / (n : ℝ)) := by
      exact abs_le.mpr ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩
    exact habs.trans_lt htail_bound
  simpa using hdiff_zero.add hlim_circ

end Papers.arxiv_2604_25535
