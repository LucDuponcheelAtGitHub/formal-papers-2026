module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737v2, https://arxiv.org/abs/2605.21737v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21737.Defs
public import Papers.arxiv_2605_21737.PrimeShells
public import Papers.arxiv_2605_21737.PrimeShellBounds

import Papers.arxiv_2605_21737.SmoothPairsAndDivisors

/-!
# Heuristic Moments, Shell-Diagonal Concentration, and Counting Bounds

This module formalizes the Bernoulli subset variance identities and prime-shell diagonal
concentration estimates from Max Wenqiang Xu's paper *Escaping Chaos in Random Multiplicative
Functions* (`arXiv:2605.21737v2`):

1. **Heuristic unconditional and conditional moments** (`main.tex:196, 207`):
   - Unconditional product-space second moment
     $\mathbb{E}[\|\sum_{n \in \mathcal{A}_b} f(n)\|^2] = p N$ under
     `(bernoulliSubsetMeasure N p).prod P`.
   - Conditional zero mean and variance
     $\widetilde{\mathbb{V}}[\sum_{n=1}^N w(n) u(n)] = p(1 - p) N$ for deterministic unimodular
     coefficients $u : \mathbb{N} \to \mathbb{C}$.
2. **Prime-shell diagonal concentration**:
   Expectation bound for `shellSqDiagSum N (centeredWeight N p b)` and $o((p(1-p)N)^2)$ decay as
   $p(1-p)N \to \infty$.
3. **Deterministic Soundararajan–Xu counting bound**:
   Uniform bound `|sameShellLindSum N (centeredWeight N p b)| ≤ sameShellLindCount N` and its
   exponential-of-cube-root-log corollary (`main.tex:275-276`).

## Main declarations

- `Papers.arxiv_2605_21737.integral_prod_bernoulli_steinhaus_sum_sq`
- `Papers.arxiv_2605_21737.integral_centeredWeight_fixed`
- `Papers.arxiv_2605_21737.integral_centeredWeight_fixed_sq`
- `Papers.arxiv_2605_21737.shellSqDiagSum_nonneg`
- `Papers.arxiv_2605_21737.integral_shellSqDiagSum_le`
- `Papers.arxiv_2605_21737.tendsto_integral_shellSqDiagSum_div_sq`
- `Papers.arxiv_2605_21737.abs_sameShellLindSum_le_sameShellLindCount`
- `Papers.arxiv_2605_21737.eventually_abs_sameShellLindSum_le`

## Source correspondence

Corresponds to the Heuristic (`main.tex:195-207`) and Section 2 diagonal/counting bounds
(`main.tex:254-276`) of `arXiv:2605.21737v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set SteinhausMultiplicative
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_21737

/-! ### 1. Heuristic Unconditional and Conditional Moments -/

section HeuristicMoments

/-- **Heuristic product-space second moment** (`main.tex:196`): on the product space
`bernoulliSubsetMeasure N p |>.prod P` of independent Bernoulli($p$) subsets $\mathcal{A}_b$ and a
Steinhaus random multiplicative function $f$,
$$\mathbb{E}\Bigl[\Bigl\|\sum_{n \in \mathcal{A}_b} f(n)\Bigr\|^2\Bigr] = p N.$$ -/
theorem integral_prod_bernoulli_steinhaus_sum_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    (N : ℕ) (p : I) :
    ∫ q : (Finset.Icc 1 N → Bool) × Ω,
        ‖∑ n ∈ subsetOfIndicators N q.1, f n q.2‖ ^ 2
        ∂((bernoulliSubsetMeasure N p).prod P) = (p : ℝ) * N := by
  let g : (Finset.Icc 1 N → Bool) × Ω → ℝ := fun q ↦
    ‖∑ n ∈ subsetOfIndicators N q.1, f n q.2‖ ^ 2
  have h_id (b : Finset.Icc 1 N → Bool) :
      IdentDistrib (fun ω ↦ ∑ n ∈ subsetOfIndicators N b, (1 : ℂ) * f n ω)
        (fun z : ℕ → Circle ↦ ∑ n ∈ subsetOfIndicators N b, (1 : ℂ) * (steinhausChar n z : ℂ))
        P (TauCeti.haarProb (ℕ → Circle)) :=
    hf.identDistrib_sum (fun n hn ↦ (Finset.mem_Icc.mp (subsetOfIndicators_subset N b hn)).1)
      (fun _ ↦ 1)
  have h_sq_id (b : Finset.Icc 1 N → Bool) :
      IdentDistrib (fun ω ↦ g (b, ω))
        (fun z : ℕ → Circle ↦ ‖∑ n ∈ subsetOfIndicators N b, (steinhausChar n z : ℂ)‖ ^ 2)
        P (TauCeti.haarProb (ℕ → Circle)) := by
    have hc : Continuous fun z : ℂ ↦ ‖z‖ ^ 2 := continuous_norm.pow 2
    have hcomp := (h_id b).comp hc.measurable
    have h1 : (fun ω ↦ ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘
        fun ω' ↦ ∑ n ∈ subsetOfIndicators N b, (1 : ℂ) * f n ω') ω) =
        fun ω ↦ g (b, ω) := by
      ext ω
      dsimp only [g, Function.comp_apply]
      simp_rw [one_mul]
    have h2 : (fun z : ℕ → Circle ↦ ((fun w : ℂ ↦ ‖w‖ ^ 2) ∘
        fun z' ↦ ∑ n ∈ subsetOfIndicators N b, (1 : ℂ) * (steinhausChar n z' : ℂ)) z) =
        fun z : ℕ → Circle ↦ ‖∑ n ∈ subsetOfIndicators N b, (steinhausChar n z : ℂ)‖ ^ 2 := by
      ext z
      dsimp only [Function.comp_apply]
      simp_rw [one_mul]
    exact h1 ▸ h2 ▸ hcomp
  have h_slice_int (b : Finset.Icc 1 N → Bool) :
      Integrable (fun ω ↦ g (b, ω)) P := by
    have h_int_z : Integrable
        (fun z : ℕ → Circle ↦ ‖∑ n ∈ subsetOfIndicators N b, (steinhausChar n z : ℂ)‖ ^ 2)
        (TauCeti.haarProb (ℕ → Circle)) :=
      (Continuous.integrable_of_hasCompactSupport
        ((continuous_finsetSum _ fun n _ ↦
          continuous_subtype_val.comp (map_continuous (steinhausChar n))).norm.pow 2)
        (HasCompactSupport.of_compactSpace _))
    exact (h_sq_id b).integrable_iff.mpr h_int_z
  have h_slice_val (b : Finset.Icc 1 N → Bool) :
      ∫ ω, g (b, ω) ∂P = ((subsetOfIndicators N b).card : ℝ) := by
    rw [(h_sq_id b).integral_eq]
    exact integral_norm_sq_steinhausChar_sum
      fun n hn ↦ (Finset.mem_Icc.mp (subsetOfIndicators_subset N b hn)).1
  have h_aem : AEStronglyMeasurable g ((bernoulliSubsetMeasure N p).prod P) := by
    have h_meas_b : ∀ b : Finset.Icc 1 N → Bool, AEStronglyMeasurable (fun ω ↦ g (b, ω)) P :=
      fun b ↦ (h_slice_int b).aestronglyMeasurable
    let term : (Finset.Icc 1 N → Bool) → (Finset.Icc 1 N → Bool) × Ω → ℝ :=
      fun b q ↦ if q.1 = b then g (b, q.2) else 0
    have h_term_aem : ∀ b ∈ (Finset.univ : Finset (Finset.Icc 1 N → Bool)),
        AEStronglyMeasurable (term b) ((bernoulliSubsetMeasure N p).prod P) := fun b _ ↦ by
      have h_ind : AEStronglyMeasurable
          (fun q : (Finset.Icc 1 N → Bool) × Ω ↦ if q.1 = b then (1 : ℝ) else 0)
          ((bernoulliSubsetMeasure N p).prod P) :=
        ((measurable_of_finite (fun x : Finset.Icc 1 N → Bool ↦
          if x = b then (1 : ℝ) else 0)).comp measurable_fst).aestronglyMeasurable
      have h_snd : AEStronglyMeasurable (fun q : (Finset.Icc 1 N → Bool) × Ω ↦ g (b, q.2))
          ((bernoulliSubsetMeasure N p).prod P) :=
        (h_meas_b b).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      refine (h_ind.mul h_snd).congr (.of_forall fun q ↦ ?_)
      dsimp only [term]
      by_cases hq : q.1 = b <;> simp [hq]
    have h_sum_aem := Finset.aestronglyMeasurable_sum Finset.univ h_term_aem
    refine h_sum_aem.congr (.of_forall fun ⟨b₀, ω⟩ ↦ ?_)
    rw [Finset.sum_apply, Finset.sum_eq_single b₀]
    · simp [term]
    · intro b _ hb; simp [term, hb.symm]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have h_int_g : Integrable g ((bernoulliSubsetMeasure N p).prod P) := by
    rw [integrable_prod_iff h_aem]
    refine ⟨ae_of_all _ h_slice_int, ?_⟩
    have hnorm_eq : (fun b : Finset.Icc 1 N → Bool ↦ ∫ ω, ‖g (b, ω)‖ ∂P) =
        fun b ↦ ((subsetOfIndicators N b).card : ℝ) := by
      ext b
      rw [← h_slice_val b]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hnorm_eq]
    exact integrable_bernoulliSubsetMeasure N p _
  rw [integral_prod g h_int_g]
  simp_rw [h_slice_val]
  exact integral_card_subsetOfIndicators N p

/-- **Conditional mean given $f$** (`main.tex:207`): freezing deterministic coefficients
$u : \mathbb{N} \to \mathbb{C}$, the weighted sum $\sum_{n=1}^N w(n) u(n)$ has mean zero under
`bernoulliSubsetMeasure N p`. -/
@[simp]
theorem integral_centeredWeight_fixed (N : ℕ) (p : I) (u : ℕ → ℂ) :
    ∫ b : Finset.Icc 1 N → Bool,
        ∑ n ∈ Finset.Icc 1 N, (centeredWeight N (p : ℝ) b n : ℂ) * u n
        ∂bernoulliSubsetMeasure N p = 0 := by
  rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [integral_mul_const, integral_complex_ofReal (f := fun b ↦ centeredWeight N (p : ℝ) b n),
    integral_centeredWeight, Complex.ofReal_zero, zero_mul]

/-- **Conditional variance given $f$** (`main.tex:207`): freezing deterministic unimodular
coefficients $u : \mathbb{N} \to \mathbb{C}$ (`‖u n‖ = 1` on `[1, N]`),
$$\widetilde{\mathbb{V}}\Bigl[\sum_{n=1}^N w(n) u(n)\Bigr] = (1 - p) p N.$$ -/
theorem integral_centeredWeight_fixed_sq (N : ℕ) (p : I) (u : ℕ → ℂ)
    (hu : ∀ n ∈ Finset.Icc 1 N, ‖u n‖ = 1) :
    ∫ b : Finset.Icc 1 N → Bool,
        ‖∑ n ∈ Finset.Icc 1 N, (centeredWeight N (p : ℝ) b n : ℂ) * u n‖ ^ 2
        ∂bernoulliSubsetMeasure N p = (p : ℝ) * (1 - (p : ℝ)) * N := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hexp : ∀ b : Finset.Icc 1 N → Bool,
      ((‖∑ n ∈ Finset.Icc 1 N, (centeredWeight N (p : ℝ) b n : ℂ) * u n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((centeredWeight N (p : ℝ) b m * centeredWeight N (p : ℝ) b n : ℝ) : ℂ) *
            (star (u m) * u n) := fun b ↦ by
    set S := ∑ n ∈ Finset.Icc 1 N, (centeredWeight N (p : ℝ) b n : ℂ) * u n
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj S, mul_comm, ← Complex.star_def]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_bernoulliSubsetMeasure N p _]
  have hrow : ∀ m ∈ Finset.Icc 1 N,
      ∫ b, (∑ n ∈ Finset.Icc 1 N,
          ((centeredWeight N (p : ℝ) b m * centeredWeight N (p : ℝ) b n : ℝ) : ℂ) *
            (star (u m) * u n)) ∂bernoulliSubsetMeasure N p =
        (((p : ℝ) * (1 - (p : ℝ)) : ℝ) : ℂ) := fun m hm ↦ by
    rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _,
      Finset.sum_eq_single m]
    · have hu_sq : star (u m) * u m = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu m hm]
        norm_num
      simp_rw [hu_sq, mul_one, ← sq]
      rw [integral_complex_ofReal (f := fun b ↦ centeredWeight N (p : ℝ) b m ^ 2),
        integral_centeredWeight_sq N p hm]
    · intro n hn hnm
      rw [integral_mul_const, integral_complex_ofReal
        (f := fun b ↦ centeredWeight N (p : ℝ) b m * centeredWeight N (p : ℝ) b n)]
      have hne : (⟨m, hm⟩ : Finset.Icc 1 N) ≠ ⟨n, hn⟩ := fun h ↦ hnm (congrArg Subtype.val h).symm
      have hprod : (fun b ↦ centeredWeight N (p : ℝ) b m * centeredWeight N (p : ℝ) b n) =
          fun b ↦ ∏ i ∈ ({⟨m, hm⟩, ⟨n, hn⟩} : Finset (Finset.Icc 1 N)),
            ((if b i then (1 : ℝ) else 0) - (p : ℝ)) := by
        ext b
        rw [Finset.prod_pair hne, centeredWeight_def, centeredWeight_def,
          dite_eq_left hm, dite_eq_left hn]
      simp_rw [hprod]
      rw [integral_prod_bernoulliSubsetMeasure N p ({⟨m, hm⟩, ⟨n, hn⟩} : Finset (Finset.Icc 1 N))
        (fun _ x ↦ (if x then (1 : ℝ) else 0) - (p : ℝ)), Finset.prod_pair hne]
      have hz : ∫ x : Bool, ((if x then (1 : ℝ) else 0) - (p : ℝ))
          ∂bernoulliMeasure true false p = 0 := by
        rw [integral_bernoulliMeasure]; simp [smul_eq_mul]; ring
      rw [hz, zero_mul, Complex.ofReal_zero, zero_mul]
    · intro hm_not; exact absurd hm hm_not
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast; ring

end HeuristicMoments

/-! ### 2. Prime-Shell Diagonal Expectation and Concentration -/

section ShellDiagConcentration

/-- Nonnegativity of `shellSqDiagSum N w` for every real weight function `w`. -/
theorem shellSqDiagSum_nonneg (N : ℕ) (w : ℕ → ℝ) : 0 ≤ shellSqDiagSum N w := by
  rw [shellSqDiagSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expectation bound for `shellSqDiagSum N (centeredWeight N p b)`:
$$\mathbb{E}\bigl[\mathrm{shellSqDiagSum}(N, w)\bigr] \le
  N p(1-p) + \#\{(n, m) \in [2, N]^2 : n \ne m,\, P^+(n) = P^+(m)\} \cdot (p(1-p))^2.$$ -/
theorem integral_shellSqDiagSum_le (N : ℕ) (p : I) :
    ∫ b, shellSqDiagSum N (centeredWeight N (p : ℝ) b) ∂bernoulliSubsetMeasure N p ≤
      (N : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) +
        (((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
          (fun xy : ℕ × ℕ ↦ xy.1 ≠ xy.2 ∧ xy.1.maxPrimeFac = xy.2.maxPrimeFac)).card : ℝ) *
          ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
  classical
  let r := Nat.primeCounting N
  let P_ne := (Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
    (fun xy : ℕ × ℕ ↦ xy.1 ≠ xy.2 ∧ xy.1.maxPrimeFac = xy.2.maxPrimeFac)
  have hexp : ∀ b : Finset.Icc 1 N → Bool,
      shellSqDiagSum N (centeredWeight N (p : ℝ) b) =
        (∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j, centeredWeight N (p : ℝ) b n ^ 4) +
          ∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j, ∑ m ∈ (primeShell N j).erase n,
            centeredWeight N (p : ℝ) b n ^ 2 * centeredWeight N (p : ℝ) b m ^ 2 := fun b ↦ by
    rw [shellSqDiagSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, Finset.sum_mul]
    have hsplit : ∀ n ∈ primeShell N j,
        (centeredWeight N (p : ℝ) b n ^ 2 *
          ∑ m ∈ primeShell N j, centeredWeight N (p : ℝ) b m ^ 2) =
          centeredWeight N (p : ℝ) b n ^ 4 +
            ∑ m ∈ (primeShell N j).erase n,
              centeredWeight N (p : ℝ) b n ^ 2 * centeredWeight N (p : ℝ) b m ^ 2 :=
      fun n hn ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hn]
        congr 1; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp_rw [hexp]
  rw [integral_add (integrable_bernoulliSubsetMeasure N p _)
    (integrable_bernoulliSubsetMeasure N p _)]
  have h1 : (∫ b, (∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j,
        centeredWeight N (p : ℝ) b n ^ 4) ∂bernoulliSubsetMeasure N p) ≤
      (N : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
    have hj_le : ∀ j ∈ Finset.range r,
        ∫ b, (∑ n ∈ primeShell N j, centeredWeight N (p : ℝ) b n ^ 4)
          ∂bernoulliSubsetMeasure N p ≤
          ∑ _n ∈ primeShell N j, ((p : ℝ) * (1 - (p : ℝ))) := fun j _ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_icc : n ∈ Finset.Icc 1 N := by
        have := mem_primeShell.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, this.2.1⟩
      exact integral_centeredWeight_pow_four_le N p hn_icc
    calc (∫ b, (∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j,
          centeredWeight N (p : ℝ) b n ^ 4) ∂bernoulliSubsetMeasure N p)
        = ∑ j ∈ Finset.range r, ∫ b, (∑ n ∈ primeShell N j,
            centeredWeight N (p : ℝ) b n ^ 4) ∂bernoulliSubsetMeasure N p :=
          integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _
      _ ≤ ∑ j ∈ Finset.range r, ∑ _n ∈ primeShell N j, ((p : ℝ) * (1 - (p : ℝ))) :=
          Finset.sum_le_sum hj_le
      _ = ∑ _n ∈ Finset.Icc 2 N, ((p : ℝ) * (1 - (p : ℝ))) := by
          rw [← biUnion_primeShell N,
            Finset.sum_biUnion fun i _ j _ hij ↦ primeShell_disjoint hij]
      _ ≤ (N : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))
          have hcard : N + 1 - 2 ≤ N := by omega
          exact_mod_cast hcard
  have hoff : ∫ b, (∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j, ∑ m ∈ (primeShell N j).erase n,
        centeredWeight N (p : ℝ) b n ^ 2 * centeredWeight N (p : ℝ) b m ^ 2)
        ∂bernoulliSubsetMeasure N p =
      (P_ne.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
    rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
    have hj_eq : ∀ j ∈ Finset.range r,
        ∫ b, (∑ n ∈ primeShell N j, ∑ m ∈ (primeShell N j).erase n,
          centeredWeight N (p : ℝ) b n ^ 2 * centeredWeight N (p : ℝ) b m ^ 2)
          ∂bernoulliSubsetMeasure N p =
          ∑ n ∈ primeShell N j, ∑ _m ∈ (primeShell N j).erase n,
            ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := fun j _ ↦ by
      rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [integral_finsetSum _ fun _ _ ↦ integrable_bernoulliSubsetMeasure N p _]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hn_icc : n ∈ Finset.Icc 1 N := by
        have := mem_primeShell.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, this.2.1⟩
      have hm_icc : m ∈ Finset.Icc 1 N := by
        have := mem_primeShell.mp (Finset.mem_of_mem_erase hm)
        exact Finset.mem_Icc.mpr ⟨by omega, this.2.1⟩
      have hmn : m ≠ n := Finset.ne_of_mem_erase hm
      have hne : (⟨n, hn_icc⟩ : Finset.Icc 1 N) ≠ ⟨m, hm_icc⟩ :=
        fun h ↦ hmn (congrArg Subtype.val h).symm
      have hprod : (fun b ↦ centeredWeight N (p : ℝ) b n ^ 2 * centeredWeight N (p : ℝ) b m ^ 2) =
          fun b ↦ ∏ i ∈ ({⟨n, hn_icc⟩, ⟨m, hm_icc⟩} : Finset (Finset.Icc 1 N)),
            (((if b i then (1 : ℝ) else 0) - (p : ℝ)) ^ 2) := by
        ext b
        rw [Finset.prod_pair hne, centeredWeight_def, centeredWeight_def,
          dite_eq_left hn_icc, dite_eq_left hm_icc]
      simp_rw [hprod]
      rw [integral_prod_bernoulliSubsetMeasure N p
        ({⟨n, hn_icc⟩, ⟨m, hm_icc⟩} : Finset (Finset.Icc 1 N))
        (fun _ x ↦ ((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ 2), Finset.prod_pair hne]
      have h2 : ∫ x : Bool, (((if x then (1 : ℝ) else 0) - (p : ℝ)) ^ 2)
          ∂bernoulliMeasure true false p = (p : ℝ) * (1 - (p : ℝ)) := by
        rw [integral_bernoulliMeasure]; simp [smul_eq_mul]; ring
      rw [h2, sq]
    rw [Finset.sum_congr rfl hj_eq]
    have hcount_eq :
        (∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j, ∑ _m ∈ (primeShell N j).erase n, (1 : ℕ)) =
          P_ne.card := by
      have hpart : P_ne = (Finset.range r).biUnion fun j ↦
          (primeShell N j ×ˢ primeShell N j).filter fun xy ↦ xy.1 ≠ xy.2 := by
        ext ⟨n, m⟩
        simp only [P_ne, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_biUnion, Finset.mem_range, mem_primeShell]
        constructor
        · rintro ⟨⟨⟨hn2, hnN⟩, ⟨hm2, hmN⟩⟩, hne, hmp⟩
          obtain ⟨j, hj⟩ := exists_nthPrime_eq_of_prime (Nat.prime_maxPrimeFac_of_one_lt hn2)
          refine ⟨j, nthPrime_le_iff_lt_primeCounting.mp (hj ▸ Nat.maxPrimeFac_le.trans hnN),
            ⟨⟨⟨hn2, hnN, hj.symm⟩, ⟨hm2, hmN, hmp.symm.trans hj.symm⟩⟩, hne⟩⟩
        · rintro ⟨j, _, ⟨⟨⟨hn2, hnN, hnj⟩, ⟨hm2, hmN, hmj⟩⟩, hne⟩⟩
          exact ⟨⟨⟨hn2, hnN⟩, ⟨hm2, hmN⟩⟩, hne, hnj.trans hmj.symm⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range r : Set ℕ)
          fun j ↦ (primeShell N j ×ˢ primeShell N j).filter fun xy ↦ xy.1 ≠ xy.2 := by
        intro j₁ _ j₂ _ hj
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨n, m⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, mem_primeShell] at h1 h2
        exact hj (nthPrime_strictMono.injective (h1.1.1.2.2.symm.trans h2.1.1.2.2))
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsigma : ((primeShell N j ×ˢ primeShell N j).filter fun xy ↦ xy.1 ≠ xy.2) =
          ((primeShell N j).sigma fun n ↦ (primeShell N j).erase n).image
            fun q ↦ (q.1, q.2) := by
        ext ⟨n, m⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_sigma,
          Finset.mem_erase, Sigma.exists]
        constructor
        · rintro ⟨⟨hn, hm⟩, hne⟩
          exact ⟨n, m, ⟨hn, hne.symm, hm⟩, rfl⟩
        · rintro ⟨a, b, ⟨ha, hne, hb⟩, h⟩
          rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
          exact ⟨⟨ha, hb⟩, hne.symm⟩
      have hinj : Function.Injective
          (fun q : Σ _ : ℕ, ℕ ↦ (q.1, q.2)) := fun a b h ↦ by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      rw [hsigma, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
      simp
    calc (∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j,
          ∑ _m ∈ (primeShell N j).erase n, ((p : ℝ) * (1 - (p : ℝ))) ^ 2)
        = ((∑ j ∈ Finset.range r, ∑ n ∈ primeShell N j,
            ∑ _m ∈ (primeShell N j).erase n, (1 : ℕ) : ℕ) : ℝ) *
            ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (P_ne.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) ^ 2 := by rw [hcount_eq]
  linarith

/-- Normalized expectation of `shellSqDiagSum` tends to `0` whenever `ρ(1-ρ)N → ∞`. -/
theorem tendsto_integral_shellSqDiagSum_div_sq {ρ : ℕ → I}
    (hμ : Tendsto (fun N ↦ (ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) atTop atTop) :
    Tendsto
      (fun N : ℕ ↦
        (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b)
          ∂bernoulliSubsetMeasure N (ρ N)) /
          ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N) ^ 2)
      atTop (𝓝 0) := by
  let offPairs : ℕ → ℝ := fun N ↦
    (((Finset.Icc 2 N ×ˢ Finset.Icc 2 N).filter
      (fun xy : ℕ × ℕ ↦ xy.1 ≠ xy.2 ∧ xy.1.maxPrimeFac = xy.2.maxPrimeFac)).card : ℝ)
  have hbound : Tendsto (fun N ↦
      ((ρ N : ℝ) * (1 - (ρ N : ℝ)) * N)⁻¹ + offPairs N / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hμ).add card_maxPrimeFac_pairs_ne_div_sq_tendsto_zero
  refine squeeze_zero' (Eventually.of_forall fun N ↦ div_nonneg
    (integral_nonneg fun b ↦ shellSqDiagSum_nonneg N _) (sq_nonneg _)) ?_ hbound
  filter_upwards [hμ.eventually_gt_atTop 0] with N hμ_pos
  have hN_pos : (0 : ℝ) < N := by
    by_contra hN0
    have h0 : N = 0 := by
      have : (N : ℝ) ≤ 0 := le_of_not_gt hN0
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg N))
    subst h0
    simp at hμ_pos
  have hp1p_pos : 0 < (ρ N : ℝ) * (1 - (ρ N : ℝ)) := by
    have hp0 : 0 ≤ (ρ N : ℝ) * (1 - (ρ N : ℝ)) :=
      mul_nonneg (ρ N).2.1 (sub_nonneg.mpr (ρ N).2.2)
    by_contra hle
    have heq0 : (ρ N : ℝ) * (1 - (ρ N : ℝ)) = 0 := le_antisymm (le_of_not_gt hle) hp0
    rw [heq0, zero_mul] at hμ_pos
    exact lt_irrefl 0 hμ_pos
  have h_est := integral_shellSqDiagSum_le N (ρ N)
  set v : ℝ := (ρ N : ℝ) * (1 - (ρ N : ℝ))
  set n : ℝ := (N : ℝ)
  set c : ℝ := offPairs N
  have hv_ne : v ≠ 0 := hp1p_pos.ne'
  have hn_ne : n ≠ 0 := hN_pos.ne'
  calc (∫ b, shellSqDiagSum N (centeredWeight N (ρ N : ℝ) b) ∂bernoulliSubsetMeasure N (ρ N)) /
        (v * n) ^ 2
      ≤ (n * v + c * v ^ 2) / (v * n) ^ 2 :=
        div_le_div_of_nonneg_right h_est (sq_nonneg _)
    _ = (v * n)⁻¹ + c / n ^ 2 := by
        field_simp [hv_ne, hn_ne]

end ShellDiagConcentration

/-! ### 3. Deterministic Soundararajan–Xu Counting Bound -/

section DeterministicCountingBound

/-- Deterministic Soundararajan–Xu bound (`main.tex:276`): using $|w(n)| \le 1$,
`sameShellLindSum N (centeredWeight N p b)` is bounded in absolute value by `sameShellLindCount N`.
-/
theorem abs_sameShellLindSum_le_sameShellLindCount (N : ℕ) (p : I) (b : Finset.Icc 1 N → Bool) :
    |sameShellLindSum N (centeredWeight N (p : ℝ) b)| ≤ (sameShellLindCount N : ℝ) := by
  classical
  let w := centeredWeight N (p : ℝ) b
  let Q := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))
  let F := Q.filter (fun q : ℕ × ℕ × ℕ × ℕ ↦
    q.1 * q.2.1 = q.2.2.1 * q.2.2.2 ∧ q.2.2.1 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧
      q.2.2.1.maxPrimeFac = q.1.maxPrimeFac ∧
      q.1.maxPrimeFac = q.2.2.2.maxPrimeFac ∧
      q.2.2.2.maxPrimeFac = q.2.1.maxPrimeFac)
  have hsum_eq : sameShellLindSum N w = ∑ q ∈ F, w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2 := by
    rw [sameShellLindSum_def]
    simp only [F, Q, Finset.sum_filter, Finset.sum_product]
  rw [hsum_eq, sameShellLindCount_def]
  change |∑ q ∈ F, w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2| ≤ (F.card : ℝ)
  calc |∑ q ∈ F, w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2|
      ≤ ∑ q ∈ F, |w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ F, (1 : ℝ) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have hw1 := abs_centeredWeight_le_one p.2.1 p.2.2 b q.1
        have hw2 := abs_centeredWeight_le_one p.2.1 p.2.2 b q.2.1
        have hw3 := abs_centeredWeight_le_one p.2.1 p.2.2 b q.2.2.1
        have hw4 := abs_centeredWeight_le_one p.2.1 p.2.2 b q.2.2.2
        rw [abs_mul, abs_mul, abs_mul]
        calc |w q.1| * |w q.2.1| * |w q.2.2.1| * |w q.2.2.2|
            ≤ 1 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul hw1 hw2 (abs_nonneg _)
              zero_le_one) hw3 (abs_nonneg _) (by positivity)) hw4 (abs_nonneg _) (by positivity)
          _ = 1 := by norm_num
    _ = (F.card : ℝ) := by simp

/-- Combined asymptotic deterministic bound (`main.tex:275-276`): for all sufficiently large $N$,
$|sameShellLindSum(N, w_N)| \le 2 N^2 \exp(-(\log N)^{1/3}/2)$ uniformly over all realizations `b`.
-/
theorem eventually_abs_sameShellLindSum_le (p : ℕ → I) :
    ∀ᶠ N : ℕ in atTop, ∀ b : Finset.Icc 1 N → Bool,
      |sameShellLindSum N (centeredWeight N (p N : ℝ) b)| ≤
        2 * (N : ℝ) ^ 2 * Real.exp (-((Real.log N) ^ (1 / 3 : ℝ)) / 2) := by
  filter_upwards [eventually_sameShellLind_count_le] with N hN b
  exact (abs_sameShellLindSum_le_sameShellLindCount N (p N) b).trans hN

end DeterministicCountingBound

end Papers.arxiv_2605_21737

end
