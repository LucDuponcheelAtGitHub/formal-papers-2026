module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës,
"An Information Theoretic Proof of the Radon-Nikodym Theorem",
arXiv:2601.09308 (v2), https://arxiv.org/abs/2601.09308.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2601_09308.InformationProjection

/-!
# Fréchet-Metric Convergence of Sublattice Densities for $\sigma$-Finite Measures

Formalization of Lemma 14 in Section III ("Information divergences", `RadonArXiv.tex`
lines 508–516 and 583–591) of Peter Harremoës, *An Information Theoretic Proof of the
Radon-Nikodym Theorem* (`arXiv:2601.09308v2`).

We formalize:
1. **Weighted Fréchet $L^1$ pseudometric** (`frechetDist`, `frechetDist_def`):
   $\|f - g\| = \sum_{i=0}^\infty 2^{-(i+1)}
   \frac{\int_{M_i} |f - g| \, d\nu}{1 + \int_{M_i} |f - g| \, d\nu}$
   along an exhausting sequence $(M_i)_{i \in \mathbb{N}}$ of finite-measure sets.
2. **Lemma 14 (`RadonArXiv.tex` lines 583–591)** (`tendsto_setIntegral_abs_sublatticeDensity_sub`,
   `cauchySeq_sublatticeDensity_frechet`, `exists_frechet_tendsto_radonNikodym`): for
   $\sigma$-finite measures $\mu, \nu$ with $D(\mu \Vert \nu) < \infty$, any sequence $(K_n)$ of
   finite sublattices containing $\emptyset$ on which $\mu, \nu$ are finite and
   $D(\mu|_{K_n} \Vert \nu|_{K_n}) \to D(\mu \Vert \nu)$, and any exhausting sequence
   $(M_i)_{i \in \mathbb{N}}$ of finite-measure measurable sets (with no assumption that $M_i$ lies
   in the sublattices $K_n$), the sublattice densities `sublatticeDensity μ ν (K n)` converge
   in $L^1(M_i, \nu)$ and in the Fréchet pseudometric `frechetDist ν M` to a nonnegative
   measurable Radon–Nikodym density $\rho$ satisfying $\mu = \rho \cdot \nu$.

## Main declarations

* `Papers.arxiv_2601_09308.frechetDist`,
  `Papers.arxiv_2601_09308.frechetDist_def`
* `Papers.arxiv_2601_09308.tendsto_setIntegral_abs_sublatticeDensity_sub`
* `Papers.arxiv_2601_09308.cauchySeq_sublatticeDensity_frechet`,
  `Papers.arxiv_2601_09308.exists_frechet_tendsto_radonNikodym`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`, Section III,
  lines 508–516 and 583–591): Lemma 14 (`frechetDist`,
  `tendsto_setIntegral_abs_sublatticeDensity_sub`, `cauchySeq_sublatticeDensity_frechet`,
  `exists_frechet_tendsto_radonNikodym`).
-/

public section

open MeasureTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

/-! ### Fréchet-Metric Cauchy Property and Convergence for $\sigma$-Finite Measures -/

section FrechetConvergence

/-- **Weighted Fréchet $L^1$ pseudometric** (`RadonArXiv.tex` lines 586–589) along an exhausting
sequence $(M_i)_{i \in \mathbb{N}}$ of measurable sets:
$\|f - g\| = \sum_{i=0}^\infty 2^{-(i+1)}
\frac{\int_{M_i} |f - g| \, d\nu}{1 + \int_{M_i} |f - g| \, d\nu}$. -/
noncomputable def frechetDist {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (M : ℕ → Set Ω) (f g : Ω → ℝ) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
    ((∫ x in M i, |f x - g x| ∂ν) / (1 + ∫ x in M i, |f x - g x| ∂ν))

/-- Definitional unfolding of `frechetDist`. -/
theorem frechetDist_def {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (M : ℕ → Set Ω) (f g : Ω → ℝ) :
    frechetDist ν M f g =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
        ((∫ x in M i, |f x - g x| ∂ν) / (1 + ∫ x in M i, |f x - g x| ∂ν)) := by
  rfl

private lemma frechetDist_tendsto_zero_of_setIntegral_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (M : ℕ → Set Ω) (f : ℕ → Ω → ℝ) (ρ : Ω → ℝ)
    (h_set : ∀ i : ℕ, Tendsto (fun n ↦ ∫ x in M i, |f n x - ρ x| ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ frechetDist ν M (f n) ρ) atTop (𝓝 0) := by
  have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k :=
    fun k ↦ by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hfin_N : ∀ i ∈ Finset.range K,
      ∃ N_i : ℕ, ∀ n ≥ N_i, ∫ x in M i, |f n x - ρ x| ∂ν < ε / 2 := fun i _ ↦ by
    obtain ⟨N_i, hNi⟩ := Metric.tendsto_atTop.mp (h_set i) (ε / 2) (half_pos hε)
    refine ⟨N_i, fun n hn ↦ ?_⟩
    have hdist := hNi n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hdist
  choose N_fn hN_fn using hfin_N
  let N₀ := (Finset.range K).sup fun i ↦ if hi : i ∈ Finset.range K then N_fn i hi else 0
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hterm_nn : ∀ i : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (i + 1) *
      ((∫ x in M i, |f n x - ρ x| ∂ν) / (1 + ∫ x in M i, |f n x - ρ x| ∂ν)) := fun i ↦ by
    have hI : 0 ≤ ∫ x in M i, |f n x - ρ x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _; positivity
  have hterm_le : ∀ i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
      ((∫ x in M i, |f n x - ρ x| ∂ν) / (1 + ∫ x in M i, |f n x - ρ x| ∂ν)) ≤
      (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    have hI : 0 ≤ ∫ x in M i, |f n x - ρ x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have hsumm : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) *
      ((∫ x in M i, |f n x - ρ x| ∂ν) / (1 + ∫ x in M i, |f n x - ρ x| ∂ν)) :=
    Summable.of_nonneg_of_le hterm_nn hterm_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective 1))
  rw [Real.dist_eq, sub_zero, frechetDist_def, abs_of_nonneg (tsum_nonneg hterm_nn),
    ← Summable.sum_add_tsum_nat_add K hsumm]
  have hhead : ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1) *
      ((∫ x in M i, |f n x - ρ x| ∂ν) / (1 + ∫ x in M i, |f n x - ρ x| ∂ν)) < ε / 2 := by
    calc ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1) *
          ((∫ x in M i, |f n x - ρ x| ∂ν) / (1 + ∫ x in M i, |f n x - ρ x| ∂ν))
        ≤ ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1) * (ε / 2) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hI : 0 ≤ ∫ x in M i, |f n x - ρ x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
          have hle_sup : N_fn i hi ≤ N₀ := by
            simpa [hi, N₀] using
              Finset.le_sup (f := fun j ↦ if hj : j ∈ Finset.range K then N_fn j hj else 0) hi
          exact (div_le_self hI (by linarith)).trans (hN_fn i hi n (hle_sup.trans hn)).le
      _ = (∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (i + 1)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
          (by rw [hgeom K]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) K]) (half_pos hε)
      _ = ε / 2 := one_mul _
  have htail : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + K + 1) *
      ((∫ x in M (i + K), |f n x - ρ x| ∂ν) /
        (1 + ∫ x in M (i + K), |f n x - ρ x| ∂ν)) < ε / 2 := by
    have hsumm_tail : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + K + 1) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (add_left_injective (K + 1))
    calc ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + K + 1) *
          ((∫ x in M (i + K), |f n x - ρ x| ∂ν) / (1 + ∫ x in M (i + K), |f n x - ρ x| ∂ν))
        ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + K + 1) :=
          Summable.tsum_le_tsum (fun i ↦ hterm_le (i + K))
            ((summable_nat_add_iff K).mpr hsumm) hsumm_tail
      _ = (1 / 2 : ℝ) ^ K := by
          have h1 : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + K + 1)) =
              fun i : ℕ ↦ (1 / 2 : ℝ) ^ K * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i) := by ext i; ring
          rw [h1, tsum_mul_left, tsum_mul_left, tsum_geometric_two]; ring
      _ < ε / 2 := hK
  linarith

private lemma sublattice_sup_mem {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K] (hbot : ⊥ ∈ K) :
    let _ : Fintype K := Fintype.ofFinite K
    Finset.univ.sup (fun x : K ↦ x.1) ∈ K := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  suffices h : ∀ s : Finset K, s.sup (fun x : K ↦ x.1) ∈ K from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact hbot
  | @insert a s _ ih => rw [Finset.sup_insert]; exact K.supClosed a.2 ih

private lemma sublatticeInfoProj_ne_top {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hνK : ∀ x ∈ K, ν x.1 ≠ ⊤)
    (hfin : let _ : OrderBot K :=
        { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≠ ⊤)
    {S : Set Ω} (hνS : ν S ≠ ⊤) :
    sublatticeInfoProj μ ν K S ≠ ⊤ := by
  let _ : MeasurableSpace Ω := m₀
  let _ : Fintype K := Fintype.ofFinite K
  let S_K : Set Ω := (Finset.univ.sup (fun x : K ↦ x.1)).1
  have hS_K_mem := sublattice_sup_mem K hbot
  have hS_K_meas : MeasurableSet S_K := (Finset.univ.sup (fun x : K ↦ x.1)).2
  have h_top_eq : sublatticeInfoProj μ ν K S_K = μ S_K :=
    sublatticeInfoProj_apply_mem μ ν K hbot hμK hνK hfin hS_K_meas hS_K_mem
  have h_in : sublatticeInfoProj μ ν K (S ∩ S_K) ≠ ⊤ :=
    ne_top_of_le_ne_top (h_top_eq ▸ hμK _ hS_K_mem) (measure_mono Set.inter_subset_right)
  have h_out : sublatticeInfoProj μ ν K (S \ S_K) ≠ ⊤ := by
    have h_compl := sublatticeInfoProj_restrict_compl μ ν K
    dsimp only at h_compl
    have h_eq : sublatticeInfoProj μ ν K (S \ S_K) = ν (S \ S_K) := by
      rw [Set.sdiff_eq, ← Measure.restrict_apply' hS_K_meas.compl, h_compl,
        Measure.restrict_apply' hS_K_meas.compl]
    rw [h_eq]
    exact ne_top_of_le_ne_top hνS (measure_mono Set.sdiff_subset)
  rw [← measure_inter_add_sdiff S hS_K_meas]
  exact ENNReal.add_ne_top.mpr ⟨h_in, h_out⟩

private lemma integrableOn_sublatticeDensity {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    (hbot : ⊥ ∈ K) (hμK : ∀ x ∈ K, μ x.1 ≠ ⊤) (hνK : ∀ x ∈ K, ν x.1 ≠ ⊤)
    (hfin : let _ : OrderBot K :=
        { bot := ⟨⊥, hbot⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K ↦ μ x.1.1) (fun x : K ↦ ν x.1.1) ≠ ⊤)
    {S : Set Ω} (hS : @MeasurableSet Ω m₀ S) (hνS : ν S ≠ ⊤) :
    let _ : MeasurableSpace Ω := m₀
    IntegrableOn (sublatticeDensity μ ν K) S ν := by
  let _ : MeasurableSpace Ω := m₀
  refine ⟨(measurable_sublatticeDensity μ ν K).aestronglyMeasurable, ?_⟩
  change ∫⁻ ω in S, ‖sublatticeDensity μ ν K ω‖ₑ ∂ν < ⊤
  have h_eq : (fun ω ↦ ‖sublatticeDensity μ ν K ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal (sublatticeDensity μ ν K ω) := by
    ext ω; exact Real.eNorm_of_nonneg (sublatticeDensity_nonneg μ ν K ω)
  rw [h_eq, ← sublatticeInfoProj_apply μ ν K hS]
  exact lt_top_iff_ne_top.mpr (sublatticeInfoProj_ne_top μ ν K hbot hμK hνK hfin hνS)

private lemma withDensity_sublatticeDensity_restrict {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (K : Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s}) [Finite K]
    {S : Set Ω} (hS : @MeasurableSet Ω m₀ S) :
    (ν.restrict S).withDensity (fun ω ↦ ENNReal.ofReal (sublatticeDensity μ ν K ω)) =
      (sublatticeInfoProj μ ν K).restrict S := by
  let _ : MeasurableSpace Ω := m₀
  refine Measure.ext fun A hA ↦ ?_
  rw [withDensity_apply _ hA, Measure.restrict_apply hA,
    sublatticeInfoProj_apply μ ν K (hA.inter hS)]
  change ∫⁻ ω, ENNReal.ofReal (sublatticeDensity μ ν K ω) ∂((ν.restrict S).restrict A) =
    ∫⁻ ω, ENNReal.ofReal (sublatticeDensity μ ν K ω) ∂(ν.restrict (A ∩ S))
  rw [Measure.restrict_restrict hA]

/-- **$L^1$ convergence on finite-measure sets**: for $\sigma$-finite measures $\mu, \nu$ with
$D(\mu \Vert \nu) < \infty$ and finite sublattices $K_n$ containing $\emptyset$ on which $\mu, \nu$
are finite with $D(\mu|_{K_n} \Vert \nu|_{K_n}) \to D(\mu \Vert \nu)$, the sublattice densities
`sublatticeDensity μ ν (K n)` converge in $L^1(S, \nu)$ to `(μ.rnDeriv ν).toReal` on every
measurable set $S$ with $\mu(S) < \infty$ and $\nu(S) < \infty$. -/
theorem tendsto_setIntegral_abs_sublatticeDensity_sub {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) [SigmaFinite μ] [SigmaFinite ν]
    (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (K : ℕ → Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
    (htend : Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) :=
        { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
      atTop (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν)))
    {S : Set Ω} (hS : @MeasurableSet Ω m₀ S) (hμS : μ S ≠ ⊤) (hνS : ν S ≠ ⊤) :
    Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      ∫ x in S, |sublatticeDensity μ ν (K n) x - (μ.rnDeriv ν x).toReal| ∂ν)
      atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := m₀
  have hac : μ ≪ ν := absolutelyContinuous_of_measureLatticeKLDiv_ne_top hfin
  let μn : ℕ → Measure Ω := fun n ↦
    let _ : Finite (K n) := (hK n).1
    sublatticeInfoProj μ ν (K n)
  let fn : ℕ → Ω → ℝ := fun n ↦
    let _ : Finite (K n) := (hK n).1
    sublatticeDensity μ ν (K n)
  have hfin_n : ∀ n,
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) :=
        { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1) ≠ ⊤ := fun n ↦ by
    have _ : Finite (K n) := (hK n).1
    refine ne_top_of_le_ne_top hfin ?_
    rw [measureLatticeKLDiv_def]
    exact le_iSup_of_le (K n) (le_iSup_of_le (hK n).1 (le_iSup_of_le (hK n).2.1 le_rfl))
  have hpyth : ∀ n, measureLatticeKLDiv μ ν =
      measureLatticeKLDiv μ (μn n) + measureLatticeKLDiv (μn n) ν := fun n ↦ by
    have _ : Finite (K n) := (hK n).1
    exact measureLatticeKLDiv_eq_add_sublatticeInfoProj μ ν μ (K n) (hK n).2.1 (hK n).2.2.1
      (hK n).2.2.2 (hfin_n n) (fun _ _ ↦ rfl)
  have hfin_rem : ∀ n, measureLatticeKLDiv μ (μn n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top hfin (by rw [hpyth n]; exact le_self_add)
  have hfin_proj : ∀ n, measureLatticeKLDiv (μn n) ν ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top hfin (by rw [hpyth n]; exact le_add_self)
  have heq_proj : ∀ n,
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) :=
        { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      measureLatticeKLDiv (μn n) ν =
        finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1) := fun n ↦ by
    have _ : Finite (K n) := (hK n).1
    exact measureLatticeKLDiv_sublatticeInfoProj_eq μ ν (K n) (hK n).2.1 (hK n).2.2.1
      (hK n).2.2.2 (hfin_n n)
  have ht_toReal : Tendsto (fun n ↦ (measureLatticeKLDiv μ (μn n)).toReal) atTop (𝓝 0) := by
    have ht_proj : Tendsto (fun n ↦ measureLatticeKLDiv (μn n) ν) atTop
        (𝓝 (measureLatticeKLDiv μ ν)) := htend.congr fun n ↦ (heq_proj n).symm
    have ht_diff : Tendsto (fun n ↦ (measureLatticeKLDiv μ ν).toReal -
        (measureLatticeKLDiv (μn n) ν).toReal) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (measureLatticeKLDiv μ ν).toReal)).sub
        ((ENNReal.continuousAt_toReal hfin).tendsto.comp ht_proj)
    refine ht_diff.congr fun n ↦ ?_
    have hsum := congrArg ENNReal.toReal (hpyth n)
    rw [ENNReal.toReal_add (hfin_rem n) (hfin_proj n)] at hsum
    linarith
  have ht_apply : Tendsto (fun n ↦ μn n S) atTop (𝓝 (μ S)) :=
    (tendsto_sublatticeInfoProj_apply μ ν hfin K hK htend hS).1
  have ht_real_apply : Tendsto (fun n ↦ (μn n).real S) atTop (𝓝 (μ.real S)) := by
    simpa [Measure.real, Function.comp_def] using (ENNReal.continuousAt_toReal hμS).tendsto.comp
      ht_apply
  have hupper : Tendsto (fun n ↦ ((2 * μ.real S + 4 * (μn n).real S) / 3) *
      (measureLatticeKLDiv μ (μn n)).toReal) atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun n ↦ (2 * μ.real S + 4 * (μn n).real S) / 3) atTop
        (𝓝 ((2 * μ.real S + 4 * μ.real S) / 3)) :=
      ((tendsto_const_nhds.add (ht_real_apply.const_mul 4)).div_const 3)
    simpa using hcoeff.mul ht_toReal
  have hsq : Tendsto
      (fun n ↦ (∫ x in S, |fn n x - (μ.rnDeriv ν x).toReal| ∂ν) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hupper
    have _ : Finite (K n) := (hK n).1
    let μS := μ.restrict S
    let νS := ν.restrict S
    have _ : IsFiniteMeasure μS :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμS⟩
    have _ : IsFiniteMeasure νS :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνS⟩
    have hμnS : μn n S ≠ ⊤ :=
      sublatticeInfoProj_ne_top μ ν (K n) (hK n).2.1 (hK n).2.2.1 (hK n).2.2.2
        (hfin_n n) hνS
    have _ : IsFiniteMeasure ((μn n).restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hμnS⟩
    have h_wd : νS.withDensity (fun ω ↦ ENNReal.ofReal (fn n ω)) = (μn n).restrict S :=
      withDensity_sublatticeDensity_restrict μ ν (K n) hS
    have h_kl_le : klDiv μS ((μn n).restrict S) ≤ measureLatticeKLDiv μ (μn n) := by
      rw [← measureLatticeKLDiv_eq_klDiv_of_isFiniteMeasure]
      exact measureLatticeKLDiv_restrict_le μ (μn n) hS
    have h_kl_fin :
        klDiv μS (νS.withDensity (fun ω ↦ ENNReal.ofReal (fn n ω))) ≠ ⊤ := by
      rw [h_wd]
      exact ne_top_of_le_ne_top (hfin_rem n) h_kl_le
    have hpinsker := sq_integral_abs_rnDeriv_sub_le_of_withDensity μS νS
      (measurable_sublatticeDensity μ ν (K n)) (sublatticeDensity_nonneg μ ν (K n))
      (integrableOn_sublatticeDensity μ ν (K n) (hK n).2.1 (hK n).2.2.1 (hK n).2.2.2
        (hfin_n n) hS hνS) h_kl_fin
    have hint_eq : ∫ x in S, |fn n x - (μ.rnDeriv ν x).toReal| ∂ν =
        ∫ x, |(μS.rnDeriv νS x).toReal - fn n x| ∂νS := by
      refine integral_congr_ae ?_
      filter_upwards [rnDeriv_restrict_ae_eq hac hS] with x hx
      rw [hx, abs_sub_comm]
    rw [hint_eq]
    refine hpinsker.trans ?_
    rw [h_wd]
    have hμS_real : μS.real Set.univ = μ.real S := by simp [Measure.real, μS]
    have hμnS_real : ((μn n).restrict S).real Set.univ = (μn n).real S := by
      simp [Measure.real]
    rw [hμS_real, hμnS_real]
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hfin_rem n) h_kl_le) ?_
    have h1 : 0 ≤ μ.real S := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (μn n).real S := ENNReal.toReal_nonneg
    positivity
  simpa [fn, Function.comp_def, Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)] using
    (Continuous.tendsto continuous_sqrt 0).comp hsq

/-- **Lemma 14 (`RadonArXiv.tex` lines 583–591), Fréchet Cauchy property**:
for $\sigma$-finite measures $\mu, \nu$ with $D(\mu \Vert \nu) < \infty$, an arbitrary exhausting
sequence $(M_i)_{i \in \mathbb{N}}$ of finite-measure measurable sets, and finite sublattices
$(K_n)_{n \in \mathbb{N}}$ containing $\emptyset$ on which $\mu, \nu$ are finite with
$D(\mu|_{K_n} \Vert \nu|_{K_n}) \to D(\mu \Vert \nu)$, the sublattice densities
`sublatticeDensity μ ν (K n)` form a Cauchy sequence in the Fréchet pseudometric
`frechetDist ν M`. -/
theorem cauchySeq_sublatticeDensity_frechet {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (M : ℕ → Set Ω) (hMm : ∀ k, @MeasurableSet Ω m₀ (M k))
    (hM_union : (⋃ k, M k) = Set.univ)
    (hM_μ : ∀ k, μ (M k) ≠ ⊤) (hM_ν : ∀ k, ν (M k) ≠ ⊤)
    (K : ℕ → Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
    (htend : Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) :=
        { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
      atTop (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν))) :
    ∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N,
      let _ : Finite (K p) := (hK p).1
      let _ : Finite (K q) := (hK q).1
      frechetDist ν M (sublatticeDensity μ ν (K p)) (sublatticeDensity μ ν (K q)) < ε := by
  let _ : MeasurableSpace Ω := m₀
  have _ : SigmaFinite μ :=
    ⟨⟨⟨M, fun _ ↦ trivial, fun k ↦ lt_top_iff_ne_top.mpr (hM_μ k), hM_union⟩⟩⟩
  have _ : SigmaFinite ν :=
    ⟨⟨⟨M, fun _ ↦ trivial, fun k ↦ lt_top_iff_ne_top.mpr (hM_ν k), hM_union⟩⟩⟩
  have hac : μ ≪ ν := absolutelyContinuous_of_measureLatticeKLDiv_ne_top hfin
  let fn : ℕ → Ω → ℝ := fun n ↦
    let _ : Finite (K n) := (hK n).1
    sublatticeDensity μ ν (K n)
  let ρ : Ω → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hfin_n : ∀ n,
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) :=
        { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1) ≠ ⊤ := fun n ↦ by
    have _ : Finite (K n) := (hK n).1
    refine ne_top_of_le_ne_top hfin ?_
    rw [measureLatticeKLDiv_def]
    exact le_iSup_of_le (K n) (le_iSup_of_le (hK n).1 (le_iSup_of_le (hK n).2.1 le_rfl))
  have hlim : Tendsto (fun n ↦ frechetDist ν M (fn n) ρ) atTop (𝓝 0) :=
    frechetDist_tendsto_zero_of_setIntegral_tendsto ν M fn ρ fun i ↦
      tendsto_setIntegral_abs_sublatticeDensity_sub μ ν hfin K hK htend
        (hMm i) (hM_μ i) (hM_ν i)
  have h_int : ∀ i n, IntegrableOn (fn n) (M i) ν := fun i n ↦ by
    have _ : Finite (K n) := (hK n).1
    exact integrableOn_sublatticeDensity μ ν (K n) (hK n).2.1 (hK n).2.2.1 (hK n).2.2.2
      (hfin_n n) (hMm i) (hM_ν i)
  have h_int_top : ∀ i, IntegrableOn ρ (M i) ν := fun i ↦ by
    have _ : IsFiniteMeasure (μ.restrict (M i)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hM_μ i)⟩
    have _ : IsFiniteMeasure (ν.restrict (M i)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hM_ν i)⟩
    refine (Measure.integrable_toReal_rnDeriv
      (μ := μ.restrict (M i)) (ν := ν.restrict (M i))).congr ?_
    filter_upwards [rnDeriv_restrict_ae_eq hac (hMm i)] with x hx
    exact congrArg ENNReal.toReal hx
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun p hp q hq ↦ ?_⟩
  have hnonneg_fd : ∀ f g : Ω → ℝ, 0 ≤ frechetDist ν M f g := fun f g ↦ tsum_nonneg fun i ↦ by
    have hI : 0 ≤ ∫ x in M i, |f x - g x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
    positivity
  have hp_lt : frechetDist ν M (fn p) ρ < ε / 2 := by
    have hdist := hN p hp; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg_fd _ _)] at hdist
  have hq_lt : frechetDist ν M (fn q) ρ < ε / 2 := by
    have hdist := hN q hq; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg_fd _ _)] at hdist
  have htri : frechetDist ν M (fn p) (fn q) ≤
      frechetDist ν M (fn p) ρ + frechetDist ν M (fn q) ρ := by
    rw [frechetDist_def, frechetDist_def, frechetDist_def]
    have hsumm : ∀ f g : Ω → ℝ, Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) *
        ((∫ x in M i, |f x - g x| ∂ν) / (1 + ∫ x in M i, |f x - g x| ∂ν)) := fun f g ↦
      Summable.of_nonneg_of_le
        (fun i ↦ by
          have hI : 0 ≤ ∫ x in M i, |f x - g x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
          positivity)
        (fun i ↦ by
          have hI : 0 ≤ ∫ x in M i, |f x - g x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
          exact mul_le_of_le_one_right (by positivity)
            ((div_le_one (by linarith)).mpr (by linarith)))
        ((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective (add_left_injective 1))
    rw [← (hsumm _ _).tsum_add (hsumm _ _)]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (hsumm _ _) ((hsumm _ _).add (hsumm _ _))
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let a := ∫ x in M i, |fn p x - fn q x| ∂ν
    let b := ∫ x in M i, |fn p x - ρ x| ∂ν
    let c := ∫ x in M i, |fn q x - ρ x| ∂ν
    have ha : 0 ≤ a := integral_nonneg fun _ ↦ abs_nonneg _
    have hb : 0 ≤ b := integral_nonneg fun _ ↦ abs_nonneg _
    have hc : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
    have habc : a ≤ b + c := by
      have hadd : b + c = ∫ x in M i, (|fn p x - ρ x| + |fn q x - ρ x|) ∂ν :=
        (integral_add ((h_int i p).sub (h_int_top i)).abs
          ((h_int i q).sub (h_int_top i)).abs).symm
      rw [hadd]
      refine integral_mono ((h_int i p).sub (h_int i q)).abs
        (((h_int i p).sub (h_int_top i)).abs.add ((h_int i q).sub (h_int_top i)).abs) (fun x ↦ ?_)
      have h1 := abs_sub_le (fn p x) (ρ x) (fn q x)
      have h2 := abs_sub_comm (fn q x) (ρ x)
      linarith
    calc a / (1 + a) ≤ (b + c) / (1 + (b + c)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      _ = b / (1 + (b + c)) + c / (1 + (b + c)) := add_div _ _ _
      _ ≤ b / (1 + b) + c / (1 + c) :=
          add_le_add (div_le_div_of_nonneg_left hb (by linarith) (by linarith))
            (div_le_div_of_nonneg_left hc (by linarith) (by linarith))
  exact htri.trans_lt (by linarith)

/-- **Lemma 14 (`RadonArXiv.tex` lines 583–591), Fréchet Radon–Nikodym limit**:
for $\sigma$-finite measures $\mu, \nu$ with $D(\mu \Vert \nu) < \infty$, an arbitrary exhausting
sequence $(M_i)_{i \in \mathbb{N}}$ of finite-measure measurable sets, and finite sublattices
$(K_n)_{n \in \mathbb{N}}$ containing $\emptyset$ on which $\mu, \nu$ are finite with
$D(\mu|_{K_n} \Vert \nu|_{K_n}) \to D(\mu \Vert \nu)$, the sublattice densities
`sublatticeDensity μ ν (K n)` converge in the Fréchet pseudometric `frechetDist ν M` to a
nonnegative measurable density $\rho$ satisfying $\mu(A) = \int_A \rho \, d\nu$ for all measurable
$A$ and $\mu = \rho \cdot \nu$. -/
theorem exists_frechet_tendsto_radonNikodym {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ ν : @Measure Ω m₀) (hfin : @measureLatticeKLDiv Ω m₀ μ ν ≠ ⊤)
    (M : ℕ → Set Ω) (hMm : ∀ k, @MeasurableSet Ω m₀ (M k))
    (hM_union : (⋃ k, M k) = Set.univ)
    (hM_μ : ∀ k, μ (M k) ≠ ⊤) (hM_ν : ∀ k, ν (M k) ≠ ⊤)
    (K : ℕ → Sublattice {s : Set Ω // @MeasurableSet Ω m₀ s})
    (hK : ∀ n, Finite (K n) ∧ ⊥ ∈ K n ∧ (∀ x ∈ K n, μ x.1 ≠ ⊤) ∧ (∀ x ∈ K n, ν x.1 ≠ ⊤))
    (htend : Tendsto (fun n ↦
      let _ : Finite (K n) := (hK n).1
      let _ : OrderBot (K n) :=
        { bot := ⟨⊥, (hK n).2.1⟩, bot_le := fun x ↦ bot_le (a := x.1) }
      finDistribLatticeKLDiv (fun x : K n ↦ μ x.1.1) (fun x : K n ↦ ν x.1.1))
      atTop (𝓝 (@measureLatticeKLDiv Ω m₀ μ ν))) :
    ∃ ρ : Ω → ℝ, @Measurable Ω ℝ m₀ _ ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      Tendsto (fun n ↦
        let _ : Finite (K n) := (hK n).1
        frechetDist ν M (sublatticeDensity μ ν (K n)) ρ) atTop (𝓝 0) ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₀ A → μ A = ∫⁻ x in A, ENNReal.ofReal (ρ x) ∂ν) ∧
      μ = ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
  let _ : MeasurableSpace Ω := m₀
  have _ : SigmaFinite μ :=
    ⟨⟨⟨M, fun _ ↦ trivial, fun k ↦ lt_top_iff_ne_top.mpr (hM_μ k), hM_union⟩⟩⟩
  have _ : SigmaFinite ν :=
    ⟨⟨⟨M, fun _ ↦ trivial, fun k ↦ lt_top_iff_ne_top.mpr (hM_ν k), hM_union⟩⟩⟩
  have hac : μ ≪ ν := absolutelyContinuous_of_measureLatticeKLDiv_ne_top hfin
  let ρ : Ω → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hA_eq : ∀ A : Set Ω, MeasurableSet A → μ A = ∫⁻ x in A, ENNReal.ofReal (ρ x) ∂ν := by
    intro A hA
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hac, withDensity_apply _ hA]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx _
    exact (ENNReal.ofReal_toReal hx).symm
  refine ⟨ρ, (μ.measurable_rnDeriv ν).ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    frechetDist_tendsto_zero_of_setIntegral_tendsto ν M
      (fun n ↦ let _ := (hK n).1; sublatticeDensity μ ν (K n)) ρ
      (fun i ↦ tendsto_setIntegral_abs_sublatticeDensity_sub μ ν hfin K hK htend
        (hMm i) (hM_μ i) (hM_ν i)),
    hA_eq, Measure.ext fun A hA ↦ (hA_eq A hA).trans (withDensity_apply _ hA).symm⟩

end FrechetConvergence

end Papers.arxiv_2601_09308
