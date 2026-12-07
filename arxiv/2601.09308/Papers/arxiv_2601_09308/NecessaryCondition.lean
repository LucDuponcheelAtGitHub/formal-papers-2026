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

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2601_09308.PointwiseConvergence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import PaperLib.MeasureTheory.Measure.AtomlessTransport

/-!
# Finite Divergence as a Necessary Condition

Formalization of Section IV-B ("Finite divergence as a necessary condition", Lemma 21 and
Theorem 22) of Peter Harremoës, *An Information Theoretic Proof of the Radon-Nikodym Theorem*
(`arXiv:2601.09308v2`).

We formalize:
1. **Decreasing density upper bound near $0$** (`RadonArXiv.tex` Lemma 21, lines 782–800):
   the dyadic series divergence estimate `half_mul_le_sum_setIntegral_of_antitoneOn_of_inv_le`
   and the existence of $\varepsilon \in (0, 1]$ such that $\rho(x) \le 1/x$ for all
   $x \in (0, \varepsilon]$ (`exists_pos_le_inv_of_antitoneOn_integrableOn`) whenever
   $\rho : \mathbb{R} \to \mathbb{R}$ is nonnegative, antitone, and integrable on $(0, 1]$.
2. **Hardy–Littlewood continuous filtration system on $(0, 1]$** (`RadonArXiv.tex` lines 807–852):
   the threshold-averaged density `thresholdAvgDensity`, the Hardy–Littlewood maximal density
   `hardyLittlewoodMaxDensity` (and its extended-nonnegative counterpart
   `hardyLittlewoodEMaxDensity`), domination `thresholdAvgDensity_le_hardyLittlewoodMaxDensity`,
   right-limit attainment `tendsto_thresholdAvgDensity_nhdsGT`, countable rational supremum
   identities `iSup_rat_thresholdAvgDensity_eq_hardyLittlewoodMaxDensity` and
   `iSup_rat_ofReal_thresholdAvgDensity_eq_hardyLittlewoodEMaxDensity`, the Tonelli integral
   identity `lintegral_hardyLittlewoodEMaxDensity_Ioc`, divergence of the maximal integral
   `lintegral_hardyLittlewoodEMaxDensity_eq_top`, countable sequence
   selection `exists_seq_lintegral_iSup_thresholdAvgDensity_eq_top`, and monotone divergence of
   running maxima `tendsto_integral_sup_thresholdAvgDensity_atTop`.
3. **Finite divergence as a necessary condition** (`RadonArXiv.tex` Theorem 22, lines 801–852):
   finite sub-$\sigma$-algebras `IsFiniteSubalgebra`, the two-atom subalgebra characterization
   `measurableSet_generateFrom_singleton_iff`, `isFiniteSubalgebra_generateFrom_singleton`, and
   exact trimmed-density evaluation `trimDensity_generateFrom_singleton_ae_eq`, together with
   Theorem 22 showing that when $\mu, \nu$ are finite measures with $\nu$ nonzero and atomless
   and $D(\mu \Vert \nu) = \infty$ (without requiring $\mu \ll \nu$), there exists a sequence of
   finite sub-$\sigma$-algebras $(F_i)_{i \in \mathbb{N}}$ whose trimmed Radon–Nikodym densities
   $\rho_i = \mathrm{d}\mu_{\mid F_i} / \mathrm{d}\nu_{\mid F_i}$ satisfy
   $\int \sup_i \rho_i \, \mathrm{d}\nu = \infty$ and
   $\int \max_{i \le N} \rho_i \, \mathrm{d}\nu \to \infty$ as $N \to \infty$
   (`exists_finiteSubalgebra_seq_of_klDiv_eq_top`).

## Main declarations

* `Papers.arxiv_2601_09308.half_le_setIntegral_Ioc_of_antitoneOn_of_inv_le`
* `Papers.arxiv_2601_09308.half_mul_le_sum_setIntegral_of_antitoneOn_of_inv_le`
* `Papers.arxiv_2601_09308.exists_pos_le_inv_of_antitoneOn_integrableOn`
* `Papers.arxiv_2601_09308.thresholdAvgDensity`,
  `Papers.arxiv_2601_09308.hardyLittlewoodMaxDensity`,
  `Papers.arxiv_2601_09308.hardyLittlewoodEMaxDensity`
* `Papers.arxiv_2601_09308.thresholdAvgDensity_le_hardyLittlewoodMaxDensity`
* `Papers.arxiv_2601_09308.tendsto_thresholdAvgDensity_nhdsGT`
* `Papers.arxiv_2601_09308.iSup_rat_thresholdAvgDensity_eq_hardyLittlewoodMaxDensity`
* `Papers.arxiv_2601_09308.iSup_rat_ofReal_thresholdAvgDensity_eq_hardyLittlewoodEMaxDensity`
* `Papers.arxiv_2601_09308.lintegral_hardyLittlewoodEMaxDensity_Ioc`
* `Papers.arxiv_2601_09308.lintegral_hardyLittlewoodEMaxDensity_eq_top`
* `Papers.arxiv_2601_09308.monotone_runningMax_zero`
* `Papers.arxiv_2601_09308.exists_seq_lintegral_iSup_thresholdAvgDensity_eq_top`
* `Papers.arxiv_2601_09308.tendsto_integral_sup_thresholdAvgDensity_atTop`
* `Papers.arxiv_2601_09308.IsFiniteSubalgebra`
* `Papers.arxiv_2601_09308.measurableSet_generateFrom_singleton_iff`
* `Papers.arxiv_2601_09308.isFiniteSubalgebra_generateFrom_singleton`
* `Papers.arxiv_2601_09308.trimDensity_generateFrom_singleton_ae_eq`
* `Papers.arxiv_2601_09308.exists_finiteSubalgebra_seq_of_klDiv_eq_top`

## Source correspondence

* `RadonArXiv.tex` (`arXiv:2601.09308v2`, Section IV-B,
  lines 763–852): Lemma 21 (lines 782–800) and Theorem 22 (lines 801–852).
-/

public section

open MeasureTheory InformationTheory Real Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09308

private lemma ioc_disjoint_ioc_same (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1

/-! ### 1. Lemma 21: Upper Bound $\rho(x) \le 1/x$ Near $0$ for Decreasing Integrable Densities -/

section DecreasingDensityBound

/-- Single dyadic interval lower bound from the proof of Lemma 21: if $\rho$ is antitone and
integrable on $(0, 1]$, $a, b \in (0, 1]$ satisfy $a \le b / 2$, and $b^{-1} \le \rho(b)$, then
$\frac{1}{2} \le \int_a^b \rho(t)\,\mathrm{d}t$. -/
theorem half_le_setIntegral_Ioc_of_antitoneOn_of_inv_le {ρ : ℝ → ℝ}
    (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1)) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1)
    (hab : a ≤ b / 2) (hinv : b⁻¹ ≤ ρ b) :
    (1 / 2 : ℝ) ≤ ∫ t in Ioc a b, ρ t := by
  have hsub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun t ht ↦ ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  have hb_pos : 0 < b := hb.1
  have hab_le : a ≤ b := by linarith
  have hconst_le : ∫ _ in Ioc a b, b⁻¹ ≤ ∫ t in Ioc a b, ρ t := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hρ_int.mono_set hsub)
      measurableSet_Ioc fun t ht ↦ ?_
    exact hinv.trans (hρ_anti (hsub ht) hb ht.2)
  have hconst_eq : (∫ _ in Ioc a b, b⁻¹) = (b - a) * b⁻¹ := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab_le), smul_eq_mul]
  have hhalf : (1 / 2 : ℝ) ≤ (b - a) * b⁻¹ := by
    have hba : b / 2 ≤ b - a := by linarith
    calc (1 / 2 : ℝ) = (b / 2) * b⁻¹ := by field_simp [hb_pos.ne']
      _ ≤ (b - a) * b⁻¹ := mul_le_mul_of_nonneg_right hba (inv_nonneg.mpr hb_pos.le)
  exact hhalf.trans (hconst_eq ▸ hconst_le)

private lemma sum_setIntegral_Ioc_eq_setIntegral {ρ : ℝ → ℝ}
    (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {x : ℕ → ℝ} (hx_mem : ∀ n, x n ∈ Ioc (0 : ℝ) 1) (hx_anti : ∀ n, x (n + 1) ≤ x n) :
    ∀ N : ℕ, (∑ n ∈ Finset.range N, ∫ t in Ioc (x (n + 1)) (x n), ρ t) =
      ∫ t in Ioc (x N) (x 0), ρ t ∧ x N ≤ x 0
  | 0 => ⟨by simp, le_rfl⟩
  | N + 1 => by
    obtain ⟨ih_eq, ih_le⟩ := sum_setIntegral_Ioc_eq_setIntegral hρ_int hx_mem hx_anti N
    have hstep : x (N + 1) ≤ x N := hx_anti N
    have hsub₁ : Ioc (x (N + 1)) (x N) ⊆ Ioc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨(hx_mem (N + 1)).1.trans ht.1, ht.2.trans (hx_mem N).2⟩
    have hsub₂ : Ioc (x N) (x 0) ⊆ Ioc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨(hx_mem N).1.trans ht.1, ht.2.trans (hx_mem 0).2⟩
    refine ⟨?_, hstep.trans ih_le⟩
    rw [Finset.sum_range_succ, ih_eq, add_comm,
      ← setIntegral_union (ioc_disjoint_ioc_same _ _ _) measurableSet_Ioc
        (hρ_int.mono_set hsub₁) (hρ_int.mono_set hsub₂),
      Ioc_union_Ioc_eq_Ioc hstep ih_le]

/-- **Dyadic series divergence step (Lemma 21 proof)**: if $\rho : \mathbb{R} \to \mathbb{R}$ is
nonnegative, antitone, and integrable on $(0, 1]$, and $x : \mathbb{N} \to (0, 1]$ satisfies
$x_{n+1} \le x_n / 2$ and $\rho(x_n) \ge 1 / x_n$ for all $n$, then for every $N \in \mathbb{N}$,
$N / 2 \le \sum_{n < N} \int_{x_{n+1}}^{x_n} \rho(t)\,\mathrm{d}t \le
\int_0^1 \rho(t)\,\mathrm{d}t$. -/
theorem half_mul_le_sum_setIntegral_of_antitoneOn_of_inv_le {ρ : ℝ → ℝ}
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1))
    (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {x : ℕ → ℝ} (hx_mem : ∀ n, x n ∈ Ioc (0 : ℝ) 1) (hx_half : ∀ n, x (n + 1) ≤ x n / 2)
    (hx_inv : ∀ n, (x n)⁻¹ ≤ ρ (x n)) (N : ℕ) :
    (N : ℝ) / 2 ≤ (∑ n ∈ Finset.range N, ∫ t in Ioc (x (n + 1)) (x n), ρ t) ∧
      (N : ℝ) / 2 ≤ ∫ t in Ioc (0 : ℝ) 1, ρ t := by
  have hsum_le : (N : ℝ) / 2 ≤ ∑ n ∈ Finset.range N, ∫ t in Ioc (x (n + 1)) (x n), ρ t := by
    calc (N : ℝ) / 2 = ∑ _n ∈ Finset.range N, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ n ∈ Finset.range N, ∫ t in Ioc (x (n + 1)) (x n), ρ t :=
          Finset.sum_le_sum fun n _ ↦ half_le_setIntegral_Ioc_of_antitoneOn_of_inv_le
            hρ_anti hρ_int (hx_mem (n + 1)) (hx_mem n) (hx_half n) (hx_inv n)
  have hx_anti : ∀ n, x (n + 1) ≤ x n := fun n ↦
    (hx_half n).trans (by linarith [(hx_mem n).1])
  obtain ⟨hunion, _⟩ := sum_setIntegral_Ioc_eq_setIntegral hρ_int hx_mem hx_anti N
  have hsub : Ioc (x N) (x 0) ⊆ Ioc (0 : ℝ) 1 :=
    fun t ht ↦ ⟨(hx_mem N).1.trans ht.1, ht.2.trans (hx_mem 0).2⟩
  have hnn_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 ≤ ρ t :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hρ_nn)
  have hmono : ∫ t in Ioc (x N) (x 0), ρ t ≤ ∫ t in Ioc (0 : ℝ) 1, ρ t :=
    setIntegral_mono_set hρ_int hnn_ae hsub.eventuallySubset
  exact ⟨hsum_le, hsum_le.trans (hunion.trans_le hmono)⟩

/-- **Upper bound $\rho(x) \le 1/x$ near $0$ for decreasing integrable densities**: if
$\rho : \mathbb{R} \to \mathbb{R}$ is nonnegative, antitone, and integrable on $(0, 1]$, then
there exists $\varepsilon \in (0, 1]$ such that $\rho(x) \le x^{-1}$ for all
$x \in (0, \varepsilon]$. -/
theorem exists_pos_le_inv_of_antitoneOn_integrableOn {ρ : ℝ → ℝ}
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1))
    (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ioc 0 ε, ρ x ≤ x⁻¹ := by
  by_contra hno
  push Not at hno
  have hstep : ∀ a ∈ Ioc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1, y ≤ a / 2 ∧ y⁻¹ ≤ ρ y := fun a ha ↦ by
    have ha2 : a / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    obtain ⟨y, hy, hlt⟩ := hno (a / 2) ha2
    exact ⟨y, ⟨hy.1, hy.2.trans ha2.2⟩, hy.2, hlt.le⟩
  obtain ⟨x₀, hx₀, hinv₀⟩ := hno 1 ⟨zero_lt_one, le_rfl⟩
  let seq : ℕ → {y : ℝ // y ∈ Ioc (0 : ℝ) 1 ∧ y⁻¹ ≤ ρ y} :=
    Nat.rec ⟨x₀, hx₀, hinv₀.le⟩ fun _ ih ↦
      let h := hstep ih.1 ih.2.1
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
  let x : ℕ → ℝ := fun n ↦ (seq n).1
  have hx_mem : ∀ n, x n ∈ Ioc (0 : ℝ) 1 := fun n ↦ (seq n).2.1
  have hx_inv : ∀ n, (x n)⁻¹ ≤ ρ (x n) := fun n ↦ (seq n).2.2
  have hx_half : ∀ n, x (n + 1) ≤ x n / 2 := fun n ↦
    (Classical.choose_spec (hstep (seq n).1 (seq n).2.1)).2.1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ∫ t in Ioc (0 : ℝ) 1, ρ t)
  have hle := (half_mul_le_sum_setIntegral_of_antitoneOn_of_inv_le
    hρ_nn hρ_anti hρ_int hx_mem hx_half hx_inv N).2
  linarith

end DecreasingDensityBound

/-! ### 2. Hardy–Littlewood Continuous Filtration System on $(0, 1]$ -/

section HardyLittlewoodMaximal

/-- The threshold-averaged density $\rho_t(x)$ for $t \in (0, 1]$, equal to
$t^{-1} \int_{(0, t]} \rho(s)\,\mathrm{d}s$ for $x \in (0, t)$, to $\rho(x)$ for
$x \in [t, 1]$, and to $0$ otherwise. -/
@[expose] noncomputable def thresholdAvgDensity (ρ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) t then t⁻¹ * ∫ s in Ioc (0 : ℝ) t, ρ s
  else if x ∈ Icc t 1 then ρ x
  else 0

/-- Definitional unfolding of `thresholdAvgDensity`. -/
theorem thresholdAvgDensity_def (ρ : ℝ → ℝ) (t x : ℝ) :
    thresholdAvgDensity ρ t x =
      if x ∈ Ioo (0 : ℝ) t then t⁻¹ * ∫ s in Ioc (0 : ℝ) t, ρ s
      else if x ∈ Icc t 1 then ρ x
      else 0 :=
  rfl

/-- Evaluation of `thresholdAvgDensity` on $(0, t)$. -/
@[simp, grind =]
theorem thresholdAvgDensity_apply_of_mem_Ioo (ρ : ℝ → ℝ) {t x : ℝ} (hx : x ∈ Ioo (0 : ℝ) t) :
    thresholdAvgDensity ρ t x = t⁻¹ * ∫ s in Ioc (0 : ℝ) t, ρ s :=
  ite_eq_left hx

/-- Evaluation of `thresholdAvgDensity` on $[t, 1]$. -/
@[simp, grind =]
theorem thresholdAvgDensity_apply_of_mem_Icc (ρ : ℝ → ℝ) {t x : ℝ} (hx : x ∈ Icc t 1) :
    thresholdAvgDensity ρ t x = ρ x := by
  have hnot : x ∉ Ioo (0 : ℝ) t := fun h ↦ not_lt.mpr hx.1 h.2
  rw [thresholdAvgDensity_def, ite_eq_right hnot, ite_eq_left hx]

/-- `thresholdAvgDensity ρ t x` is nonnegative everywhere when `ρ ≥ 0` on `(0, 1]` and
`t ∈ (0, 1]`. -/
theorem thresholdAvgDensity_nonneg {ρ : ℝ → ℝ} (hρ_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ s)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ thresholdAvgDensity ρ t x := by
  rw [thresholdAvgDensity_def]
  split_ifs with hx1 hx2
  · refine mul_nonneg (inv_nonneg.mpr ht.1.le) ?_
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    exact hρ_nn s ⟨hs.1, hs.2.trans ht.2⟩
  · exact hρ_nn x ⟨ht.1.trans_le hx2.1, hx2.2⟩
  · exact le_rfl

/-- The Hardy–Littlewood maximal density
$\rho_{\max}(x) = x^{-1} \int_{(0, x]} \rho(s)\,\mathrm{d}s$ for $x \in (0, 1]$ and $0$
otherwise. -/
@[expose] noncomputable def hardyLittlewoodMaxDensity (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioc (0 : ℝ) 1 then x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s else 0

/-- Definitional unfolding of `hardyLittlewoodMaxDensity`. -/
theorem hardyLittlewoodMaxDensity_def (ρ : ℝ → ℝ) (x : ℝ) :
    hardyLittlewoodMaxDensity ρ x =
      if x ∈ Ioc (0 : ℝ) 1 then x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s else 0 :=
  rfl

/-- Evaluation of `hardyLittlewoodMaxDensity` on $(0, 1]$. -/
@[simp, grind =]
theorem hardyLittlewoodMaxDensity_apply_of_mem_Ioc (ρ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    hardyLittlewoodMaxDensity ρ x = x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s :=
  ite_eq_left hx

/-- `hardyLittlewoodMaxDensity ρ x` is nonnegative everywhere when `ρ ≥ 0` on `(0, 1]`. -/
theorem hardyLittlewoodMaxDensity_nonneg {ρ : ℝ → ℝ} (hρ_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ s)
    (x : ℝ) :
    0 ≤ hardyLittlewoodMaxDensity ρ x := by
  rw [hardyLittlewoodMaxDensity_def]
  split_ifs with hx
  · refine mul_nonneg (inv_nonneg.mpr hx.1.le) ?_
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    exact hρ_nn s ⟨hs.1, hs.2.trans hx.2⟩
  · exact le_rfl

/-- Extended-nonnegative Hardy–Littlewood maximal density `ENNReal.ofReal (ρ_max x)`. -/
@[expose] noncomputable def hardyLittlewoodEMaxDensity (ρ : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hardyLittlewoodMaxDensity ρ x)

/-- Definitional unfolding of `hardyLittlewoodEMaxDensity`. -/
theorem hardyLittlewoodEMaxDensity_def (ρ : ℝ → ℝ) (x : ℝ) :
    hardyLittlewoodEMaxDensity ρ x = ENNReal.ofReal (hardyLittlewoodMaxDensity ρ x) :=
  rfl

/-- Pointwise evaluation of `hardyLittlewoodEMaxDensity`. -/
@[grind =]
theorem hardyLittlewoodEMaxDensity_apply (ρ : ℝ → ℝ) (x : ℝ) :
    hardyLittlewoodEMaxDensity ρ x = ENNReal.ofReal (hardyLittlewoodMaxDensity ρ x) :=
  rfl

private lemma mul_ρ_le_setIntegral_Ioc_of_antitoneOn {ρ : ℝ → ℝ}
    (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1)) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x * ρ x ≤ ∫ s in Ioc (0 : ℝ) x, ρ s := by
  have hsub : Ioc (0 : ℝ) x ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1, hs.2.trans hx.2⟩
  have hconst : (∫ _ in Ioc (0 : ℝ) x, ρ x) = x * ρ x := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hx.1.le, smul_eq_mul]
  rw [← hconst]
  exact setIntegral_mono_on (integrableOn_const (by simp)) (hρ_int.mono_set hsub)
    measurableSet_Ioc fun s hs ↦ hρ_anti (hsub hs) hx hs.2

private lemma avg_Ioc_antitoneOn {ρ : ℝ → ℝ}
    (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1)) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {x t : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (hxt : x ≤ t) :
    t⁻¹ * ∫ s in Ioc (0 : ℝ) t, ρ s ≤ x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s := by
  rcases eq_or_lt_of_le hxt with rfl | hlt
  · exact le_rfl
  have hsub1 : Ioc (0 : ℝ) x ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1, hs.2.trans hx.2⟩
  have hsub2 : Ioc x t ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨hx.1.trans hs.1, hs.2.trans ht.2⟩
  have hunion : ∫ s in Ioc (0 : ℝ) t, ρ s =
      (∫ s in Ioc (0 : ℝ) x, ρ s) + ∫ s in Ioc x t, ρ s := by
    rw [← setIntegral_union (ioc_disjoint_ioc_same _ _ _) measurableSet_Ioc
      (hρ_int.mono_set hsub1) (hρ_int.mono_set hsub2),
      Ioc_union_Ioc_eq_Ioc hx.1.le hlt.le]
  have htail : ∫ s in Ioc x t, ρ s ≤ (t - x) * ρ x := by
    have hconst : (∫ _ in Ioc x t, ρ x) = (t - x) * ρ x := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), smul_eq_mul]
    rw [← hconst]
    exact setIntegral_mono_on (hρ_int.mono_set hsub2) (integrableOn_const (by simp))
      measurableSet_Ioc fun s hs ↦ hρ_anti hx (hsub2 hs) hs.1.le
  have hhead : x * ρ x ≤ ∫ s in Ioc (0 : ℝ) x, ρ s :=
    mul_ρ_le_setIntegral_Ioc_of_antitoneOn hρ_anti hρ_int hx
  have hxpos : 0 < x := hx.1
  have htpos : 0 < t := ht.1
  have hmul : (∫ s in Ioc (0 : ℝ) t, ρ s) * x ≤ (∫ s in Ioc (0 : ℝ) x, ρ s) * t := by
    rw [hunion]
    nlinarith
  have hstep : ∫ s in Ioc (0 : ℝ) t, ρ s ≤ t * (x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s) := by
    calc ∫ s in Ioc (0 : ℝ) t, ρ s
        ≤ ((∫ s in Ioc (0 : ℝ) x, ρ s) * t) * x⁻¹ := (le_mul_inv_iff₀ hxpos).mpr hmul
      _ = t * (x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s) := by ring
  calc t⁻¹ * ∫ s in Ioc (0 : ℝ) t, ρ s
      ≤ t⁻¹ * (t * (x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s)) :=
        mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr htpos.le)
    _ = x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s := inv_mul_cancel_left₀ htpos.ne' _

/-- **Pointwise domination by the Hardy–Littlewood maximal density**: when $\rho$ is antitone and
integrable on $(0, 1]$ and $t \in (0, 1]$, we have $\rho_t(x) \le \rho_{\max}(x)$ for every
$x \in \mathbb{R}$. -/
theorem thresholdAvgDensity_le_hardyLittlewoodMaxDensity {ρ : ℝ → ℝ}
    (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1)) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (x : ℝ) :
    thresholdAvgDensity ρ t x ≤ hardyLittlewoodMaxDensity ρ x := by
  rw [thresholdAvgDensity_def]
  split_ifs with hx1 hx2
  · have hx : x ∈ Ioc (0 : ℝ) 1 := ⟨hx1.1, hx1.2.le.trans ht.2⟩
    rw [hardyLittlewoodMaxDensity_apply_of_mem_Ioc ρ hx]
    exact avg_Ioc_antitoneOn hρ_anti hρ_int hx ht hx1.2.le
  · have hx : x ∈ Ioc (0 : ℝ) 1 := ⟨ht.1.trans_le hx2.1, hx2.2⟩
    rw [hardyLittlewoodMaxDensity_apply_of_mem_Ioc ρ hx]
    have hmul := mul_ρ_le_setIntegral_Ioc_of_antitoneOn hρ_anti hρ_int hx
    rw [le_inv_mul_iff₀ hx.1]
    exact hmul
  · have hnot : x ∉ Ioc (0 : ℝ) 1 := fun hx ↦ by
      rcases lt_or_ge x t with hlt | hge
      · exact hx1 ⟨hx.1, hlt⟩
      · exact hx2 ⟨hge, hx.2⟩
    rw [hardyLittlewoodMaxDensity_def, ite_eq_right hnot]

/-- Right-limit attainment at $x \in (0, 1)$: as $t \to x^+$,
$\rho_t(x) \to \rho_{\max}(x)$. -/
theorem tendsto_thresholdAvgDensity_nhdsGT {ρ : ℝ → ℝ}
    (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun t ↦ thresholdAvgDensity ρ t x) (𝓝[>] x)
      (𝓝 (hardyLittlewoodMaxDensity ρ x)) := by
  have hcont_prim : ContinuousAt (fun t ↦ ∫ s in Ioc (0 : ℝ) t, ρ s) x := by
    have hρ_icc : IntegrableOn ρ (Icc (0 : ℝ) 1) volume := by
      rw [IntegrableOn, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
      exact hρ_int
    exact (intervalIntegral.continuousOn_primitive hρ_icc).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hcont_prod : ContinuousAt (fun t : ℝ ↦ t⁻¹ * ∫ s in Ioc (0 : ℝ) t, ρ s) x :=
    (continuousAt_inv₀ hx.1.ne').mul hcont_prim
  have hev : ∀ᶠ t in 𝓝[>] x,
      thresholdAvgDensity ρ t x = t⁻¹ * ∫ s in Ioc (0 : ℝ) t, ρ s := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with t ht
    exact thresholdAvgDensity_apply_of_mem_Ioo ρ ⟨hx.1, ht.1⟩
  have hlim : (x⁻¹ * ∫ s in Ioc (0 : ℝ) x, ρ s) = hardyLittlewoodMaxDensity ρ x :=
    (hardyLittlewoodMaxDensity_apply_of_mem_Ioc ρ ⟨hx.1, hx.2.le⟩).symm
  rw [← hlim]
  exact (hcont_prod.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)

/-- Countable rational supremum representation of $\rho_{\max}(x)$ on $(0, 1)$. -/
theorem iSup_rat_thresholdAvgDensity_eq_hardyLittlewoodMaxDensity {ρ : ℝ → ℝ}
    (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1)) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (⨆ q : {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1}, thresholdAvgDensity ρ q.1 x) =
      hardyLittlewoodMaxDensity ρ x := by
  have hne_rat : Nonempty {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1} :=
    ⟨⟨1, ⟨by norm_num, by norm_num⟩⟩⟩
  have hbdd : BddAbove (range fun q : {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1} ↦
      thresholdAvgDensity ρ q.1 x) :=
    ⟨hardyLittlewoodMaxDensity ρ x, by
      rintro _ ⟨q, rfl⟩
      exact thresholdAvgDensity_le_hardyLittlewoodMaxDensity hρ_anti hρ_int q.2 x⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun q ↦ ?_
    exact thresholdAvgDensity_le_hardyLittlewoodMaxDensity hρ_anti hρ_int q.2 x
  · refine le_of_forall_lt fun y hy ↦ ?_
    have hev := (tendsto_thresholdAvgDensity_nhdsGT hρ_int hx).eventually (eventually_gt_nhds hy)
    obtain ⟨t, ht_y, ht_mem⟩ := (hev.and (Ioo_mem_nhdsGT hx.2)).exists
    obtain ⟨q, hxq, hqt⟩ := exists_rat_btwn ht_mem.1
    have hq_mem : (q : ℝ) ∈ Ioc (0 : ℝ) 1 :=
      ⟨hx.1.trans hxq, hqt.le.trans ht_mem.2.le⟩
    have hq_le : thresholdAvgDensity ρ t x ≤ thresholdAvgDensity ρ q x := by
      rw [thresholdAvgDensity_apply_of_mem_Ioo ρ ⟨hx.1, ht_mem.1⟩,
        thresholdAvgDensity_apply_of_mem_Ioo ρ ⟨hx.1, hxq⟩]
      exact avg_Ioc_antitoneOn hρ_anti hρ_int hq_mem
        ⟨hx.1.trans ht_mem.1, ht_mem.2.le⟩ hqt.le
    exact ht_y.trans_le (hq_le.trans (le_ciSup hbdd ⟨q, hq_mem⟩))

/-- Extended-nonnegative countable rational supremum representation of
`hardyLittlewoodEMaxDensity ρ x` on $(0, 1)$. -/
theorem iSup_rat_ofReal_thresholdAvgDensity_eq_hardyLittlewoodEMaxDensity {ρ : ℝ → ℝ}
    (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1)) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (⨆ q : {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1},
      ENNReal.ofReal (thresholdAvgDensity ρ q.1 x)) =
      hardyLittlewoodEMaxDensity ρ x := by
  have hne_rat : Nonempty {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1} :=
    ⟨⟨1, ⟨by norm_num, by norm_num⟩⟩⟩
  have htop_ne :
      (⨆ r : {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1},
        ENNReal.ofReal (thresholdAvgDensity ρ r.1 x)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun r ↦ ENNReal.ofReal_le_ofReal
        (thresholdAvgDensity_le_hardyLittlewoodMaxDensity hρ_anti hρ_int r.2 x))
  refine le_antisymm ?_ ?_
  · refine iSup_le fun q ↦ ENNReal.ofReal_le_ofReal ?_
    exact thresholdAvgDensity_le_hardyLittlewoodMaxDensity hρ_anti hρ_int q.2 x
  · rw [hardyLittlewoodEMaxDensity_apply,
      ← iSup_rat_thresholdAvgDensity_eq_hardyLittlewoodMaxDensity hρ_anti hρ_int hx,
      ENNReal.ofReal_le_iff_le_toReal htop_ne]
    refine ciSup_le fun q ↦ ?_
    rw [← ENNReal.ofReal_le_iff_le_toReal htop_ne]
    exact le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1} ↦
      ENNReal.ofReal (thresholdAvgDensity ρ q.1 x)) q

/-- **Tonelli integral identity for the Hardy–Littlewood maximal density** (`RadonArXiv.tex`
lines 822–828):
$$\int_{(0, 1]} \rho_{\max}(x)\,\mathrm{d}x = \int_{(0, 1]} \rho(s) \ln(s^{-1})\,\mathrm{d}s.$$ -/
theorem lintegral_hardyLittlewoodEMaxDensity_Ioc {ρ : ℝ → ℝ}
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume) :
    ∫⁻ x in Ioc (0 : ℝ) 1, hardyLittlewoodEMaxDensity ρ x =
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ s * Real.log s⁻¹) := by
  let μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioc]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hSm : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦
    ENNReal.ofReal p.1⁻¹ * ENNReal.ofReal (ρ p.2)
  have hF_aem : AEMeasurable F (μ₁.prod μ₁) := by
    refine AEMeasurable.indicator ?_ hSm
    have h1 : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1⁻¹ :=
      ENNReal.measurable_ofReal.comp (measurable_inv.comp measurable_fst)
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (ρ p.2)) (μ₁.prod μ₁) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hρ_int.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact h1.aemeasurable.mul h2
  have hlhs : ∀ x ∈ Ioc (0 : ℝ) 1,
      hardyLittlewoodEMaxDensity ρ x = ∫⁻ s, F (x, s) ∂μ₁ := fun x hx ↦ by
    have hsub : Ioc (0 : ℝ) x ⊆ Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨hs.1, hs.2.trans hx.2⟩
    have hnn_ae : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) x)), 0 ≤ ρ s :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ hρ_nn s (hsub hs))
    rw [hardyLittlewoodEMaxDensity_apply, hardyLittlewoodMaxDensity_apply_of_mem_Ioc ρ hx,
      ENNReal.ofReal_mul (inv_nonneg.mpr hx.1.le),
      ofReal_integral_eq_lintegral_ofReal (hρ_int.mono_set hsub) hnn_ae]
    have hres : volume.restrict (Ioc (0 : ℝ) x) = μ₁.restrict (Iic x) := by
      dsimp only [μ₁]
      rw [Measure.restrict_restrict measurableSet_Iic]
      congr 1
      ext s
      simp only [mem_Ioc, mem_inter_iff, mem_Iic]
      exact ⟨fun h ↦ ⟨h.2, h.1, h.2.trans hx.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
    rw [hres, ← lintegral_indicator measurableSet_Iic, ← lintegral_const_mul']
    swap; · exact ENNReal.ofReal_ne_top
    refine lintegral_congr fun s ↦ ?_
    by_cases hsx : s ≤ x <;> simp [F, S, hsx]
  have hrhs : ∀ s ∈ Ioc (0 : ℝ) 1,
      (∫⁻ x, F (x, s) ∂μ₁) = ENNReal.ofReal (ρ s * Real.log s⁻¹) := fun s hs ↦ by
    have hcongr : (fun x ↦ F (x, s)) =
        fun x ↦ (Ici s).indicator (fun x ↦ ENNReal.ofReal x⁻¹) x * ENNReal.ofReal (ρ s) := by
      ext x
      by_cases hsx : s ≤ x <;> simp [F, S, hsx]
    rw [hcongr, lintegral_mul_const']
    swap; · exact ENNReal.ofReal_ne_top
    have hres : μ₁.restrict (Ici s) = volume.restrict (Icc s 1) := by
      dsimp only [μ₁]
      rw [Measure.restrict_restrict measurableSet_Ici]
      congr 1
      ext x
      simp only [mem_Ioc, mem_inter_iff, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hs.1.trans_le h.1, h.2⟩⟩
    rw [lintegral_indicator measurableSet_Ici, hres]
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc s 1) :=
      continuousOn_id.inv₀ fun x hx ↦ (hs.1.trans_le hx.1).ne'
    have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Icc s 1) volume :=
      hcont_inv.integrableOn_Icc
    have hnn_inv : ∀ᵐ x ∂(volume.restrict (Icc s 1)), 0 ≤ x⁻¹ :=
      (ae_restrict_iff' measurableSet_Icc).mpr
        (ae_of_all _ fun x hx ↦ inv_nonneg.mpr (hs.1.trans_le hx.1).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv]
    have hint_val : (∫ x in Icc s 1, x⁻¹) = Real.log s⁻¹ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
        integral_inv_of_pos hs.1 zero_lt_one, one_div]
    rw [hint_val, mul_comm, ← ENNReal.ofReal_mul (hρ_nn s hs)]
  calc ∫⁻ x in Ioc (0 : ℝ) 1, hardyLittlewoodEMaxDensity ρ x
      = ∫⁻ x, (∫⁻ s, F (x, s) ∂μ₁) ∂μ₁ :=
        setLIntegral_congr_fun measurableSet_Ioc hlhs
    _ = ∫⁻ z, F z ∂(μ₁.prod μ₁) := (lintegral_prod F hF_aem).symm
    _ = ∫⁻ s, (∫⁻ x, F (x, s) ∂μ₁) ∂μ₁ := lintegral_prod_symm F hF_aem
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ s * Real.log s⁻¹) :=
        setLIntegral_congr_fun measurableSet_Ioc hrhs

/-- **Divergence of the maximal density integral** (`RadonArXiv.tex` lines 830–840): if $\rho$ is
nonnegative, antitone, and integrable on $(0, 1]$ and
$\int_{(0, 1]} \rho(s) \ln \rho(s)\,\mathrm{d}s = \infty$, then
$\int_{(0, 1]} \rho_{\max}(x)\,\mathrm{d}x = \infty$. -/
theorem lintegral_hardyLittlewoodEMaxDensity_eq_top {ρ : ℝ → ℝ}
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1))
    (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    (hdiv : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ s * Real.log (ρ s)) = ⊤) :
    ∫⁻ x in Ioc (0 : ℝ) 1, hardyLittlewoodEMaxDensity ρ x = ⊤ := by
  obtain ⟨ε, hε, hle_inv⟩ := exists_pos_le_inv_of_antitoneOn_integrableOn hρ_nn hρ_anti hρ_int
  have hunion : Ioc (0 : ℝ) 1 = Ioc 0 ε ∪ Ioc ε 1 :=
    (Ioc_union_Ioc_eq_Ioc hε.1.le hε.2).symm
  have hsplit : (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ s * Real.log (ρ s))) =
      (∫⁻ s in Ioc 0 ε, ENNReal.ofReal (ρ s * Real.log (ρ s))) +
        ∫⁻ s in Ioc ε 1, ENNReal.ofReal (ρ s * Real.log (ρ s)) := by
    rw [hunion, lintegral_union measurableSet_Ioc (ioc_disjoint_ioc_same _ _ _)]
  have htail_lt : (∫⁻ s in Ioc ε 1, ENNReal.ofReal (ρ s * Real.log (ρ s))) < ⊤ := by
    let C : ℝ := max 0 (ρ ε * Real.log (ρ ε))
    have hbound : ∀ s ∈ Ioc ε 1, ENNReal.ofReal (ρ s * Real.log (ρ s)) ≤ ENNReal.ofReal C := by
      intro s hs
      refine ENNReal.ofReal_le_ofReal ?_
      have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hε.1.trans hs.1, hs.2⟩
      have hs_le : ρ s ≤ ρ ε := hρ_anti hε hs1 hs.1.le
      rcases le_or_gt (ρ s) 1 with h1 | h1
      · have hlog : Real.log (ρ s) ≤ 0 := Real.log_nonpos (hρ_nn s hs1) h1
        exact (mul_nonpos_of_nonneg_of_nonpos (hρ_nn s hs1) hlog).trans (le_max_left _ _)
      · have hlog : Real.log (ρ s) ≤ Real.log (ρ ε) := Real.log_le_log (by linarith) hs_le
        have hmul : ρ s * Real.log (ρ s) ≤ ρ ε * Real.log (ρ ε) :=
          mul_le_mul hs_le hlog (Real.log_nonneg h1.le) (hρ_nn ε hε)
        exact hmul.trans (le_max_right _ _)
    calc ∫⁻ s in Ioc ε 1, ENNReal.ofReal (ρ s * Real.log (ρ s))
        ≤ ∫⁻ _ in Ioc ε 1, ENNReal.ofReal C :=
          setLIntegral_mono' measurableSet_Ioc hbound
      _ = ENNReal.ofReal C * volume (Ioc ε 1) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioc])
  have hhead_top : (∫⁻ s in Ioc 0 ε, ENNReal.ofReal (ρ s * Real.log (ρ s))) = ⊤ := by
    by_contra hne
    have hsum_lt : (∫⁻ s in Ioc 0 ε, ENNReal.ofReal (ρ s * Real.log (ρ s))) +
        (∫⁻ s in Ioc ε 1, ENNReal.ofReal (ρ s * Real.log (ρ s))) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, htail_lt⟩
    rw [← hsplit, hdiv] at hsum_lt
    exact lt_irrefl ⊤ hsum_lt
  have hmono_head : (∫⁻ s in Ioc 0 ε, ENNReal.ofReal (ρ s * Real.log (ρ s))) ≤
      ∫⁻ s in Ioc 0 ε, ENNReal.ofReal (ρ s * Real.log s⁻¹) := by
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
    have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hε.2⟩
    rcases eq_or_lt_of_le (hρ_nn s hs1) with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hle_inv s hs)) hpos.le
  rw [lintegral_hardyLittlewoodEMaxDensity_Ioc hρ_nn hρ_int]
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∫⁻ s in Ioc 0 ε, ENNReal.ofReal (ρ s * Real.log (ρ s)) := hhead_top.symm
    _ ≤ ∫⁻ s in Ioc 0 ε, ENNReal.ofReal (ρ s * Real.log s⁻¹) := hmono_head
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ s * Real.log s⁻¹) :=
        lintegral_mono_set (fun s hs ↦ ⟨hs.1, hs.2.trans hε.2⟩)

/-- Monotonicity of `runningMax X 0 N ω` in `N`. -/
theorem monotone_runningMax_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    Monotone (fun N ↦ runningMax X 0 N ω) := by
  intro m n hmn
  dsimp only
  rw [runningMax_apply_of_le X (Nat.zero_le m), Finset.sup'_le_iff]
  intro j hj
  exact le_runningMax X (Nat.zero_le j) ((Finset.mem_Icc.mp hj).2.trans hmn) ω

/-- **Countable sequence selection** (`RadonArXiv.tex` lines 842–843): there exists a sequence
$t : \mathbb{N} \to (0, 1]$ such that
$\int_{(0, 1]} \sup_{n \in \mathbb{N}} \rho_{t_n}(x)\,\mathrm{d}x = \infty$. -/
theorem exists_seq_lintegral_iSup_thresholdAvgDensity_eq_top {ρ : ℝ → ℝ}
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hρ_anti : AntitoneOn ρ (Ioc (0 : ℝ) 1))
    (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    (hdiv : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρ s * Real.log (ρ s)) = ⊤) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ioc (0 : ℝ) 1) ∧
      ∫⁻ x in Ioc (0 : ℝ) 1, ⨆ n, ENNReal.ofReal (thresholdAvgDensity ρ (t n) x) = ⊤ := by
  have hne : Nonempty {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1} :=
    ⟨⟨1, ⟨by norm_num, by norm_num⟩⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1}
  refine ⟨fun n ↦ (e n).1, fun n ↦ (e n).2, ?_⟩
  have hae : (fun x ↦ ⨆ n, ENNReal.ofReal (thresholdAvgDensity ρ (e n).1 x)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) 1)] hardyLittlewoodEMaxDensity ρ := by
    have hdiff : volume (Ioc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 := by
      have hsub : Ioc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 ⊆ {(1 : ℝ)} := fun x hx ↦ by
        rcases hx with ⟨hx1, hx2⟩
        simp only [mem_Ioc, mem_Ioo, not_and, not_lt] at hx1 hx2
        exact mem_singleton_iff.mpr (le_antisymm hx1.2 (hx2 hx1.1))
      exact measure_mono_null hsub (measure_singleton 1)
    have hae_ioo : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
      have heq : {x | ¬ (x ∈ Ioc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1)} =
          Ioc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_ofPred_eq, not_imp, Set.mem_sdiff]
      rw [heq]; exact hdiff
    filter_upwards [hae_ioo] with x hx
    rw [he.iSup_comp (fun q : {q : ℚ // (q : ℝ) ∈ Ioc (0 : ℝ) 1} ↦
        ENNReal.ofReal (thresholdAvgDensity ρ q.1 x)),
      iSup_rat_ofReal_thresholdAvgDensity_eq_hardyLittlewoodEMaxDensity hρ_anti hρ_int hx]
  rw [lintegral_congr_ae hae,
    lintegral_hardyLittlewoodEMaxDensity_eq_top hρ_nn hρ_anti hρ_int hdiv]

/-- **Monotone convergence to $+\infty$ of finite running maxima** (`RadonArXiv.tex` lines
845–848): for any sequence $t : \mathbb{N} \to (0, 1]$ whose countable supremum has infinite
integral on $(0, 1]$,
$$\int_{(0, 1]} \max_{0 \le n \le N} \rho_{t_n}(x)\,\mathrm{d}x \to +\infty
  \quad (N \to \infty).$$ -/
theorem tendsto_integral_sup_thresholdAvgDensity_atTop {ρ : ℝ → ℝ}
    (hρ_nn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ ρ x) (hρ_int : IntegrableOn ρ (Ioc (0 : ℝ) 1) volume)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1)
    (hsup : ∫⁻ x in Ioc (0 : ℝ) 1, ⨆ n, ENNReal.ofReal (thresholdAvgDensity ρ (t n) x) = ⊤) :
    Tendsto
      (fun N ↦ ∫ x in Ioc (0 : ℝ) 1,
        runningMax (fun n y ↦ thresholdAvgDensity ρ (t n) y) 0 N x)
      atTop atTop := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ thresholdAvgDensity ρ (t n) y
  let M : ℕ → ℝ → ℝ := fun N y ↦ runningMax g 0 N y
  have hg_int : ∀ n, IntegrableOn (g n) (Ioc (0 : ℝ) 1) volume := fun n ↦ by
    have heq : (g n) = (Ioo (0 : ℝ) (t n)).indicator
          (fun _ ↦ (t n)⁻¹ * ∫ s in Ioc (0 : ℝ) (t n), ρ s) +
        (Icc (t n) 1).indicator ρ := by
      ext y
      dsimp only [g]
      rw [thresholdAvgDensity_def, Pi.add_apply]
      by_cases hy1 : y ∈ Ioo (0 : ℝ) (t n)
      · have hy2 : y ∉ Icc (t n) 1 := fun h ↦ not_lt.mpr h.1 hy1.2
        simp [hy1, hy2]
      · by_cases hy2 : y ∈ Icc (t n) 1 <;> simp [hy1, hy2]
    rw [heq]
    exact ((integrableOn_const (by simp)).indicator measurableSet_Ioo).add
      (hρ_int.indicator measurableSet_Icc)
  have hM_int : ∀ N, IntegrableOn (M N) (Ioc (0 : ℝ) 1) volume := by
    intro N
    induction N with
    | zero =>
      have h0 : M 0 = g 0 := funext fun y ↦ by simp [M]
      rw [h0]; exact hg_int 0
    | succ N ih =>
      have hsucc : M (N + 1) = fun y ↦ max (M N y) (g (N + 1) y) := by
        ext y
        dsimp only [M]
        refine le_antisymm ?_ ?_
        · rw [runningMax_apply_of_le g (Nat.zero_le (N + 1)), Finset.sup'_le_iff]
          intro j hj
          rcases Nat.of_le_succ (Finset.mem_Icc.mp hj).2 with hjN | rfl
          · exact (le_runningMax g (Nat.zero_le j) hjN y).trans (le_max_left _ _)
          · exact le_max_right _ _
        · refine max_le ?_ (le_runningMax g (Nat.zero_le _) le_rfl y)
          exact monotone_runningMax_zero g y (Nat.le_succ N)
      rw [hsucc]
      exact ih.sup (hg_int (N + 1))
  have hM_nn : ∀ N y, 0 ≤ M N y := fun N y ↦
    (thresholdAvgDensity_nonneg hρ_nn (ht 0) y).trans
      (le_runningMax g (Nat.zero_le 0) (Nat.zero_le N) y)
  have hM_aem : ∀ N, AEMeasurable (fun y ↦ ENNReal.ofReal (M N y))
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun N ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hM_int N).aemeasurable
  have hM_mono : ∀ y, Monotone (fun N ↦ ENNReal.ofReal (M N y)) := fun y m n hmn ↦
    ENNReal.ofReal_le_ofReal (monotone_runningMax_zero g y hmn)
  have hiSup_eq : ∀ y, (⨆ N, ENNReal.ofReal (M N y)) = ⨆ n, ENNReal.ofReal (g n y) := fun y ↦ by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun N ↦ ?_
      dsimp only [M]
      rw [runningMax_apply_of_le g (Nat.zero_le N)]
      obtain ⟨j, _, hj_eq⟩ :=
        Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun j ↦ g j y)
      rw [hj_eq]
      exact le_iSup (fun n ↦ ENNReal.ofReal (g n y)) j
    · refine iSup_le fun n ↦ ?_
      exact (ENNReal.ofReal_le_ofReal (le_runningMax g (Nat.zero_le n) le_rfl y)).trans
        (le_iSup (fun N ↦ ENNReal.ofReal (M N y)) n)
  have hlint_iSup : (⨆ N, ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (M N y)) = ⊤ := by
    rw [← lintegral_iSup' hM_aem (ae_of_all _ hM_mono)]
    simpa only [hiSup_eq] using hsup
  rw [tendsto_atTop]
  intro B
  let C : ℝ := max B 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_lt : ENNReal.ofReal C < ⨆ N, ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (M N y) := by
    rw [hlint_iSup]; exact ENNReal.ofReal_lt_top
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hC_lt
  rw [← ofReal_integral_eq_lintegral_ofReal (hM_int N) (ae_of_all _ (hM_nn N)),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC_pos.le] at hN
  rw [eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hint_mono : ∫ y in Ioc (0 : ℝ) 1, M N y ≤ ∫ y in Ioc (0 : ℝ) 1, M n y :=
    setIntegral_mono_on (hM_int N) (hM_int n) measurableSet_Ioc fun y _ ↦
      monotone_runningMax_zero g y hn
  linarith [le_max_left B 1]

end HardyLittlewoodMaximal

/-! ### 3. Theorem 22: Finite Divergence as a Necessary Condition -/

section NecessaryCondition

/-- A sub-$\sigma$-algebra `m ≤ m₀` is finite when it has finitely many measurable sets. -/
@[expose] def IsFiniteSubalgebra {α : Type*} (m : MeasurableSpace α) (m₀ : MeasurableSpace α) :
    Prop :=
  m ≤ m₀ ∧ Finite {s : Set α // @MeasurableSet α m s}

/-- Definitional unfolding of `IsFiniteSubalgebra`. -/
theorem isFiniteSubalgebra_def {α : Type*} (m m₀ : MeasurableSpace α) :
    IsFiniteSubalgebra m m₀ ↔ m ≤ m₀ ∧ Finite {s : Set α // @MeasurableSet α m s} :=
  Iff.rfl

@[instance_reducible]
private def twoAtomMeasurableSpace {α : Type*} (A : Set α) : MeasurableSpace α where
  MeasurableSet' s := s ∈ ({∅, Set.univ, A, Aᶜ} : Set (Set α))
  measurableSet_empty := by simp
  measurableSet_compl s hs := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  measurableSet_iUnion f hf := by
    simp only [mem_insert_iff, mem_singleton_iff] at hf ⊢
    by_cases hu : ∃ n, f n = Set.univ
    · obtain ⟨n, hn⟩ := hu
      right; left
      exact eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨n, hn ▸ trivial⟩
    by_cases hA : ∃ n, f n = A
    · by_cases hAc : ∃ m, f m = Aᶜ
      · obtain ⟨n, hn⟩ := hA; obtain ⟨m, hm⟩ := hAc
        right; left
        refine eq_univ_of_forall fun x ↦ ?_
        by_cases hx : x ∈ A
        · exact mem_iUnion.mpr ⟨n, hn ▸ hx⟩
        · exact mem_iUnion.mpr ⟨m, hm ▸ hx⟩
      · obtain ⟨n, hn⟩ := hA
        right; right; left
        refine Subset.antisymm (iUnion_subset fun k ↦ ?_) (hn ▸ subset_iUnion f n)
        rcases hf k with hk | hk | hk | hk
        · simp [hk]
        · exact (hu ⟨k, hk⟩).elim
        · simp [hk]
        · exact (hAc ⟨k, hk⟩).elim
    · by_cases hAc : ∃ m, f m = Aᶜ
      · obtain ⟨m, hm⟩ := hAc
        right; right; right
        refine Subset.antisymm (iUnion_subset fun k ↦ ?_) (hm ▸ subset_iUnion f m)
        rcases hf k with hk | hk | hk | hk
        · simp [hk]
        · exact (hu ⟨k, hk⟩).elim
        · exact (hA ⟨k, hk⟩).elim
        · simp [hk]
      · left
        refine eq_empty_of_forall_notMem fun x hx ↦ ?_
        obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
        rcases hf k with hk | hk | hk | hk
        · simp [hk] at hxk
        · exact hu ⟨k, hk⟩
        · exact hA ⟨k, hk⟩
        · exact hAc ⟨k, hk⟩

private lemma generateFrom_singleton_eq_twoAtom {α : Type*} (A : Set α) :
    MeasurableSpace.generateFrom {A} = twoAtomMeasurableSpace A := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rw [mem_singleton_iff] at hs
    change s ∈ ({∅, Set.univ, A, Aᶜ} : Set (Set α))
    simp [hs]
  · intro s hs
    change s ∈ ({∅, Set.univ, A, Aᶜ} : Set (Set α)) at hs
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    have hAm : @MeasurableSet α (MeasurableSpace.generateFrom {A}) A :=
      MeasurableSpace.measurableSet_generateFrom (mem_singleton A)
    rcases hs with rfl | rfl | rfl | rfl
    · exact @MeasurableSet.empty α (MeasurableSpace.generateFrom {A})
    · exact @MeasurableSet.univ α (MeasurableSpace.generateFrom {A})
    · exact hAm
    · exact hAm.compl

/-- The measurable sets of `MeasurableSpace.generateFrom {A}` are precisely
`∅`, `Set.univ`, `A`, and `Aᶜ`. -/
theorem measurableSet_generateFrom_singleton_iff {α : Type*} (A s : Set α) :
    @MeasurableSet α (MeasurableSpace.generateFrom {A}) s ↔
      s = ∅ ∨ s = Set.univ ∨ s = A ∨ s = Aᶜ := by
  rw [generateFrom_singleton_eq_twoAtom]
  change s ∈ ({∅, Set.univ, A, Aᶜ} : Set (Set α)) ↔ _
  simp

/-- The sub-$\sigma$-algebra `MeasurableSpace.generateFrom {A}` generated by an `m₀`-measurable
set `A` is a finite sub-$\sigma$-algebra of `m₀`. -/
theorem isFiniteSubalgebra_generateFrom_singleton {α : Type*} {m₀ : MeasurableSpace α}
    {A : Set α} (hA : @MeasurableSet α m₀ A) :
    IsFiniteSubalgebra (MeasurableSpace.generateFrom {A}) m₀ := by
  classical
  refine ⟨MeasurableSpace.generateFrom_le (by simpa using hA), ?_⟩
  let S : Finset (Set α) := {∅, Set.univ, A, Aᶜ}
  refine Finite.of_injective (f := fun s : {s : Set α //
      @MeasurableSet α (MeasurableSpace.generateFrom {A}) s} ↦ (⟨s.1, by
        have hs := (measurableSet_generateFrom_singleton_iff A s.1).mp s.2
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        exact hs⟩ : S)) fun s₁ s₂ h ↦ Subtype.ext (congrArg (Subtype.val : S → Set α) h)

private lemma trimDensity_generateFrom_singleton_ae_eq_of_trim_ac {α : Type*}
    {m₀ : MeasurableSpace α} {A : Set α} (hA : @MeasurableSet α m₀ A)
    {μ ν : @Measure α m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hνA : ν A = 0 → μ A = 0) (hνAc : ν Aᶜ = 0 → μ Aᶜ = 0) :
    trimDensity (isFiniteSubalgebra_generateFrom_singleton hA).1 μ ν =ᵐ[ν]
      A.indicator (fun _ ↦ μ.real A / ν.real A) +
        Aᶜ.indicator (fun _ ↦ μ.real Aᶜ / ν.real Aᶜ) := by
  let m := MeasurableSpace.generateFrom {A}
  have hm : m ≤ m₀ := (isFiniteSubalgebra_generateFrom_singleton hA).1
  have hAm : MeasurableSet[m] A :=
    MeasurableSpace.measurableSet_generateFrom (mem_singleton A)
  have _ : @IsFiniteMeasure α m (μ.trim hm) := isFiniteMeasure_trim hm
  have _ : @IsFiniteMeasure α m (ν.trim hm) := isFiniteMeasure_trim hm
  have htrim_ac : μ.trim hm ≪ ν.trim hm := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
    rw [trim_measurableSet_eq hm hs] at hνs ⊢
    rcases (measurableSet_generateFrom_singleton_iff A s).mp hs with rfl | rfl | rfl | rfl
    · simp
    · rw [← union_compl_self A, measure_union disjoint_compl_right hA.compl] at hνs ⊢
      simp only [add_eq_zero] at hνs ⊢
      exact ⟨hνA hνs.1, hνAc hνs.2⟩
    · exact hνA hνs
    · exact hνAc hνs
  let g : α → ℝ :=
    A.indicator (fun _ ↦ μ.real A / ν.real A) + Aᶜ.indicator (fun _ ↦ μ.real Aᶜ / ν.real Aᶜ)
  have hg_meas : @Measurable α ℝ m _ g :=
    (measurable_const.indicator hAm).add (measurable_const.indicator hAm.compl)
  have hg_int : Integrable g (ν.trim hm) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable
      (max |μ.real A / ν.real A| |μ.real Aᶜ / ν.real Aᶜ|) (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]
    by_cases hx : x ∈ A
    · simp [hx, Real.norm_eq_abs, abs_div]
    · simp [hx, Real.norm_eq_abs, abs_div]
  have hset_g : ∀ s, MeasurableSet[m] s → ∫ x in s, g x ∂(ν.trim hm) = μ.real s := by
    have hA_int : ∫ x in A, g x ∂(ν.trim hm) = μ.real A := by
      have hcongr : ∫ x in A, g x ∂(ν.trim hm) =
          ∫ _ in A, (μ.real A / ν.real A) ∂(ν.trim hm) :=
        setIntegral_congr_fun hAm fun x hx ↦ by simp [g, hx]
      rw [hcongr, setIntegral_const, Measure.real, trim_measurableSet_eq hm hAm, smul_eq_mul]
      by_cases hνA0 : ν A = 0
      · have hμA : μ A = 0 := hνA hνA0
        simp [Measure.real, hνA0, hμA]
      · have hνAr : ν.real A ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨hνA0, measure_ne_top ν A⟩
        simp only [Measure.real] at hνAr ⊢
        rw [mul_comm]
        exact div_mul_cancel₀ _ hνAr
    have hAc_int : ∫ x in Aᶜ, g x ∂(ν.trim hm) = μ.real Aᶜ := by
      have hcongr : ∫ x in Aᶜ, g x ∂(ν.trim hm) =
          ∫ _ in Aᶜ, (μ.real Aᶜ / ν.real Aᶜ) ∂(ν.trim hm) :=
        setIntegral_congr_fun hAm.compl fun x hx ↦ by
          dsimp only [g]
          rw [Pi.add_apply, indicator_of_notMem hx, indicator_of_mem hx, zero_add]
      rw [hcongr, setIntegral_const, Measure.real, trim_measurableSet_eq hm hAm.compl, smul_eq_mul]
      by_cases hνAc0 : ν Aᶜ = 0
      · have hμAc : μ Aᶜ = 0 := hνAc hνAc0
        simp [Measure.real, hνAc0, hμAc]
      · have hνAcr : ν.real Aᶜ ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨hνAc0, measure_ne_top ν Aᶜ⟩
        simp only [Measure.real] at hνAcr ⊢
        rw [mul_comm]
        exact div_mul_cancel₀ _ hνAcr
    intro s hs
    rcases (measurableSet_generateFrom_singleton_iff A s).mp hs with rfl | rfl | rfl | rfl
    · simp
    · rw [← union_compl_self A,
        setIntegral_union disjoint_compl_right hAm.compl
          hg_int.integrableOn hg_int.integrableOn,
        hA_int, hAc_int, measureReal_union disjoint_compl_right hA.compl]
    · exact hA_int
    · exact hAc_int
  have hae_trim : trimDensity hm μ ν =ᵐ[ν.trim hm] g := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (m := m) (m0 := m) (μ := ν.trim hm)
      le_rfl (fun _ _ _ ↦ (integrable_trimDensity_trim hm μ ν).integrableOn)
      (fun _ _ _ ↦ hg_int.integrableOn)
      (fun s hs _ ↦ ?_)
      (stronglyMeasurable_trimDensity_trim hm μ ν).aestronglyMeasurable
      hg_meas.aestronglyMeasurable
    rw [← setIntegral_trim hm (stronglyMeasurable_trimDensity_trim hm μ ν) hs,
      setIntegral_trimDensity hm htrim_ac hs, hset_g s hs]
  exact ae_of_ae_trim hm hae_trim

/-- Exact evaluation of `trimDensity` on the two-atom sub-$\sigma$-algebra
`MeasurableSpace.generateFrom {A}`: almost everywhere under `ν`, it equals
`μ.real A / ν.real A` on `A` and `μ.real Aᶜ / ν.real Aᶜ` on `Aᶜ`. -/
theorem trimDensity_generateFrom_singleton_ae_eq {α : Type*} {m₀ : MeasurableSpace α}
    {A : Set α} (hA : @MeasurableSet α m₀ A)
    {μ ν : @Measure α m₀} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    trimDensity (isFiniteSubalgebra_generateFrom_singleton hA).1 μ ν =ᵐ[ν]
      A.indicator (fun _ ↦ μ.real A / ν.real A) +
        Aᶜ.indicator (fun _ ↦ μ.real Aᶜ / ν.real Aᶜ) :=
  trimDensity_generateFrom_singleton_ae_eq_of_trim_ac hA (fun h ↦ hμν h) (fun h ↦ hμν h)

private lemma map_one_sub_volume_Ioo :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun s : ℝ ↦ 1 - s) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hunif : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hmeas : Measurable (fun s : ℝ ↦ 1 - s) := measurable_const.sub measurable_id
  have _ : IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun s : ℝ ↦ 1 - s)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hunif
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (hmeas measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  have hpre : (fun s : ℝ ↦ 1 - s) ⁻¹' Iic y ∩ Ioo (0 : ℝ) 1 = Ici (1 - y) ∩ Ioo (0 : ℝ) 1 := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ici]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [hpre]
  rcases le_or_gt y 0 with hy0 | hy0
  · have hs1 : Ici (1 - y) ∩ Ioo (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun s hs ↦ by
        simp only [mem_inter_iff, mem_Ici, mem_Ioo] at hs
        linarith [hs.1, hs.2.2, hy0]
    have hs2 : Iic y ∩ Ioo (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun s hs ↦ by
        simp only [mem_inter_iff, mem_Iic, mem_Ioo] at hs
        linarith [hs.1, hs.2.1, hy0]
    simp [hs1, hs2]
  rcases le_or_gt 1 y with hy1 | hy1
  · have hs1 : Ici (1 - y) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
      inter_eq_right.mpr fun s hs ↦ by
        simp only [mem_Ioo] at hs
        simp only [mem_Ici]
        linarith [hs.1, hy1]
    have hs2 : Iic y ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
      inter_eq_right.mpr fun s hs ↦ hs.2.le.trans hy1
    simp [hs1, hs2]
  · have hs1 : Ici (1 - y) ∩ Ioo (0 : ℝ) 1 = Ico (1 - y) 1 := by
      ext s
      simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith [h.1], h.2⟩⟩
    have hs2 : Iic y ∩ Ioo (0 : ℝ) 1 = Ioc 0 y := by
      ext s
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt hy1⟩⟩
    rw [hs1, hs2, Real.volume_Ico, Real.volume_Ioc, sub_zero]
    congr 1; ring

private lemma integrable_runningMax_trimDensity {α : Type*} {m₀ : MeasurableSpace α}
    (μ ν : @Measure α m₀) [IsFiniteMeasure μ] (F : ℕ → MeasurableSpace α)
    (hF : ∀ i, IsFiniteSubalgebra (F i) m₀) (N : ℕ) :
    Integrable (runningMax (fun i y ↦ trimDensity (hF i).1 μ ν y) 0 N) ν := by
  let ρ : ℕ → α → ℝ := fun i x ↦ trimDensity (hF i).1 μ ν x
  induction N with
  | zero =>
    have h0 : runningMax ρ 0 0 = ρ 0 := funext fun _ ↦ by simp
    rw [h0]; exact integrable_trimDensity (hF 0).1 μ ν
  | succ N ih =>
    have hsucc : runningMax ρ 0 (N + 1) =
        fun x ↦ max (runningMax ρ 0 N x) (ρ (N + 1) x) :=
      funext fun x ↦ runningMax_succ ρ (Nat.zero_le N) x
    rw [hsucc]
    exact ih.sup (integrable_trimDensity (hF (N + 1)).1 μ ν)

private lemma exists_finiteSubalgebra_seq_of_klDiv_eq_top_of_ac {α : Type*}
    {m₀ : MeasurableSpace α} (μ ν : @Measure α m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsAtomless ν] (hμν : μ ≪ ν) (hkl : klDiv μ ν = ⊤) :
    ∃ (F : ℕ → MeasurableSpace α) (hF : ∀ i, IsFiniteSubalgebra (F i) m₀),
      (∫⁻ x, ⨆ i, ENNReal.ofReal (trimDensity (hF i).1 μ ν x) ∂ν = ⊤) ∧
      Tendsto (fun N ↦ ∫ x, runningMax (fun i y ↦ trimDensity (hF i).1 μ ν y) 0 N x ∂ν)
        atTop atTop := by
  have hν_ne : ν ≠ 0 := by
    rintro rfl
    have hμ0 : μ = 0 := Measure.absolutelyContinuous_zero_iff.mp hμν
    subst hμ0
    simp at hkl
  have hν_univ_pos : 0 < ν Set.univ := Measure.measure_univ_pos.mpr hν_ne
  have hν_univ_top : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  let c : ℝ := ν.real Set.univ
  have hc_pos : 0 < c := ENNReal.toReal_pos hν_univ_pos.ne' hν_univ_top
  let P : @Measure α m₀ := (ν Set.univ)⁻¹ • ν
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by simp [P, smul_apply, ENNReal.inv_mul_cancel hν_univ_pos.ne' hν_univ_top]⟩
  have hP_atom : IsAtomless P :=
    IsAtomless.smul (ENNReal.inv_ne_top.mpr hν_univ_pos.ne')
  have hν_eq : ν = ENNReal.ofReal c • P := by
    dsimp only [P, c, Measure.real]
    rw [ENNReal.ofReal_toReal hν_univ_top, smul_smul,
      ENNReal.mul_inv_cancel hν_univ_pos.ne' hν_univ_top, one_smul]
  let f : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hf_meas : @Measurable α ℝ m₀ _ f := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hf_int_ν : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have hf_int_P : Integrable f P :=
    hf_int_ν.smul_measure (ENNReal.inv_ne_top.mpr hν_univ_pos.ne')
  obtain ⟨U, hUm, hUmem, hUmap, hq_ae⟩ := IsAtomless.exists_uniform_quantile_ae_eq P hf_meas
  let U' : α → ℝ := fun x ↦ 1 - U x
  have hU'm : @Measurable α ℝ m₀ _ U' := measurable_const.sub hUm
  have hU'mem : ∀ x, U' x ∈ Ioo (0 : ℝ) 1 := fun x ↦
    ⟨sub_pos.mpr (hUmem x).2, sub_lt_self 1 (hUmem x).1⟩
  have hU'map : P.map U' = volume.restrict (Ioo (0 : ℝ) 1) := by
    have hsubm : Measurable (fun s : ℝ ↦ 1 - s) := measurable_const.sub measurable_id
    have hcomp : U' = (fun s : ℝ ↦ 1 - s) ∘ U := rfl
    rw [hcomp, ← Measure.map_map hsubm hUm, hUmap, map_one_sub_volume_Ioo]
  let ρDec : ℝ → ℝ := fun s ↦
    if s ∈ Ioc (0 : ℝ) 1 then max 0 ((P.map f).quantile (1 - s)) else 0
  have hρDec_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ ρDec s := fun s hs ↦ by
    dsimp only [ρDec]
    rw [ite_eq_left hs]
    exact le_max_left _ _
  have hρDec_anti : AntitoneOn ρDec (Ioc (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ h12
    simp only [ρDec, hs₁, hs₂, ↓reduceIte]
    rcases eq_or_lt_of_le hs₂.2 with rfl | hs2_lt
    · simp only [sub_self, Measure.quantile_of_nonpos _ le_rfl, max_self]
      exact le_max_left 0 _
    · refine max_le_max_left 0 ?_
      exact Measure.monotoneOn_quantile (P.map f)
        ⟨sub_pos.mpr hs2_lt, sub_lt_self 1 hs₂.1⟩
        ⟨sub_pos.mpr (h12.trans_lt hs2_lt), sub_lt_self 1 hs₁.1⟩
        (sub_le_sub_left h12 1)
  have hρDec_meas : Measurable ρDec := by
    refine measurable_of_Iic fun t ↦ ?_
    have hS_ord : ((ρDec ⁻¹' Iic t) ∩ Ioc (0 : ℝ) 1).OrdConnected := by
      refine ⟨fun x hx y hy z hz ↦ ?_⟩
      have hz_mem : z ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx.2.1 hz.1, le_trans hz.2 hy.2.2⟩
      exact ⟨le_trans (hρDec_anti hx.2 hz_mem hz.1) hx.1, hz_mem⟩
    have hpre : ρDec ⁻¹' Iic t =
        if (0 : ℝ) ≤ t then ((ρDec ⁻¹' Iic t) ∩ Ioc (0 : ℝ) 1) ∪ (Ioc (0 : ℝ) 1)ᶜ
        else (ρDec ⁻¹' Iic t) ∩ Ioc (0 : ℝ) 1 := by
      ext s
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · by_cases ht : (0 : ℝ) ≤ t <;> simp [ht, hs]
      · have h0 : ρDec s = 0 := ite_eq_right hs
        by_cases ht : (0 : ℝ) ≤ t <;> simp [ht, hs, h0]
    rw [hpre]
    split_ifs
    · exact hS_ord.measurableSet.union measurableSet_Ioc.compl
    · exact hS_ord.measurableSet
  have hU'map_Ioc : P.map U' = volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [hU'map, MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  have hcomp_ae_P : (fun x ↦ ρDec (U' x)) =ᵐ[P] f := by
    filter_upwards [hq_ae] with x hx
    have hmem : U' x ∈ Ioc (0 : ℝ) 1 := ⟨(hU'mem x).1, (hU'mem x).2.le⟩
    have hsub : 1 - U' x = U x := by dsimp only [U']; ring
    simp only [ρDec, hmem, ↓reduceIte, hsub, hx]
    exact max_eq_right (hf_nn x)
  have hcomp_ae_ν : (fun x ↦ ρDec (U' x)) =ᵐ[ν] f := by
    rw [Filter.EventuallyEq, ae_iff] at hcomp_ae_P ⊢
    simp only [P, smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero, hν_univ_top,
      false_or] at hcomp_ae_P
    exact hcomp_ae_P
  have hρDec_int : IntegrableOn ρDec (Ioc (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← hU'map_Ioc, integrable_map_measure hρDec_meas.aestronglyMeasurable
      hU'm.aemeasurable]
    exact hf_int_P.congr hcomp_ae_P.symm
  have hρDec_div : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρDec s * Real.log (ρDec s)) = ⊤ := by
    have hkl_lint : ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂ν = ⊤ := by
      rw [← klDiv_eq_lintegral_klFun_of_ac hμν, hkl]
    have hkl_P : ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂P = ⊤ := by
      dsimp only [P]
      rw [lintegral_smul_measure, hkl_lint, smul_eq_mul,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hν_univ_top)]
    have hkl_ρDec : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (klFun (ρDec s)) = ⊤ := by
      have hmeas_kl : Measurable fun s ↦ ENNReal.ofReal (klFun (ρDec s)) :=
        ENNReal.measurable_ofReal.comp (measurable_klFun.comp hρDec_meas)
      rw [← hU'map_Ioc, lintegral_map hmeas_kl hU'm]
      have hcongr : (fun x ↦ ENNReal.ofReal (klFun (ρDec (U' x)))) =ᵐ[P]
          fun x ↦ ENNReal.ofReal (klFun (f x)) :=
        hcomp_ae_P.mono fun x hx ↦ by simp [hx]
      rw [lintegral_congr_ae hcongr, hkl_P]
    have hle_kl : ∀ s ∈ Ioc (0 : ℝ) 1,
        ENNReal.ofReal (klFun (ρDec s)) ≤ ENNReal.ofReal (ρDec s * Real.log (ρDec s)) + 1 := by
      intro s hs
      have h1 : klFun (ρDec s) ≤ ρDec s * Real.log (ρDec s) + 1 := by
        rw [klFun_apply]; linarith [hρDec_nn s hs]
      exact (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans (by simp))
    have htop_le : (⊤ : ℝ≥0∞) ≤
        (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρDec s * Real.log (ρDec s))) + 1 := by
      calc (⊤ : ℝ≥0∞) = ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (klFun (ρDec s)) := hkl_ρDec.symm
        _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, (ENNReal.ofReal (ρDec s * Real.log (ρDec s)) + 1) :=
            setLIntegral_mono' measurableSet_Ioc hle_kl
        _ = (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρDec s * Real.log (ρDec s))) + 1 := by
            rw [lintegral_add_right _ measurable_const]; simp [Real.volume_Ioc]
    by_contra hne
    have hsum_lt :
        (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ρDec s * Real.log (ρDec s))) + 1 < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENNReal.one_lt_top⟩
    exact not_lt_of_ge htop_le hsum_lt
  obtain ⟨t, ht_mem, ht_sup⟩ :=
    exists_seq_lintegral_iSup_thresholdAvgDensity_eq_top hρDec_nn hρDec_anti hρDec_int hρDec_div
  let A : ℕ → Set α := fun i ↦ U' ⁻¹' Ioc (0 : ℝ) (t i)
  have hAm : ∀ i, @MeasurableSet α m₀ (A i) := fun i ↦ hU'm measurableSet_Ioc
  let F : ℕ → MeasurableSpace α := fun i ↦ MeasurableSpace.generateFrom {A i}
  have hF : ∀ i, IsFiniteSubalgebra (F i) m₀ := fun i ↦
    isFiniteSubalgebra_generateFrom_singleton (hAm i)
  let ρ : ℕ → α → ℝ := fun i x ↦ trimDensity (hF i).1 μ ν x
  have hdom_all : ∀ᵐ x ∂ν, ∀ i : ℕ,
      thresholdAvgDensity ρDec (t i) (U' x) ≤ ρ i x + ρDec (U' x) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [trimDensity_generateFrom_singleton_ae_eq (hAm i) hμν] with x hx
    dsimp only [ρ]
    rw [hx, Pi.add_apply]
    have hP_Ai : P.real (A i) = t i := by
      dsimp only [Measure.real, A]
      rw [← Measure.map_apply hU'm measurableSet_Ioc, hU'map,
        Measure.restrict_apply measurableSet_Ioc]
      have hvol : volume (Ioc (0 : ℝ) (t i) ∩ Ioo (0 : ℝ) 1) = ENNReal.ofReal (t i) := by
        refine le_antisymm ?_ ?_
        · calc volume (Ioc (0 : ℝ) (t i) ∩ Ioo (0 : ℝ) 1)
              ≤ volume (Ioc (0 : ℝ) (t i)) := measure_mono inter_subset_left
            _ = ENNReal.ofReal (t i) := by simp
        · have hsub1 : Ioc (0 : ℝ) (t i) \ {(1 : ℝ)} ⊆ Ioc (0 : ℝ) (t i) ∩ Ioo (0 : ℝ) 1 := by
            intro s hs
            rcases hs with ⟨hs1, hs2⟩
            refine ⟨hs1, hs1.1, lt_of_le_of_ne (hs1.2.trans (ht_mem i).2) ?_⟩
            simpa using hs2
          calc ENNReal.ofReal (t i) = volume (Ioc (0 : ℝ) (t i)) := by simp
            _ = volume (Ioc (0 : ℝ) (t i) \ {(1 : ℝ)}) :=
                (measure_sdiff_null (measure_singleton 1)).symm
            _ ≤ volume (Ioc (0 : ℝ) (t i) ∩ Ioo (0 : ℝ) 1) := measure_mono hsub1
      rw [hvol, ENNReal.toReal_ofReal (ht_mem i).1.le]
    have hν_Ai : ν.real (A i) = c * t i := by
      have hP_def : P.real (A i) = c⁻¹ * ν.real (A i) := by
        simp only [P, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv, c]
      rw [← hP_Ai, hP_def, mul_inv_cancel_left₀ hc_pos.ne']
    have hμ_Ai : μ.real (A i) = c * ∫ s in Ioc (0 : ℝ) (t i), ρDec s := by
      have h1 : μ.real (A i) = ∫ x in A i, f x ∂ν := by
        rw [Measure.setIntegral_toReal_rnDeriv hμν (A i)]
      have h2 : ∫ x in A i, f x ∂ν = c * ∫ x in A i, f x ∂P := by
        conv_lhs => rw [hν_eq]
        rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
          smul_eq_mul]
      have h3 : ∫ x in A i, f x ∂P = ∫ x in U' ⁻¹' Ioc (0 : ℝ) (t i), ρDec (U' x) ∂P :=
        setIntegral_congr_ae (hAm i) (hcomp_ae_P.mono fun _ h _ ↦ h.symm)
      have h4 : ∫ x in U' ⁻¹' Ioc (0 : ℝ) (t i), ρDec (U' x) ∂P =
          ∫ s in Ioc (0 : ℝ) (t i), ρDec s := by
        have hsub_i : Ioc (0 : ℝ) (t i) ⊆ Ioc (0 : ℝ) 1 :=
          fun s hs ↦ ⟨hs.1, hs.2.trans (ht_mem i).2⟩
        rw [← setIntegral_map measurableSet_Ioc hρDec_meas.aestronglyMeasurable hU'm.aemeasurable,
          hU'map_Ioc, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_i]
      rw [h1, h2, h3, h4]
    have hratio : μ.real (A i) / ν.real (A i) = (t i)⁻¹ * ∫ s in Ioc (0 : ℝ) (t i), ρDec s := by
      rw [hμ_Ai, hν_Ai, mul_div_mul_left _ _ hc_pos.ne', div_eq_inv_mul]
    by_cases hxA : x ∈ A i
    · have hnotAc : x ∉ (A i)ᶜ := not_not.mpr hxA
      simp only [hxA, hnotAc, indicator_of_mem, indicator_of_notMem, not_false_eq_true, hratio]
      rcases eq_or_lt_of_le (show U' x ≤ t i from hxA.2) with heq | hlt
      · rw [thresholdAvgDensity_apply_of_mem_Icc ρDec ⟨heq.ge, (hU'mem x).2.le⟩]
        have hle_avg : ρDec (t i) ≤ (t i)⁻¹ * ∫ s in Ioc (0 : ℝ) (t i), ρDec s := by
          rw [le_inv_mul_iff₀ (ht_mem i).1]
          exact mul_ρ_le_setIntegral_Ioc_of_antitoneOn hρDec_anti hρDec_int (ht_mem i)
        have hnn_u := hρDec_nn (U' x) ⟨(hU'mem x).1, (hU'mem x).2.le⟩
        rw [heq] at hnn_u ⊢
        linarith
      · rw [thresholdAvgDensity_apply_of_mem_Ioo ρDec ⟨(hU'mem x).1, hlt⟩]
        linarith [hρDec_nn (U' x) ⟨(hU'mem x).1, (hU'mem x).2.le⟩]
    · simp only [hxA, not_false_eq_true, indicator_of_notMem, mem_compl_iff, indicator_of_mem]
      have hge : t i ≤ U' x := by
        by_contra hlt
        exact hxA ⟨(hU'mem x).1, le_of_not_ge hlt⟩
      rw [thresholdAvgDensity_apply_of_mem_Icc ρDec ⟨hge, (hU'mem x).2.le⟩]
      have hnonneg_tail : 0 ≤ μ.real (A i)ᶜ / ν.real (A i)ᶜ :=
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      linarith
  have hcomp_int_ν : Integrable (fun x ↦ ρDec (U' x)) ν :=
    hf_int_ν.congr hcomp_ae_ν.symm
  refine ⟨F, hF, ?_, ?_⟩
  · -- Part A: `∫⁻ x, ⨆ i, ENNReal.ofReal (ρ i x) ∂ν = ⊤`
    have hsup_lhs :
        ∫⁻ x, ⨆ i, ENNReal.ofReal (thresholdAvgDensity ρDec (t i) (U' x)) ∂ν = ⊤ := by
      have hmeas_sup : Measurable fun s : ℝ ↦
          ⨆ i, ENNReal.ofReal (thresholdAvgDensity ρDec (t i) s) := by
        refine Measurable.iSup fun i ↦ ENNReal.measurable_ofReal.comp ?_
        have heq : thresholdAvgDensity ρDec (t i) =
            (Ioo (0 : ℝ) (t i)).indicator
              (fun _ ↦ (t i)⁻¹ * ∫ s in Ioc (0 : ℝ) (t i), ρDec s) +
            (Icc (t i) 1).indicator ρDec := by
          ext s
          rw [thresholdAvgDensity_def, Pi.add_apply]
          by_cases hs1 : s ∈ Ioo (0 : ℝ) (t i)
          · have hs2 : s ∉ Icc (t i) 1 := fun h ↦ not_lt.mpr h.1 hs1.2
            simp [hs1, hs2]
          · by_cases hs2 : s ∈ Icc (t i) 1 <;> simp [hs1, hs2]
        rw [heq]
        exact (measurable_const.indicator measurableSet_Ioo).add
          (hρDec_meas.indicator measurableSet_Icc)
      rw [hν_eq, lintegral_smul_measure,
        ← lintegral_map hmeas_sup hU'm, hU'map_Ioc, ht_sup, smul_eq_mul,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    have hdom_sup : ∀ᵐ x ∂ν,
        (⨆ i, ENNReal.ofReal (thresholdAvgDensity ρDec (t i) (U' x))) ≤
          (⨆ i, ENNReal.ofReal (ρ i x)) + ENNReal.ofReal (ρDec (U' x)) := by
      filter_upwards [hdom_all] with x hx
      refine iSup_le fun i ↦
        (ENNReal.ofReal_le_ofReal (hx i)).trans (ENNReal.ofReal_add_le.trans ?_)
      gcongr
      exact le_iSup (fun j ↦ ENNReal.ofReal (ρ j x)) i
    have hmeas_rhs1 : Measurable fun x ↦ ⨆ i, ENNReal.ofReal (ρ i x) :=
      Measurable.iSup fun i ↦
        ENNReal.measurable_ofReal.comp (measurable_trimDensity (hF i).1 μ ν)
    have hfin_rhs2 : (∫⁻ x, ENNReal.ofReal (ρDec (U' x)) ∂ν) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hcomp_int_ν
        (ae_of_all _ fun x ↦ hρDec_nn (U' x) ⟨(hU'mem x).1, (hU'mem x).2.le⟩)]
      exact ENNReal.ofReal_lt_top
    by_contra hne
    have hle := lintegral_mono_ae hdom_sup
    rw [hsup_lhs, lintegral_add_left hmeas_rhs1] at hle
    have hsum_lt : (∫⁻ x, ⨆ i, ENNReal.ofReal (ρ i x) ∂ν) +
        (∫⁻ x, ENNReal.ofReal (ρDec (U' x)) ∂ν) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, hfin_rhs2⟩
    exact not_lt_of_ge hle hsum_lt
  · -- Part B: `Tendsto (fun N ↦ ∫ x, runningMax ρ 0 N x ∂ν) atTop atTop`
    let g_pull : ℕ → α → ℝ := fun i x ↦ thresholdAvgDensity ρDec (t i) (U' x)
    let g_base : ℕ → ℝ → ℝ := fun i s ↦ thresholdAvgDensity ρDec (t i) s
    have hbase_eq : ∀ i, g_base i =
        (Ioo (0 : ℝ) (t i)).indicator
          (fun _ ↦ (t i)⁻¹ * ∫ s in Ioc (0 : ℝ) (t i), ρDec s) +
        (Icc (t i) 1).indicator ρDec := fun i ↦ by
      ext s
      dsimp only [g_base]
      rw [thresholdAvgDensity_def, Pi.add_apply]
      by_cases hs1 : s ∈ Ioo (0 : ℝ) (t i)
      · have hs2 : s ∉ Icc (t i) 1 := fun h ↦ not_lt.mpr h.1 hs1.2
        simp [hs1, hs2]
      · by_cases hs2 : s ∈ Icc (t i) 1 <;> simp [hs1, hs2]
    have hbase_meas : ∀ i, Measurable (g_base i) := fun i ↦ by
      rw [hbase_eq i]
      exact (measurable_const.indicator measurableSet_Ioo).add
        (hρDec_meas.indicator measurableSet_Icc)
    have hbase_int : ∀ i, IntegrableOn (g_base i) (Ioc (0 : ℝ) 1) volume := fun i ↦ by
      rw [hbase_eq i]
      exact ((integrableOn_const (by simp)).indicator measurableSet_Ioo).add
        (hρDec_int.indicator measurableSet_Icc)
    have hrm_base_meas : ∀ N, Measurable (runningMax g_base 0 N) := by
      intro N
      induction N with
      | zero =>
        have h0 : runningMax g_base 0 0 = g_base 0 := funext fun _ ↦ by simp
        rw [h0]; exact hbase_meas 0
      | succ N ih =>
        have hsucc : runningMax g_base 0 (N + 1) =
            fun s ↦ max (runningMax g_base 0 N s) (g_base (N + 1) s) :=
          funext fun s ↦ runningMax_succ g_base (Nat.zero_le N) s
        rw [hsucc]; exact ih.max (hbase_meas (N + 1))
    have hrm_base_int : ∀ N, IntegrableOn (runningMax g_base 0 N) (Ioc (0 : ℝ) 1) volume := by
      intro N
      induction N with
      | zero =>
        have h0 : runningMax g_base 0 0 = g_base 0 := funext fun _ ↦ by simp
        rw [h0]; exact hbase_int 0
      | succ N ih =>
        have hsucc : runningMax g_base 0 (N + 1) =
            fun s ↦ max (runningMax g_base 0 N s) (g_base (N + 1) s) :=
          funext fun s ↦ runningMax_succ g_base (Nat.zero_le N) s
        rw [hsucc]; exact ih.sup (hbase_int (N + 1))
    have hrm_ρ_int : ∀ N, Integrable (runningMax ρ 0 N) ν :=
      integrable_runningMax_trimDensity μ ν F hF
    have hrm_comp : ∀ N x, runningMax g_pull 0 N x = runningMax g_base 0 N (U' x) := fun N x ↦ by
      rw [runningMax_apply_of_le g_pull (Nat.zero_le N),
        runningMax_apply_of_le g_base (Nat.zero_le N)]
    have hrm_pull_int : ∀ N, Integrable (runningMax g_pull 0 N) ν := by
      intro N
      have hP_int : Integrable (runningMax g_pull 0 N) P := by
        have hcomp_fn : runningMax g_pull 0 N = (runningMax g_base 0 N) ∘ U' :=
          funext (hrm_comp N)
        rw [hcomp_fn, ← integrable_map_measure (hrm_base_meas N).aestronglyMeasurable
          hU'm.aemeasurable, hU'map_Ioc]
        exact hrm_base_int N
      rw [hν_eq]
      exact hP_int.smul_measure ENNReal.ofReal_ne_top
    have hbound_N : ∀ N : ℕ,
        c * (∫ s in Ioc (0 : ℝ) 1, runningMax g_base 0 N s) ≤
          (∫ x, runningMax ρ 0 N x ∂ν) + ∫ x, ρDec (U' x) ∂ν := by
      intro N
      have hdom_N : ∀ᵐ x ∂ν,
          runningMax g_pull 0 N x ≤ runningMax ρ 0 N x + ρDec (U' x) := by
        filter_upwards [hdom_all] with x hx
        rw [runningMax_apply_of_le g_pull (Nat.zero_le N), Finset.sup'_le_iff]
        intro j hj
        refine (hx j).trans ?_
        gcongr
        exact le_runningMax ρ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 x
      have hint_pull : ∫ x, runningMax g_pull 0 N x ∂ν =
          c * ∫ s in Ioc (0 : ℝ) 1, runningMax g_base 0 N s := by
        rw [hν_eq, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le]
        simp_rw [hrm_comp N]
        rw [← integral_map hU'm.aemeasurable (hrm_base_meas N).aestronglyMeasurable, hU'map_Ioc,
          smul_eq_mul]
      rw [← hint_pull, ← integral_add (hrm_ρ_int N) hcomp_int_ν]
      exact integral_mono_ae (hrm_pull_int N) ((hrm_ρ_int N).add hcomp_int_ν) hdom_N
    have htend_base :=
      tendsto_integral_sup_thresholdAvgDensity_atTop hρDec_nn hρDec_int ht_mem ht_sup
    have htend_mul : Tendsto (fun N ↦ c * ∫ s in Ioc (0 : ℝ) 1, runningMax g_base 0 N s)
        atTop atTop :=
      Tendsto.const_mul_atTop hc_pos htend_base
    rw [tendsto_atTop] at htend_mul ⊢
    intro B
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_mul (B + ∫ x, ρDec (U' x) ∂ν))
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    have h2 := hbound_N n
    linarith

private lemma exists_finiteSubalgebra_seq_of_klDiv_eq_top_of_not_ac {α : Type*}
    {m₀ : MeasurableSpace α} (μ ν : @Measure α m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsAtomless ν] [NeZero ν] (hμν : ¬ μ ≪ ν) :
    ∃ (F : ℕ → MeasurableSpace α) (hF : ∀ i, IsFiniteSubalgebra (F i) m₀),
      (∫⁻ x, ⨆ i, ENNReal.ofReal (trimDensity (hF i).1 μ ν x) ∂ν = ⊤) ∧
      Tendsto (fun N ↦ ∫ x, runningMax (fun i y ↦ trimDensity (hF i).1 μ ν y) 0 N x ∂ν)
        atTop atTop := by
  classical
  have hC_ex : ∃ C, @MeasurableSet α m₀ C ∧ ν C = 0 ∧ μ C ≠ 0 := by
    by_contra! h
    exact hμν (Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ h s hs hνs)
  obtain ⟨C, hCm, hνC, hμC⟩ := hC_ex
  have hμCr_pos : 0 < μ.real C := ENNReal.toReal_pos hμC (measure_ne_top μ C)
  have hνCc_pos : 0 < ν Cᶜ := by
    rw [measure_compl hCm (measure_ne_top ν C), hνC, tsub_zero]
    exact Measure.measure_univ_pos.mpr (NeZero.ne ν)
  have hstep : ∀ E : Set α, @MeasurableSet α m₀ E →
      ∃ D : Set α, @MeasurableSet α m₀ D ∧ D ⊆ E ∧ ν D = (2 : ℝ≥0∞)⁻¹ * ν E := by
    intro E hE
    refine IsAtomless.exists_subset_measure_eq hE ?_
    calc (2 : ℝ≥0∞)⁻¹ * ν E ≤ 1 * ν E := by gcongr; norm_num
      _ = ν E := one_mul _
  let pick : Set α → Set α := fun E ↦
    if hE : @MeasurableSet α m₀ E then Classical.choose (hstep E hE) else ∅
  have hpick_spec : ∀ {E}, @MeasurableSet α m₀ E →
      @MeasurableSet α m₀ (pick E) ∧ pick E ⊆ E ∧ ν (pick E) = (2 : ℝ≥0∞)⁻¹ * ν E := by
    intro E hE
    simp only [pick, dite_eq_left hE]
    exact Classical.choose_spec (hstep E hE)
  let E : ℕ → Set α := Nat.rec Cᶜ (fun _ s ↦ s \ pick s)
  let D : ℕ → Set α := fun i ↦ pick (E i)
  have hEm : ∀ i, @MeasurableSet α m₀ (E i) := by
    intro i
    induction i with
    | zero => exact hCm.compl
    | succ i ih => exact ih.diff (hpick_spec ih).1
  have hDm : ∀ i, @MeasurableSet α m₀ (D i) := fun i ↦ (hpick_spec (hEm i)).1
  have hDE : ∀ i, D i ⊆ E i := fun i ↦ (hpick_spec (hEm i)).2.1
  have hνD_eq : ∀ i, ν (D i) = (2 : ℝ≥0∞)⁻¹ * ν (E i) := fun i ↦ (hpick_spec (hEm i)).2.2
  have hνE_succ : ∀ i, ν (E (i + 1)) = (2 : ℝ≥0∞)⁻¹ * ν (E i) := by
    intro i
    change ν (E i \ D i) = (2 : ℝ≥0∞)⁻¹ * ν (E i)
    rw [measure_sdiff (hDE i) (hDm i).nullMeasurableSet (measure_ne_top ν _), hνD_eq i]
    refine ENNReal.sub_eq_of_eq_add
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top ν _)) ?_
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hνE_pos : ∀ i, 0 < ν (E i) := by
    intro i
    induction i with
    | zero => exact hνCc_pos
    | succ i ih =>
      rw [hνE_succ i]
      exact ENNReal.mul_pos (by norm_num) ih.ne'
  have hνD_pos : ∀ i, 0 < ν (D i) := fun i ↦ by
    rw [hνD_eq i]
    exact ENNReal.mul_pos (by norm_num) (hνE_pos i).ne'
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun _ ↦ sdiff_subset
  have hD_disj : Pairwise (Disjoint on D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
    exact Set.disjoint_left.mpr fun x hxi hxj ↦
      (hE_anti (Nat.succ_le_of_lt hlt) (hDE j hxj)).2 hxi
  let A : ℕ → Set α := fun i ↦ C ∪ D i
  have hAm : ∀ i, @MeasurableSet α m₀ (A i) := fun i ↦ hCm.union (hDm i)
  let F : ℕ → MeasurableSpace α := fun i ↦ MeasurableSpace.generateFrom {A i}
  have hF : ∀ i, IsFiniteSubalgebra (F i) m₀ := fun i ↦
    isFiniteSubalgebra_generateFrom_singleton (hAm i)
  let ρ : ℕ → α → ℝ := fun i x ↦ trimDensity (hF i).1 μ ν x
  have hνA_eq : ∀ i, ν (A i) = ν (D i) := fun i ↦
    le_antisymm ((measure_union_le C (D i)).trans (by simp [hνC]))
      (measure_mono subset_union_right)
  have hνA_ne : ∀ i, ν (A i) ≠ 0 := fun i ↦ by
    rw [hνA_eq i]; exact (hνD_pos i).ne'
  have hνAc_ne : ∀ i, ν (A i)ᶜ ≠ 0 := by
    intro i h0
    have hsub : E (i + 1) ⊆ (A i)ᶜ := fun x hx ↦ by
      have hxE : x ∈ E i \ D i := hx
      intro hmem
      rcases hmem with hxC | hxD
      · exact (hE_anti (Nat.zero_le i) hxE.1) hxC
      · exact hxE.2 hxD
    exact (hνE_pos (i + 1)).ne' (measure_mono_null hsub h0)
  have hρ_ge : ∀ i, ∀ᵐ x ∂(ν.restrict (D i)), μ.real C / ν.real (D i) ≤ ρ i x := by
    intro i
    have hae := trimDensity_generateFrom_singleton_ae_eq_of_trim_ac (hAm i) (μ := μ) (ν := ν)
      (fun h ↦ absurd h (hνA_ne i)) (fun h ↦ absurd h (hνAc_ne i))
    filter_upwards [ae_restrict_mem (hDm i), ae_restrict_of_ae hae] with x hxD hxe
    have hxA : x ∈ A i := Or.inr hxD
    have hxAc : x ∉ (A i)ᶜ := not_not.mpr hxA
    dsimp only [ρ]
    rw [hxe, Pi.add_apply, indicator_of_mem hxA, indicator_of_notMem hxAc, add_zero]
    have hμ_le : μ.real C ≤ μ.real (A i) := measureReal_mono subset_union_left
    have hνr_eq : ν.real (A i) = ν.real (D i) := by
      simp only [Measure.real, hνA_eq i]
    rw [hνr_eq]
    exact div_le_div_of_nonneg_right hμ_le ENNReal.toReal_nonneg
  have hrm_int : ∀ N, Integrable (runningMax ρ 0 N) ν :=
    integrable_runningMax_trimDensity μ ν F hF
  have hrm_nn : ∀ N x, 0 ≤ runningMax ρ 0 N x := fun N x ↦
    (trimDensity_nonneg (hF 0).1 μ ν x).trans (le_runningMax ρ le_rfl (Nat.zero_le N) x)
  have hbound : ∀ N : ℕ, ((N : ℝ) + 1) * μ.real C ≤ ∫ x, runningMax ρ 0 N x ∂ν := by
    intro N
    have hsingle : ∀ i ∈ Finset.range (N + 1),
        μ.real C ≤ ∫ x in D i, runningMax ρ 0 N x ∂ν := by
      intro i hi
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hνDr_ne : ν.real (D i) ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨(hνD_pos i).ne', measure_ne_top ν (D i)⟩
      have hconst : ∫ _ in D i, (μ.real C / ν.real (D i)) ∂ν = μ.real C := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, div_mul_cancel₀ _ hνDr_ne]
      rw [← hconst]
      refine setIntegral_mono_ae_restrict (integrableOn_const (measure_lt_top ν (D i)).ne)
        (hrm_int N).integrableOn ?_
      filter_upwards [hρ_ge i] with x hx
      exact hx.trans (le_runningMax ρ (Nat.zero_le i) hiN x)
    have hsum : ((N : ℝ) + 1) * μ.real C ≤
        ∑ i ∈ Finset.range (N + 1), ∫ x in D i, runningMax ρ 0 N x ∂ν := by
      calc ((N : ℝ) + 1) * μ.real C
          = ∑ _i ∈ Finset.range (N + 1), μ.real C := by simp [Nat.cast_add]
        _ ≤ ∑ i ∈ Finset.range (N + 1), ∫ x in D i, runningMax ρ 0 N x ∂ν :=
            Finset.sum_le_sum hsingle
    refine hsum.trans ?_
    rw [← integral_biUnion_finset (Finset.range (N + 1)) (fun i _ ↦ hDm i)
      (hD_disj.set_pairwise _) (fun i _ ↦ (hrm_int N).integrableOn)]
    exact setIntegral_le_integral (hrm_int N) (ae_of_all _ (hrm_nn N))
  have htend : Tendsto (fun N ↦ ∫ x, runningMax ρ 0 N x ∂ν) atTop atTop := by
    have hlin : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * μ.real C) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hμCr_pos
    exact tendsto_atTop_mono hbound hlin
  refine ⟨F, hF, ?_, htend⟩
  by_contra hne
  let B : ℝ := (∫⁻ x, ⨆ i, ENNReal.ofReal (ρ i x) ∂ν).toReal + 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend B)
  have hBN := hN N le_rfl
  have hofReal_le : ENNReal.ofReal B ≤ ∫⁻ x, ⨆ i, ENNReal.ofReal (ρ i x) ∂ν := by
    calc ENNReal.ofReal B
        ≤ ENNReal.ofReal (∫ x, runningMax ρ 0 N x ∂ν) := ENNReal.ofReal_le_ofReal hBN
      _ = ∫⁻ x, ENNReal.ofReal (runningMax ρ 0 N x) ∂ν :=
          ofReal_integral_eq_lintegral_ofReal (hrm_int N) (ae_of_all _ (hrm_nn N))
      _ ≤ ∫⁻ x, ⨆ i, ENNReal.ofReal (ρ i x) ∂ν := by
          refine lintegral_mono fun x ↦ ?_
          rw [runningMax_apply_of_le ρ (Nat.zero_le N)]
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
            (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun j ↦ ρ j x)
          rw [hj]
          exact le_iSup (fun i ↦ ENNReal.ofReal (ρ i x)) j
  rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    at hofReal_le
  linarith

/-- **Theorem 22 (General atomless version)** (`RadonArXiv.tex` lines 801–852): for any measurable
space $(\alpha, \mathcal{F})$ and finite measures $\mu, \nu$ with $\nu$ nonzero and atomless
and $D(\mu \Vert \nu) = \infty$ (without requiring $\mu \ll \nu$), there exists a sequence
$(F_i)_{i \in \mathbb{N}}$ of finite sub-$\sigma$-algebras of $\mathcal{F}$ whose trimmed
densities $\rho_i = \mathrm{d}\mu_{\mid F_i} / \mathrm{d}\nu_{\mid F_i}$ satisfy
$$\int \sup_{i \in \mathbb{N}} \rho_i \, \mathrm{d}\nu = \infty \qquad \text{and} \qquad
\int \max_{0 \le i \le N} \rho_i \, \mathrm{d}\nu \to +\infty \quad (N \to \infty).$$ -/
theorem exists_finiteSubalgebra_seq_of_klDiv_eq_top {α : Type*} {m₀ : MeasurableSpace α}
    (μ ν : @Measure α m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsAtomless ν] [NeZero ν]
    (hkl : klDiv μ ν = ⊤) :
    ∃ (F : ℕ → MeasurableSpace α) (hF : ∀ i, IsFiniteSubalgebra (F i) m₀),
      (∫⁻ x, ⨆ i, ENNReal.ofReal (trimDensity (hF i).1 μ ν x) ∂ν = ⊤) ∧
      Tendsto (fun N ↦ ∫ x, runningMax (fun i y ↦ trimDensity (hF i).1 μ ν y) 0 N x ∂ν)
        atTop atTop := by
  by_cases hμν : μ ≪ ν
  · exact exists_finiteSubalgebra_seq_of_klDiv_eq_top_of_ac μ ν hμν hkl
  · exact exists_finiteSubalgebra_seq_of_klDiv_eq_top_of_not_ac μ ν hμν

end NecessaryCondition

end Papers.arxiv_2601_09308
