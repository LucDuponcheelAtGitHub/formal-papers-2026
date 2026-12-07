module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Groh, "Spectral Properties of $
   C_{0}$-Semigroups of Positive Operators on C$^*$-Algebras", arXiv:2601.05025v2,
   https://arxiv.org/abs/2601.05025v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import «Papers».arxiv_2601_05025.PeripheralAndGroups

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 (Part 4): $C_0(X, \mathbb{C})$ Order Infrastructure and Zabczyk's Remark 3.7(i)

This module equips Mathlib's commutative $C^*$-algebra `C₀(X, ℂ)` with its pointwise
`StarOrderedRing` structure and formalizes Remark 3.7(i) (`ams-sec3.tex:388-390`) of
`arXiv:2601.05025` by Ulrich Groh:

* **Pointwise `StarOrderedRing` and discrete non-unitality on $C_0(X, \mathbb{C})$**
  (`instStarOrderedRingZeroAtInftyComplex`, `zeroAtInftyEvalCLM`,
  `not_exists_left_unit_zeroAtInfty_discrete`): equips `C₀(X, ℂ)` with its pointwise
  `StarOrderedRing` structure and proves absence of a multiplicative identity on infinite discrete
  spaces.
* **Remark 3.7(i)** (`zabczykSemigroup`, `remark_3_7_i_zabczyk_counterexample`,
  `ams-sec3.tex:388-390`, Zabczyk 1975): constructs a non-positive complex-linear $C_0$-semigroup
  on the commutative $C^*$-algebra $C_0(\bigsqcup_{n \in \mathbb{N}} \mathrm{Fin}(n + 1),
  \mathbb{C})$ with $\mathrm{s}(A) = 0 < 1 = \omega_0$, demonstrating that positivity is essential
  in Theorem 3.3(i).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2601_05025

open TauCeti.Semigroups

/-! ### Pointwise `StarOrderedRing` and Non-Unitality on $C_0(X, \mathbb{C})$ -/

section ZeroAtInftyCStarOrder

/-- Pointwise `StarOrderedRing` structure on the commutative $C^*$-algebra `C₀(X, ℂ)`, compatible
with `ZeroAtInftyContinuousMap.instPartialOrder`. -/
scoped instance instStarOrderedRingZeroAtInftyComplex
    {X : Type*} [TopologicalSpace X] : StarOrderedRing C₀(X, ℂ) :=
  StarOrderedRing.of_nonneg_iff'
    (fun {_ _} hfg h x ↦ add_le_add_right (hfg x) (h x))
    fun f ↦ by
      refine ⟨fun hf ↦ ?_, ?_⟩
      · let g : C₀(X, ℂ) :=
          { toFun x := ((Real.sqrt (f x).re : ℝ) : ℂ)
            continuous_toFun := Complex.continuous_ofReal.comp
              (Real.continuous_sqrt.comp (Complex.continuous_re.comp f.continuous))
            zero_at_infty' := by
              have hre : Tendsto (fun x ↦ (f x).re) (cocompact X) (𝓝 0) :=
                (Complex.continuous_re.tendsto 0).comp (zero_at_infty f)
              have hsq : Tendsto (fun x ↦ Real.sqrt (f x).re) (cocompact X) (𝓝 0) := by
                rw [← Real.sqrt_zero]
                exact (Real.continuous_sqrt.tendsto 0).comp hre
              exact (Complex.continuous_ofReal.tendsto 0).comp hsq }
        refine ⟨g, ?_⟩
        ext x
        obtain ⟨hre_nn, him_eq⟩ := Complex.nonneg_iff.mp (hf x)
        change f x = star (((Real.sqrt (f x).re : ℝ) : ℂ)) * ((Real.sqrt (f x).re : ℝ) : ℂ)
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hre_nn]
        exact Complex.ext rfl him_eq.symm
      · rintro ⟨g, rfl⟩ x
        change 0 ≤ star (g x) * g x
        exact star_mul_self_nonneg (g x)

/-- Continuous linear evaluation functional $\mathrm{ev}_x : C_0(X, \mathbb{C}) \to \mathbb{C}$ at
a point $x \in X$. -/
def zeroAtInftyEvalCLM {X : Type*} [TopologicalSpace X] (x : X) : C₀(X, ℂ) →L[ℂ] ℂ :=
  ZeroAtInftyContinuousMap.evalCLM ℂ x

@[simp]
theorem zeroAtInftyEvalCLM_apply {X : Type*} [TopologicalSpace X] (x : X) (f : C₀(X, ℂ)) :
    zeroAtInftyEvalCLM x f = f x := by
  exact ZeroAtInftyContinuousMap.evalCLM_apply ℂ x f

/-- On any infinite discrete index type `I`, the $C^*$-algebra `C₀(I, ℂ)` has no left (hence no
two-sided) multiplicative unit. -/
theorem not_exists_left_unit_zeroAtInfty_discrete
    {I : Type*} [TopologicalSpace I] [DiscreteTopology I] [Infinite I] :
    ¬ ∃ u : C₀(I, ℂ), ∀ g : C₀(I, ℂ), u * g = g := by
  classical
  rintro ⟨u, hu⟩
  have hu_one (i : I) : u i = 1 := by
    have hi := DFunLike.congr_fun (hu (ZeroAtInftyContinuousMap.single i 1)) i
    simpa [ZeroAtInftyContinuousMap.single_eq_same] using hi
  have hfin : {i : I | ¬ ‖u i‖ < (1 / 2 : ℝ)}.Finite :=
    eventually_cofinite.mp
      (NormedAddGroup.tendsto_nhds_zero.mp u.tendsto_cofinite (1 / 2) (by norm_num))
  have huniv : {i : I | ¬ ‖u i‖ < (1 / 2 : ℝ)} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred, Set.mem_univ, iff_true, hu_one i, norm_one]
    norm_num
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end ZeroAtInftyCStarOrder

/-! ### Generator Helper via Fundamental Theorem of Calculus / Local Orbit Averages -/

section GeneratorByOrbitIntegral

/-- If the semigroup orbit difference satisfies $S(h) g - g = \int_0^h S(s) w\,\mathrm{d}s$ for
all $h > 0$, then $g \in D(A)$ and $A g = w$ for the complex generator $A$ of a complex-linear
$C_0$-semigroup $S$. -/
theorem mem_complexGenerator_domain_and_apply_of_orbit_sub_eq_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {S : StronglyContinuousSemigroup E} (hS : S.IsComplexLinear) {g w : E}
    (hint_eq : ∀ h : ℝ, 0 < h → S.realOperator h g - g = ∫ s in (0 : ℝ)..h, S.realOperator s w) :
    ∃ hg : g ∈ (S.complexGenerator hS).domain, S.complexGenerator hS ⟨g, hg⟩ = w := by
  have havg := S.tendsto_average_orbit_zero w
  have hquot : Tendsto (fun h : ℝ ↦ (1 / h) • (S.realOperator h g - g)) (𝓝[>] 0) (𝓝 w) := by
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := Set.mem_Ioi.mp hh
    rw [← intervalIntegral.integral_of_le hh_pos.le, hint_eq h hh_pos]
  have hg_dom : g ∈ S.domain := (S.mem_domain_iff_tendsto g).mpr ⟨w, hquot⟩
  have hg_cdom : g ∈ (S.complexGenerator hS).domain := by
    rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
  refine ⟨hg_cdom, ?_⟩
  rw [S.complexGenerator_apply hS]
  exact tendsto_nhds_unique (S.generator_tendsto ⟨g, hg_dom⟩) hquot

end GeneratorByOrbitIntegral

/-! ### Remark 3.7(i): Zabczyk's Non-Positive $C_0$-Semigroup with $\mathrm{s}(A) < \omega_0$
(`ams-sec3.tex:388-390`) -/

section Remark37i

/-- Discrete block index $\bigsqcup_{n \in \mathbb{N}} \mathrm{Fin}(n + 1)$ for Zabczyk's
$C^*$-algebra counterexample on $C_0(\mathrm{ZabczykIndex}, \mathbb{C})$. -/
abbrev ZabczykIndex : Type := Σ n : ℕ, Fin (n + 1)

/-- Upper-triangular matrix exponential kernel
$K_n(t)_{k, m} = \mathrm{e}^{\mathrm{i}(n + 2) t} \frac{t^{m - k}}{(m - k)!}$ ($k \le m$) on the
$n$-th finite block $\mathrm{Fin}(n + 1)$. -/
def zabczykKernel (t : ℝ) (n : ℕ) (k m : Fin (n + 1)) : ℂ :=
  if k.1 ≤ m.1 then
    Complex.exp ((((n : ℝ) + 2) * t : ℝ) * Complex.I) *
      (((t ^ (m.1 - k.1) / ((m.1 - k.1).factorial : ℝ)) : ℝ) : ℂ)
  else 0

/-- Coordinatewise block generator $(A_{\mathrm{block}} g)(n, k) = \mathrm{i}(n + 2) g(n, k) +
g(n, k + 1)$ (with zero beyond $k = n$). -/
def zabczykBlockGen (g : ZabczykIndex → ℂ) : ZabczykIndex → ℂ :=
  fun ⟨n, k⟩ ↦
    ((((n : ℝ) + 2) : ℂ) * Complex.I) * g ⟨n, k⟩ +
      if hk : k.1 + 1 < n + 1 then g ⟨n, ⟨k.1 + 1, hk⟩⟩ else 0

@[simp]
theorem zabczykKernel_zero (n : ℕ) (k m : Fin (n + 1)) :
    zabczykKernel 0 n k m = if k = m then 1 else 0 := by
  by_cases hkeqm : k = m
  · subst hkeqm
    simp [zabczykKernel]
  · have hval_ne : k.1 ≠ m.1 := fun h ↦ hkeqm (Fin.ext h)
    by_cases hkm : k.1 ≤ m.1
    · have hlt : k.1 < m.1 := lt_of_le_of_ne hkm hval_ne
      simp [zabczykKernel, hkm, hkeqm, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    · simp [zabczykKernel, hkm, hkeqm]

lemma zabczykKernel_norm_eq {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (k m : Fin (n + 1)) :
    ‖zabczykKernel t n k m‖ =
      if k.1 ≤ m.1 then t ^ (m.1 - k.1) / ((m.1 - k.1).factorial : ℝ) else 0 := by
  dsimp only [zabczykKernel]
  split_ifs with hkm
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · exact norm_zero

lemma sum_filter_le_range_sub {n : ℕ} (k : Fin (n + 1)) (f_term : ℕ → ℝ)
    (hf_nn : ∀ j, 0 ≤ f_term j) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k.1 ≤ m.1), f_term (m.1 - k.1) ≤
      ∑ j ∈ Finset.range (n + 1), f_term j := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ k.1 ≤ m.1
  have hinj : Set.InjOn (fun m : Fin (n + 1) ↦ m.1 - k.1) S := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : k.1 ≤ m₁.1 := (Finset.mem_filter.mp hm₁).2
    have h2 : k.1 ≤ m₂.1 := (Finset.mem_filter.mp hm₂).2
    dsimp only at heq
    exact Fin.ext (by omega)
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ hf_nn j
  intro j hj
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hj
  have hm_lt : m.1 < n + 1 := m.2
  exact Finset.mem_range.mpr (by omega)

lemma sum_zabczykKernel_norm_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (k : Fin (n + 1)) :
    ∑ m : Fin (n + 1), ‖zabczykKernel t n k m‖ ≤ Real.exp t := by
  have hsum_le : ∑ m : Fin (n + 1), ‖zabczykKernel t n k m‖ ≤
      ∑ j ∈ Finset.range (n + 1), t ^ j / (j.factorial : ℝ) := by
    let f_term : ℕ → ℝ := fun j ↦ t ^ j / (j.factorial : ℝ)
    have hrew : ∑ m : Fin (n + 1), ‖zabczykKernel t n k m‖ =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k.1 ≤ m.1), f_term (m.1 - k.1) := by
      simp_rw [zabczykKernel_norm_eq ht, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rfl
    rw [hrew]
    exact sum_filter_le_range_sub k f_term fun j ↦ by dsimp only [f_term]; positivity
  exact hsum_le.trans (Real.sum_le_exp_of_nonneg ht (n + 1))

private lemma zabczykKernel_mul_sum (s t : ℝ) (n : ℕ) (k m : Fin (n + 1)) :
    ∑ ℓ : Fin (n + 1), zabczykKernel s n k ℓ * zabczykKernel t n ℓ m =
      zabczykKernel (s + t) n k m := by
  by_cases hkm : k.1 ≤ m.1
  · let d : ℕ := m.1 - k.1
    have hm_lt : m.1 < n + 1 := m.2
    let S_km : Finset (Fin (n + 1)) := Finset.univ.filter fun ℓ ↦ k.1 ≤ ℓ.1 ∧ ℓ.1 ≤ m.1
    have hrestrict : ∑ ℓ : Fin (n + 1), zabczykKernel s n k ℓ * zabczykKernel t n ℓ m =
        ∑ ℓ ∈ S_km, zabczykKernel s n k ℓ * zabczykKernel t n ℓ m := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      dsimp only [zabczykKernel]
      by_cases hkℓ : k.1 ≤ ℓ.1
      · have hℓm : ¬ ℓ.1 ≤ m.1 := fun h ↦ hnot ⟨Finset.mem_univ _, hkℓ, h⟩
        simp [hkℓ, hℓm]
      · simp [hkℓ]
    have hexp_mul :
        Complex.exp ((((n : ℝ) + 2) * s : ℝ) * Complex.I) *
          Complex.exp ((((n : ℝ) + 2) * t : ℝ) * Complex.I) =
          Complex.exp ((((n : ℝ) + 2) * (s + t) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hbij : ∑ ℓ ∈ S_km, zabczykKernel s n k ℓ * zabczykKernel t n ℓ m =
        ∑ j ∈ Finset.range (d + 1),
          Complex.exp ((((n : ℝ) + 2) * (s + t) : ℝ) * Complex.I) *
            ((((s ^ j / (j.factorial : ℝ)) *
              (t ^ (d - j) / ((d - j).factorial : ℝ))) : ℝ) : ℂ) := by
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ.1 - k.1)
        (fun ℓ hℓ ↦ ?_) (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun ℓ hℓ ↦ ?_)
      · obtain ⟨_, hkℓ, hℓm⟩ := Finset.mem_filter.mp hℓ
        exact Finset.mem_range.mpr (by dsimp only [d]; omega)
      · obtain ⟨_, hkℓ₁, _⟩ := Finset.mem_filter.mp hℓ₁
        obtain ⟨_, hkℓ₂, _⟩ := Finset.mem_filter.mp hℓ₂
        exact Fin.ext (by omega)
      · have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        refine ⟨⟨k.1 + j, by dsimp only [d] at hjd; omega⟩, ?_, by dsimp only; omega⟩
        simp only [S_km, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by dsimp only [d] at hjd; omega⟩
      · obtain ⟨_, hkℓ, hℓm⟩ := Finset.mem_filter.mp hℓ
        have hsub_eq : m.1 - ℓ.1 = d - (ℓ.1 - k.1) := by dsimp only [d]; omega
        simp only [zabczykKernel, hkℓ, hℓm, ↓reduceIte, hsub_eq]
        calc (Complex.exp ((((n : ℝ) + 2) * s : ℝ) * Complex.I) *
                (((s ^ (ℓ.1 - k.1) / ((ℓ.1 - k.1).factorial : ℝ)) : ℝ) : ℂ)) *
              (Complex.exp ((((n : ℝ) + 2) * t : ℝ) * Complex.I) *
                (((t ^ (d - (ℓ.1 - k.1)) / ((d - (ℓ.1 - k.1)).factorial : ℝ)) : ℝ) : ℂ))
            = (Complex.exp ((((n : ℝ) + 2) * s : ℝ) * Complex.I) *
                Complex.exp ((((n : ℝ) + 2) * t : ℝ) * Complex.I)) *
              ((((s ^ (ℓ.1 - k.1) / ((ℓ.1 - k.1).factorial : ℝ)) *
                (t ^ (d - (ℓ.1 - k.1)) / ((d - (ℓ.1 - k.1)).factorial : ℝ))) : ℝ) : ℂ) := by
              push_cast; ring
          _ = _ := by rw [hexp_mul]
    have hbinom_real :
        ∑ j ∈ Finset.range (d + 1),
          (s ^ j / (j.factorial : ℝ)) * (t ^ (d - j) / ((d - j).factorial : ℝ)) =
          (s + t) ^ d / (d.factorial : ℝ) := by
      have hdf_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      refine mul_left_cancel₀ hdf_ne ?_
      rw [Finset.mul_sum, mul_div_cancel₀ _ hdf_ne, add_pow]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hchoose : (d.choose j : ℝ) * (j.factorial : ℝ) * ((d - j).factorial : ℝ) =
          (d.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjd
      have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hdj_ne : ((d - j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - j))
      rw [← hchoose]
      field_simp [hjf_ne, hdj_ne]
    rw [hrestrict, hbij, ← Finset.mul_sum]
    simp only [zabczykKernel, hkm, ↓reduceIte]
    congr 1
    rw [← hbinom_real]
    push_cast
    rfl
  · refine (Finset.sum_eq_zero fun ℓ _ ↦ ?_).trans (by simp [zabczykKernel, hkm])
    dsimp only [zabczykKernel]
    by_cases hkℓ : k.1 ≤ ℓ.1
    · have hnot : ¬ ℓ.1 ≤ m.1 := by omega
      simp [hkℓ, hnot]
    · simp [hkℓ]

lemma tendsto_zabczykFun_cofinite {t : ℝ} (ht : 0 ≤ t) (f : C₀(ZabczykIndex, ℂ)) :
    Tendsto (fun p : ZabczykIndex ↦ ∑ m : Fin (p.1 + 1), zabczykKernel t p.1 p.2 m * f ⟨p.1, m⟩)
      cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  rw [eventually_cofinite]
  set δ : ℝ := ε / (Real.exp t + 1)
  have hδ_pos : 0 < δ := by positivity
  have hfin_f : {p : ZabczykIndex | ¬ ‖f p‖ < δ}.Finite :=
    eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite δ hδ_pos)
  let badBlocks : Set ℕ := Sigma.fst '' {p : ZabczykIndex | ¬ ‖f p‖ < δ}
  have hbad_fin : badBlocks.Finite := hfin_f.image Sigma.fst
  let badAll : Set ZabczykIndex := {p : ZabczykIndex | p.1 ∈ badBlocks}
  have hbadAll_fin : badAll.Finite := by
    have heq : badAll = ⋃ n ∈ badBlocks, (fun k : Fin (n + 1) ↦ (⟨n, k⟩ : ZabczykIndex)) ''
        Set.univ := by
      ext ⟨n, k⟩
      simp [badAll]
    rw [heq]
    exact hbad_fin.biUnion fun n _ ↦ Set.toFinite _
  refine hbadAll_fin.subset fun ⟨n, k⟩ hnk ↦ ?_
  by_contra hnot_bad
  have hall_small (m : Fin (n + 1)) : ‖f ⟨n, m⟩‖ < δ := by
    by_contra hm_ge
    exact hnot_bad ⟨⟨n, m⟩, hm_ge, rfl⟩
  have hnorm_lt : ‖∑ m : Fin (n + 1), zabczykKernel t n k m * f ⟨n, m⟩‖ < ε := by
    calc ‖∑ m : Fin (n + 1), zabczykKernel t n k m * f ⟨n, m⟩‖
        ≤ ∑ m : Fin (n + 1), ‖zabczykKernel t n k m‖ * ‖f ⟨n, m⟩‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
      _ ≤ ∑ m : Fin (n + 1), ‖zabczykKernel t n k m‖ * δ :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hall_small m).le (norm_nonneg _)
      _ = (∑ m : Fin (n + 1), ‖zabczykKernel t n k m‖) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp t * δ :=
          mul_le_mul_of_nonneg_right (sum_zabczykKernel_norm_le_exp ht n k) hδ_pos.le
      _ < (Real.exp t + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ_pos
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact hnk hnorm_lt

/-- Bounded $\mathbb{C}$-linear operator $T(t)$ ($t \ge 0$) on $C_0(\mathrm{ZabczykIndex},
\mathbb{C})$. -/
def zabczykOp (t : ℝ≥0) : C₀(ZabczykIndex, ℂ) →L[ℂ] C₀(ZabczykIndex, ℂ) :=
  let L : C₀(ZabczykIndex, ℂ) →ₗ[ℂ] C₀(ZabczykIndex, ℂ) :=
    { toFun f :=
        { toFun p := ∑ m : Fin (p.1 + 1), zabczykKernel (t : ℝ) p.1 p.2 m * f ⟨p.1, m⟩
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [cocompact_eq_cofinite]
            exact tendsto_zabczykFun_cofinite t.2 f }
      map_add' f g := by
        ext ⟨n, k⟩
        change (∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * (f ⟨n, m⟩ + g ⟨n, m⟩)) =
          (∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * f ⟨n, m⟩) +
            ∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * g ⟨n, m⟩
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' c f := by
        ext ⟨n, k⟩
        change (∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * (c * f ⟨n, m⟩)) =
          c * ∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * f ⟨n, m⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring }
  LinearMap.mkContinuous L (Real.exp (t : ℝ)) fun f ↦ by
    refine (ZeroAtInftyContinuousMap.norm_le (f := L f) (by positivity)).mpr fun ⟨n, k⟩ ↦ ?_
    change ‖∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * f ⟨n, m⟩‖ ≤ Real.exp (t : ℝ) * ‖f‖
    calc ‖∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * f ⟨n, m⟩‖
        ≤ ∑ m : Fin (n + 1), ‖zabczykKernel (t : ℝ) n k m‖ * ‖f ⟨n, m⟩‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
      _ ≤ ∑ m : Fin (n + 1), ‖zabczykKernel (t : ℝ) n k m‖ * ‖f‖ :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm f ⟨n, m⟩)
              (norm_nonneg _)
      _ = (∑ m : Fin (n + 1), ‖zabczykKernel t n k m‖) * ‖f‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (t : ℝ) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (sum_zabczykKernel_norm_le_exp t.2 n k) (norm_nonneg f)

@[simp]
theorem zabczykOp_apply (t : ℝ≥0) (f : C₀(ZabczykIndex, ℂ)) (n : ℕ) (k : Fin (n + 1)) :
    zabczykOp t f ⟨n, k⟩ = ∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * f ⟨n, m⟩ := by
  rfl

private lemma norm_zabczykOp_le (t : ℝ≥0) : ‖zabczykOp t‖ ≤ Real.exp (t : ℝ) := by
  dsimp only [zabczykOp]
  exact LinearMap.mkContinuous_norm_le _ (Real.exp_nonneg _) _

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Zabczyk's non-positive strongly continuous semigroup on the commutative $C^*$-algebra
$C_0(\mathrm{ZabczykIndex}, \mathbb{C})$ (`ams-sec3.tex:388-390`). -/
def zabczykSemigroup : StronglyContinuousSemigroup C₀(ZabczykIndex, ℂ) where
  toFun t := (zabczykOp t).restrictScalars ℝ
  map_zero' := by
    ext f ⟨n, k⟩
    simp [zabczykOp_apply]
  map_add' s t := by
    ext f ⟨n, k⟩
    change zabczykOp (s + t) f ⟨n, k⟩ = zabczykOp s (zabczykOp t f) ⟨n, k⟩
    simp only [zabczykOp_apply, NNReal.coe_add]
    calc ∑ m : Fin (n + 1), zabczykKernel ((s : ℝ) + (t : ℝ)) n k m * f ⟨n, m⟩
        = ∑ m : Fin (n + 1),
            (∑ ℓ : Fin (n + 1), zabczykKernel (s : ℝ) n k ℓ * zabczykKernel (t : ℝ) n ℓ m) *
              f ⟨n, m⟩ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [zabczykKernel_mul_sum]
      _ = ∑ m : Fin (n + 1), ∑ ℓ : Fin (n + 1),
            zabczykKernel (s : ℝ) n k ℓ * (zabczykKernel (t : ℝ) n ℓ m * f ⟨n, m⟩) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun ℓ _ ↦ mul_assoc _ _ _
      _ = ∑ ℓ : Fin (n + 1),
            zabczykKernel (s : ℝ) n k ℓ *
              ∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n ℓ m * f ⟨n, m⟩ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ℓ _ ↦ (Finset.mul_sum _ _ _).symm
  continuousAt_zero' f := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hfin_f : {p : ZabczykIndex | ¬ ‖f p‖ < ε / 4}.Finite :=
      eventually_cofinite.mp
        (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite (ε / 4) (by positivity))
    let badBlocks : Set ℕ := Sigma.fst '' {p : ZabczykIndex | ¬ ‖f p‖ < ε / 4}
    have hbad_fin : badBlocks.Finite := hfin_f.image Sigma.fst
    let headSet : Set ZabczykIndex := {p : ZabczykIndex | p.1 ∈ badBlocks}
    have hhead_fin : headSet.Finite := by
      have heq : headSet = ⋃ n ∈ badBlocks, (fun k : Fin (n + 1) ↦ (⟨n, k⟩ : ZabczykIndex)) ''
          Set.univ := by
        ext ⟨n, k⟩
        simp [headSet]
      rw [heq]
      exact hbad_fin.biUnion fun n _ ↦ Set.toFinite _
    have hpt_cont (p : ZabczykIndex) :
        Continuous fun t : ℝ≥0 ↦ zabczykOp t f p := by
      rcases p with ⟨n, k⟩
      simp only [zabczykOp_apply]
      refine continuous_sum_finset Finset.univ fun m _ ↦ ?_
      dsimp only [zabczykKernel]
      split_ifs
      · fun_prop
      · exact continuous_const
    have hev_head : ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ p ∈ headSet, ‖zabczykOp t f p - f p‖ < ε / 2 := by
      refine hhead_fin.eventually_all.mpr fun p _ ↦ ?_
      have h0 : zabczykOp 0 f p = f p := by
        rcases p with ⟨n, k⟩
        simp [zabczykOp_apply]
      have hsub_cont : Continuous fun t : ℝ≥0 ↦ zabczykOp t f p - f p :=
        (hpt_cont p).sub continuous_const
      have ht := hsub_cont.tendsto 0
      rw [h0, sub_self] at ht
      exact (NormedAddGroup.tendsto_nhds_zero.mp ht) (ε / 2) (by positivity)
    have hev_exp : ∀ᶠ t : ℝ≥0 in 𝓝 0, Real.exp (t : ℝ) < 2 := by
      have hc : Continuous fun t : ℝ≥0 ↦ Real.exp (t : ℝ) :=
        Real.continuous_exp.comp NNReal.continuous_coe
      have ht := hc.tendsto 0
      simp only [NNReal.coe_zero, Real.exp_zero] at ht
      exact ht.eventually (gt_mem_nhds one_lt_two)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_head.and hev_exp)
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    obtain ⟨hhead_t, hexp_t⟩ := hδ ht
    rw [dist_eq_norm]
    have hzero_op : (zabczykOp 0).restrictScalars ℝ f = f := by
      ext ⟨n, k⟩
      simp [zabczykOp_apply]
    change ‖zabczykOp t f - (zabczykOp 0).restrictScalars ℝ f‖ < ε
    rw [hzero_op]
    refine ((ZeroAtInftyContinuousMap.norm_le (by linarith : 0 ≤ 3 * ε / 4)).mpr
      fun ⟨n, k⟩ ↦ ?_).trans_lt (by linarith)
    by_cases hmem : (⟨n, k⟩ : ZabczykIndex) ∈ headSet
    · exact (hhead_t ⟨n, k⟩ hmem).le.trans (by linarith)
    · have hall_tail (m : Fin (n + 1)) : ‖f ⟨n, m⟩‖ < ε / 4 := by
        by_contra hm_ge
        exact hmem ⟨⟨n, m⟩, hm_ge, rfl⟩
      change ‖zabczykOp t f ⟨n, k⟩ - f ⟨n, k⟩‖ ≤ 3 * ε / 4
      calc ‖zabczykOp t f ⟨n, k⟩ - f ⟨n, k⟩‖
          ≤ ‖zabczykOp t f ⟨n, k⟩‖ + ‖f ⟨n, k⟩‖ := norm_sub_le _ _
        _ ≤ Real.exp (t : ℝ) * (ε / 4) + ε / 4 := by
            refine add_le_add ?_ (hall_tail k).le
            rw [zabczykOp_apply]
            calc ‖∑ m : Fin (n + 1), zabczykKernel (t : ℝ) n k m * f ⟨n, m⟩‖
                ≤ ∑ m : Fin (n + 1), ‖zabczykKernel (t : ℝ) n k m‖ * ‖f ⟨n, m⟩‖ := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
                  rw [norm_mul]
              _ ≤ ∑ m : Fin (n + 1), ‖zabczykKernel (t : ℝ) n k m‖ * (ε / 4) :=
                  Finset.sum_le_sum fun m _ ↦
                    mul_le_mul_of_nonneg_left (hall_tail m).le (norm_nonneg _)
              _ = (∑ m : Fin (n + 1), ‖zabczykKernel (t : ℝ) n k m‖) * (ε / 4) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ Real.exp (t : ℝ) * (ε / 4) :=
                  mul_le_mul_of_nonneg_right (sum_zabczykKernel_norm_le_exp t.2 n k)
                    (by positivity)
        _ ≤ 2 * (ε / 4) + ε / 4 :=
            add_le_add (mul_le_mul_of_nonneg_right hexp_t.le (by positivity)) le_rfl
        _ = 3 * ε / 4 := by ring

@[simp]
theorem zabczykSemigroup_apply (t : ℝ≥0) (f : C₀(ZabczykIndex, ℂ)) :
    zabczykSemigroup t f = zabczykOp t f := by
  rfl

theorem isComplexLinear_zabczykSemigroup : zabczykSemigroup.IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z f
  ext ⟨n, k⟩
  simp only [zabczykSemigroup_apply, zabczykOp_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

theorem not_isPositiveSemigroup_zabczykSemigroup : ¬ IsPositiveSemigroup zabczykSemigroup := by
  intro hpos
  let e₀ : C₀(ZabczykIndex, ℂ) := ZeroAtInftyContinuousMap.single ⟨0, 0⟩ 1
  have he₀_nn : 0 ≤ e₀ := by
    intro p
    by_cases h : p = ⟨0, 0⟩
    · subst h
      simp [e₀, ZeroAtInftyContinuousMap.single_eq_same]
    · simp [e₀, ZeroAtInftyContinuousMap.single_eq_of_ne h]
  let t₀ : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
  have hnn := hpos t₀ e₀ he₀_nn ⟨0, 0⟩
  have hexp_eq : Complex.exp (((((0 : ℕ) : ℝ) + 2) * (t₀ : ℝ) : ℝ) * Complex.I) = -1 := by
    have harg : (((((0 : ℕ) : ℝ) + 2) * (t₀ : ℝ) : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I := by
      change (((((0 : ℕ) : ℝ) + 2) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I = _
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have hval : zabczykSemigroup t₀ e₀ ⟨0, 0⟩ = -1 := by
    rw [zabczykSemigroup_apply, zabczykOp_apply, Fin.sum_univ_one]
    simp only [e₀, ZeroAtInftyContinuousMap.single_eq_same, mul_one, zabczykKernel, le_refl,
      ↓reduceIte, tsub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero,
      Complex.ofReal_one, hexp_eq]
  rw [hval] at hnn
  have hre : (0 : ℝ) ≤ (-1 : ℂ).re := (Complex.nonneg_iff.mp hnn).1
  norm_num at hre

theorem norm_zabczykSemigroup_eq_exp (t : ℝ≥0) :
    ‖zabczykSemigroup t‖ = Real.exp (t : ℝ) := by
  have hle : ‖zabczykSemigroup t‖ ≤ Real.exp (t : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun f ↦ ?_
    rw [zabczykSemigroup_apply]
    exact ((zabczykOp t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_zabczykOp_le t) (norm_nonneg f))
  refine le_antisymm hle ?_
  have hpart (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (t : ℝ) ^ j / (j.factorial : ℝ) ≤
      ‖zabczykSemigroup t‖ := by
    let b_n : C₀(ZabczykIndex, ℂ) :=
      { toFun p := if p.1 = n then 1 else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          rw [cocompact_eq_cofinite, NormedAddGroup.tendsto_nhds_zero]
          intro ε hε
          rw [eventually_cofinite]
          let S_n : Set ZabczykIndex :=
            (fun m : Fin (n + 1) ↦ (⟨n, m⟩ : ZabczykIndex)) '' Set.univ
          refine (Set.toFinite S_n).subset fun ⟨n', m'⟩ hbad ↦ ?_
          by_cases hn' : n' = n
          · subst hn'
            exact ⟨m', trivial, rfl⟩
          · exfalso
            simp only [Set.mem_ofPred, hn', ↓reduceIte, norm_zero, not_lt] at hbad
            linarith }
    have hbn_norm : ‖b_n‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun ⟨n', m'⟩ ↦ ?_
      change ‖if n' = n then (1 : ℂ) else 0‖ ≤ 1
      split_ifs <;> simp
    have heval : zabczykSemigroup t b_n ⟨n, 0⟩ =
        Complex.exp ((((n : ℝ) + 2) * (t : ℝ) : ℝ) * Complex.I) *
          ∑ j ∈ Finset.range (n + 1), (((t : ℝ) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
      rw [zabczykSemigroup_apply, zabczykOp_apply, Finset.mul_sum]
      refine Finset.sum_bij (fun (m : Fin (n + 1)) _ ↦ m.1)
        (fun m _ ↦ Finset.mem_range.mpr m.2)
        (fun m₁ _ m₂ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
        fun m _ ↦ ?_
      change zabczykKernel (t : ℝ) n 0 m * (if n = n then (1 : ℂ) else 0) = _
      simp [zabczykKernel]
    have hnorm_eval : ‖zabczykSemigroup t b_n ⟨n, 0⟩‖ =
        ∑ j ∈ Finset.range (n + 1), (t : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [heval, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)]
    calc ∑ j ∈ Finset.range (n + 1), (t : ℝ) ^ j / (j.factorial : ℝ)
        = ‖zabczykSemigroup t b_n ⟨n, 0⟩‖ := hnorm_eval.symm
      _ ≤ ‖zabczykSemigroup t b_n‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖zabczykSemigroup t‖ * ‖b_n‖ := (zabczykSemigroup t).le_opNorm b_n
      _ ≤ ‖zabczykSemigroup t‖ * 1 := mul_le_mul_of_nonneg_left hbn_norm (norm_nonneg _)
      _ = ‖zabczykSemigroup t‖ := mul_one _
  have htend_exp : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), (t : ℝ) ^ j / (j.factorial : ℝ))
      atTop (𝓝 (Real.exp (t : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsum := (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (t : ℝ)).hasSum.tendsto_sum_nat
    exact hsum.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto htend_exp (Eventually.of_forall hpart)

theorem growthBound_zabczykSemigroup : zabczykSemigroup.growthBound = 1 := by
  refine le_antisymm ?_ ?_
  · have hb : zabczykSemigroup.HasGrowthBound 1 1 :=
      zabczykSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ by
        rw [zabczykSemigroup.realOperator_def, norm_zabczykSemigroup_eq_exp,
          Real.coe_toNNReal t ht, one_mul, one_mul]
    exact zabczykSemigroup.growthBound_le_of_hasGrowthBound hb
  · rw [zabczykSemigroup.growthBound_def]
    refine le_sInf ?_
    rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
    dsimp only
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    by_contra! hlt
    set t : ℝ := (max 0 (Real.log (M + 1))) / (1 - ω) + 1
    have hsub_pos : 0 < 1 - ω := sub_pos.mpr hlt
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have h1_sub : Real.log (M + 1) < (1 - ω) * t := by
      have hge : Real.log (M + 1) ≤ max 0 (Real.log (M + 1)) := le_max_right _ _
      have hmul_eq : (1 - ω) * t = max 0 (Real.log (M + 1)) + (1 - ω) := by
        dsimp only [t]
        field_simp [hsub_pos.ne']
      linarith
    have hM_lt : M * Real.exp (ω * t) < Real.exp t := by
      have hMp : 0 < M + 1 := by positivity [hb.one_le]
      have hexp_lt : M + 1 < Real.exp ((1 - ω) * t) := by
        rw [← Real.exp_log hMp]
        exact Real.exp_lt_exp.mpr h1_sub
      have hprod : Real.exp ((1 - ω) * t) * Real.exp (ω * t) = Real.exp t := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hmul := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (ω * t))
      rw [hprod] at hmul
      linarith [Real.exp_pos (ω * t)]
    have hbound := hb.bound t ht_pos.le
    rw [zabczykSemigroup.realOperator_def, norm_zabczykSemigroup_eq_exp,
      Real.coe_toNNReal t ht_pos.le] at hbound
    linarith

private lemma hasDerivAt_zabczykKernel (s : ℝ) (n : ℕ) (k m : Fin (n + 1)) :
    HasDerivAt (fun u : ℝ ↦ zabczykKernel u n k m)
      (((((n : ℝ) + 2) : ℂ) * Complex.I) * zabczykKernel s n k m +
        if hkm : k.1 < m.1 then zabczykKernel s n k ⟨m.1 - 1, by omega⟩ else 0) s := by
  by_cases hle : k.1 ≤ m.1
  · set c : ℂ := (((n : ℝ) + 2) : ℂ) * Complex.I
    have hexp_eq (u : ℝ) :
        Complex.exp ((((n : ℝ) + 2) * u : ℝ) * Complex.I) = Complex.exp (c * (u : ℂ)) := by
      congr 1
      dsimp only [c]
      push_cast
      ring
    have hfn : (fun u : ℝ ↦ zabczykKernel u n k m) =
        fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) *
          (((u ^ (m.1 - k.1) / ((m.1 - k.1).factorial : ℝ)) : ℝ) : ℂ) := by
      ext u
      simp only [zabczykKernel, hle, ↓reduceIte, hexp_eq]
    rw [hfn]
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
        (c * Complex.exp (c * (s : ℂ))) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c s := by
        simpa [mul_one] using Complex.ofRealCLM.hasDerivAt (x := s) |>.const_mul c
      simpa [mul_comm] using h1.cexp
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hnot_lt : ¬ k.1 < m.1 := by omega
      have hd0 : m.1 - k.1 = 0 := by omega
      simp only [zabczykKernel, hle, ↓reduceIte, hnot_lt, ↓reduceDIte, add_zero, hexp_eq, hd0,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, mul_one]
      exact hd_exp
    · have hkl_pred : k.1 ≤ m.1 - 1 := by omega
      let p : ℕ := m.1 - 1 - k.1
      have hmk_eq : m.1 - k.1 = p + 1 := by dsimp only [p]; omega
      simp only [zabczykKernel, hle, ↓reduceIte, hlt, ↓reduceDIte, hkl_pred, hexp_eq]
      change HasDerivAt
          (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) *
            (((u ^ (m.1 - k.1) / ((m.1 - k.1).factorial : ℝ)) : ℝ) : ℂ))
          (c * (Complex.exp (c * (s : ℂ)) *
              (((s ^ (m.1 - k.1) / ((m.1 - k.1).factorial : ℝ)) : ℝ) : ℂ)) +
            Complex.exp (c * (s : ℂ)) *
              (((s ^ p / (p.factorial : ℝ)) : ℝ) : ℂ)) s
      rw [hmk_eq]
      have hd_poly : HasDerivAt
          (fun u : ℝ ↦ (((u ^ (p + 1) / ((p + 1).factorial : ℝ)) : ℝ) : ℂ))
          (((s ^ p / (p.factorial : ℝ)) : ℝ) : ℂ) s := by
        have hr : HasDerivAt (fun u : ℝ ↦ u ^ (p + 1) / ((p + 1).factorial : ℝ))
            (s ^ p / (p.factorial : ℝ)) s := by
          have hp1 := (hasDerivAt_pow (p + 1) s).div_const ((p + 1).factorial : ℝ)
          refine hp1.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hne : (p : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
          simp only [add_tsub_cancel_right]
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hr
      refine (hd_exp.mul hd_poly).congr_deriv ?_
      ring
  · have hlt_false : ¬ k.1 < m.1 := by omega
    have hfn : (fun u : ℝ ↦ zabczykKernel u n k m) = fun _ ↦ 0 := by
      ext u
      simp [zabczykKernel, hle]
    rw [hfn]
    simp only [zabczykKernel, hle, ↓reduceIte, hlt_false, ↓reduceDIte, mul_zero, add_zero]
    exact hasDerivAt_const s 0

private lemma hasDerivAt_zabczykOrbit_coord (s : ℝ) (g : ZabczykIndex → ℂ) (n : ℕ)
    (k : Fin (n + 1)) :
    HasDerivAt (fun u : ℝ ↦ ∑ m : Fin (n + 1), zabczykKernel u n k m * g ⟨n, m⟩)
      (∑ ℓ : Fin (n + 1), zabczykKernel s n k ℓ * zabczykBlockGen g ⟨n, ℓ⟩) s := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (m : Fin (n + 1)) _ ↦
    (hasDerivAt_zabczykKernel s n k m).mul_const (g ⟨n, m⟩)
  refine hsum.congr_deriv ?_
  have hlhs : (∑ m : Fin (n + 1),
        (((((n : ℝ) + 2) : ℂ) * Complex.I) * zabczykKernel s n k m +
          if hkm : k.1 < m.1 then zabczykKernel s n k ⟨m.1 - 1, by omega⟩ else 0) *
          g ⟨n, m⟩) =
      (∑ m : Fin (n + 1),
        ((((n : ℝ) + 2) : ℂ) * Complex.I) * zabczykKernel s n k m * g ⟨n, m⟩) +
      ∑ m : Fin (n + 1),
        (if hkm : k.1 < m.1 then zabczykKernel s n k ⟨m.1 - 1, by omega⟩ else 0) *
          g ⟨n, m⟩ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ add_mul _ _ _
  have hrhs : (∑ ℓ : Fin (n + 1), zabczykKernel s n k ℓ * zabczykBlockGen g ⟨n, ℓ⟩) =
      (∑ ℓ : Fin (n + 1),
        zabczykKernel s n k ℓ * (((((n : ℝ) + 2) : ℂ) * Complex.I) * g ⟨n, ℓ⟩)) +
      ∑ ℓ : Fin (n + 1),
        zabczykKernel s n k ℓ *
          (if hℓ : ℓ.1 + 1 < n + 1 then g ⟨n, ⟨ℓ.1 + 1, hℓ⟩⟩ else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ mul_add _ _ _
  rw [hlhs, hrhs]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  · let S_right : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ k.1 < m.1
    let S_left : Finset (Fin (n + 1)) := Finset.univ.filter fun ℓ ↦ k.1 ≤ ℓ.1 ∧ ℓ.1 + 1 < n + 1
    have hr_eq : (∑ m : Fin (n + 1),
          (if hkm : k.1 < m.1 then zabczykKernel s n k ⟨m.1 - 1, by omega⟩ else 0) * g ⟨n, m⟩) =
        ∑ m ∈ S_right,
          (if hkm : k.1 < m.1 then zabczykKernel s n k ⟨m.1 - 1, by omega⟩ else 0) * g ⟨n, m⟩ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      have hkm : ¬ k.1 < m.1 := fun h ↦ hnot ⟨Finset.mem_univ _, h⟩
      simp [hkm]
    have hl_eq : (∑ ℓ : Fin (n + 1),
          zabczykKernel s n k ℓ *
            (if hℓ : ℓ.1 + 1 < n + 1 then g ⟨n, ⟨ℓ.1 + 1, hℓ⟩⟩ else 0)) =
        ∑ ℓ ∈ S_left,
          zabczykKernel s n k ℓ *
            (if hℓ : ℓ.1 + 1 < n + 1 then g ⟨n, ⟨ℓ.1 + 1, hℓ⟩⟩ else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      by_cases hkℓ : k.1 ≤ ℓ.1
      · have hℓn : ¬ ℓ.1 + 1 < n + 1 := fun h ↦ hnot ⟨Finset.mem_univ _, hkℓ, h⟩
        simp [hℓn]
      · simp [zabczykKernel, hkℓ]
    rw [hr_eq, hl_eq]
    refine Finset.sum_bij
      (fun m hm ↦ ⟨m.1 - 1, by have := (Finset.mem_filter.mp hm).2; omega⟩)
      (fun m hm ↦ ?_)
      (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
      (fun ℓ hℓ ↦ ?_)
      (fun m hm ↦ ?_)
    · have hkm := (Finset.mem_filter.mp hm).2
      have hm_lt : m.1 < n + 1 := m.2
      simp only [S_left, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega⟩
    · have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · obtain ⟨_, hkℓ, hℓn⟩ := Finset.mem_filter.mp hℓ
      refine ⟨⟨ℓ.1 + 1, hℓn⟩, ?_, ?_⟩
      · simp only [S_right, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · exact Fin.ext (by dsimp only; omega)
    · have hkm := (Finset.mem_filter.mp hm).2
      have hpred_succ : m.1 - 1 + 1 < n + 1 := by have := m.2; omega
      simp only [hkm, hpred_succ, ↓reduceDIte]
      have hm_eq : (⟨m.1 - 1 + 1, hpred_succ⟩ : Fin (n + 1)) = m :=
        Fin.ext (by dsimp only; omega)
      rw [hm_eq]

/-- Block-diagonal resolvent kernel
$R_n(\lambda)_{k, m} = (\lambda - \mathrm{i}(n + 2))^{-(m - k + 1)}$ ($k \le m$) on
$\mathrm{Fin}(n + 1)$. -/
def zabczykResKernel (lam : ℂ) (n : ℕ) (k m : Fin (n + 1)) : ℂ :=
  if k.1 ≤ m.1 then ((lam - (((n : ℝ) + 2 : ℂ) * Complex.I)) ^ (m.1 - k.1 + 1))⁻¹ else 0

private lemma norm_sub_zabczykFreq_ge_re (lam : ℂ) (n : ℕ) :
    |lam.re| ≤ ‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ := by
  have hre : (lam - (((n : ℝ) + 2 : ℂ) * Complex.I)).re = lam.re := by simp
  rw [← hre]
  exact Complex.abs_re_le_norm _

private lemma norm_sub_zabczykFreq_ge_two (lam : ℂ) {n : ℕ}
    (hn : Nat.ceil |lam.im| + 2 ≤ n) :
    2 ≤ ‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ := by
  have him : (lam - (((n : ℝ) + 2 : ℂ) * Complex.I)).im = lam.im - ((n : ℝ) + 2) := by simp
  have hceil : |lam.im| ≤ (Nat.ceil |lam.im| : ℝ) := Nat.le_ceil |lam.im|
  have hn_real : (Nat.ceil |lam.im| : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hle_im : lam.im ≤ |lam.im| := le_abs_self lam.im
  have habs_ge : 2 ≤ |lam.im - ((n : ℝ) + 2)| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  calc (2 : ℝ) ≤ |(lam - (((n : ℝ) + 2 : ℂ) * Complex.I)).im| := by rwa [him]
    _ ≤ ‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _

private lemma sum_inv_two_pow_succ_le_one (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 1))⁻¹ ≤ 1 := by
  induction N with
  | zero => simp
  | succ N _ =>
    suffices heq : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (j + 1))⁻¹ = 1 - ((2 : ℝ) ^ m)⁻¹ by
      rw [heq (N + 1)]
      have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (N + 1))⁻¹ := by positivity
      linarith
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, pow_succ]
      ring

private lemma sum_zabczykResKernel_norm_le_one_of_large {lam : ℂ} {n : ℕ}
    (hn : Nat.ceil |lam.im| + 2 ≤ n) (k : Fin (n + 1)) :
    ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ ≤ 1 := by
  have hz2 : 2 ≤ ‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ := norm_sub_zabczykFreq_ge_two lam hn
  have hle_range : ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ ≤
      ∑ j ∈ Finset.range (n + 1), ((2 : ℝ) ^ (j + 1))⁻¹ := by
    let f_term : ℕ → ℝ := fun j ↦ ((2 : ℝ) ^ (j + 1))⁻¹
    have hpt_le : ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ ≤
        ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k.1 ≤ m.1), f_term (m.1 - k.1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      dsimp only [zabczykResKernel, f_term]
      split_ifs with hkm
      · rw [norm_inv, norm_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two hz2 _)
      · exact norm_zero.le
    exact hpt_le.trans (sum_filter_le_range_sub k f_term fun j ↦ by dsimp only [f_term]; positivity)
  exact hle_range.trans (sum_inv_two_pow_succ_le_one (n + 1))

/-- Uniform row-sum upper bound across all blocks for the resolvent kernel of Zabczyk's operator
at a spectral parameter $\lambda \notin \mathrm{i}(\mathbb{N} + 2)$. -/
def zabczykResBound (lam : ℂ) : ℝ :=
  1 + ∑ n ∈ Finset.range (Nat.ceil |lam.im| + 2),
    ∑ j ∈ Finset.range (n + 1), (‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹

lemma sum_zabczykResKernel_norm_le_bound (lam : ℂ) (n : ℕ) (k : Fin (n + 1)) :
    ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ ≤ zabczykResBound lam := by
  rcases le_or_gt (Nat.ceil |lam.im| + 2) n with hn | hn
  · refine (sum_zabczykResKernel_norm_le_one_of_large hn k).trans ?_
    dsimp only [zabczykResBound]
    have hnn : 0 ≤ ∑ n' ∈ Finset.range (Nat.ceil |lam.im| + 2),
        ∑ j ∈ Finset.range (n' + 1), (‖lam - (((n' : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  · have hle_n : ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ ≤
        ∑ j ∈ Finset.range (n + 1), (‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹ := by
      let f_term : ℕ → ℝ := fun j ↦ (‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹
      have hrew : ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ =
          ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k.1 ≤ m.1), f_term (m.1 - k.1) := by
        have hpt (m : Fin (n + 1)) : ‖zabczykResKernel lam n k m‖ =
            if k.1 ≤ m.1 then f_term (m.1 - k.1) else 0 := by
          dsimp only [zabczykResKernel, f_term]
          split_ifs <;> simp
        simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [hrew]
      exact sum_filter_le_range_sub k f_term fun j ↦ by dsimp only [f_term]; positivity
    have hmem_sum :
        ∑ j ∈ Finset.range (n + 1), (‖lam - (((n : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹ ≤
          ∑ n' ∈ Finset.range (Nat.ceil |lam.im| + 2),
            ∑ j ∈ Finset.range (n' + 1),
              (‖lam - (((n' : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹ :=
      Finset.single_le_sum
        (f := fun n' ↦ ∑ j ∈ Finset.range (n' + 1),
          (‖lam - (((n' : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr hn)
    dsimp only [zabczykResBound]
    linarith

lemma tendsto_zabczykResFun_cofinite (lam : ℂ) (f : C₀(ZabczykIndex, ℂ)) :
    Tendsto
      (fun p : ZabczykIndex ↦ ∑ m : Fin (p.1 + 1), zabczykResKernel lam p.1 p.2 m * f ⟨p.1, m⟩)
      cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  rw [eventually_cofinite]
  set δ : ℝ := ε / (zabczykResBound lam)
  have hB_pos : 0 < zabczykResBound lam := by
    dsimp only [zabczykResBound]
    have hnn : 0 ≤ ∑ n' ∈ Finset.range (Nat.ceil |lam.im| + 2),
        ∑ j ∈ Finset.range (n' + 1), (‖lam - (((n' : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hδ_pos : 0 < δ := div_pos hε hB_pos
  have hfin_f : {p : ZabczykIndex | ¬ ‖f p‖ < δ / 2}.Finite :=
    eventually_cofinite.mp
      (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite _ (half_pos hδ_pos))
  let badBlocks : Set ℕ := Sigma.fst '' {p : ZabczykIndex | ¬ ‖f p‖ < δ / 2}
  have hbad_fin : badBlocks.Finite := hfin_f.image Sigma.fst
  let badAll : Set ZabczykIndex := {p : ZabczykIndex | p.1 ∈ badBlocks}
  have hbadAll_fin : badAll.Finite := by
    have heq : badAll = ⋃ n ∈ badBlocks, (fun k : Fin (n + 1) ↦ (⟨n, k⟩ : ZabczykIndex)) ''
        Set.univ := by
      ext ⟨n, k⟩
      simp [badAll]
    rw [heq]
    exact hbad_fin.biUnion fun n _ ↦ Set.toFinite _
  refine hbadAll_fin.subset fun ⟨n, k⟩ hnk ↦ ?_
  by_contra hnot_bad
  have hall_small (m : Fin (n + 1)) : ‖f ⟨n, m⟩‖ < δ / 2 := by
    by_contra hm_ge
    exact hnot_bad ⟨⟨n, m⟩, hm_ge, rfl⟩
  have hnorm_lt : ‖∑ m : Fin (n + 1), zabczykResKernel lam n k m * f ⟨n, m⟩‖ < ε := by
    calc ‖∑ m : Fin (n + 1), zabczykResKernel lam n k m * f ⟨n, m⟩‖
        ≤ ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ * ‖f ⟨n, m⟩‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
      _ ≤ ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ * (δ / 2) :=
          Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hall_small m).le (norm_nonneg _)
      _ = (∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖) * (δ / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ zabczykResBound lam * (δ / 2) :=
          mul_le_mul_of_nonneg_right (sum_zabczykResKernel_norm_le_bound lam n k) (by positivity)
      _ = ε / 2 := by
          dsimp only [δ]
          field_simp [hB_pos.ne']
      _ < ε := half_lt_self hε
  exact hnk hnorm_lt

/-- Explicit bounded candidate resolvent $R_\lambda$ on $C_0(\mathrm{ZabczykIndex}, \mathbb{C})$. -/
def zabczykResolventCLM (lam : ℂ) : C₀(ZabczykIndex, ℂ) →L[ℂ] C₀(ZabczykIndex, ℂ) :=
  let L : C₀(ZabczykIndex, ℂ) →ₗ[ℂ] C₀(ZabczykIndex, ℂ) :=
    { toFun f :=
        { toFun p := ∑ m : Fin (p.1 + 1), zabczykResKernel lam p.1 p.2 m * f ⟨p.1, m⟩
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [cocompact_eq_cofinite]
            exact tendsto_zabczykResFun_cofinite lam f }
      map_add' f g := by
        ext ⟨n, k⟩
        change (∑ m : Fin (n + 1), zabczykResKernel lam n k m * (f ⟨n, m⟩ + g ⟨n, m⟩)) =
          (∑ m : Fin (n + 1), zabczykResKernel lam n k m * f ⟨n, m⟩) +
            ∑ m : Fin (n + 1), zabczykResKernel lam n k m * g ⟨n, m⟩
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' c f := by
        ext ⟨n, k⟩
        change (∑ m : Fin (n + 1), zabczykResKernel lam n k m * (c * f ⟨n, m⟩)) =
          c * ∑ m : Fin (n + 1), zabczykResKernel lam n k m * f ⟨n, m⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring }
  LinearMap.mkContinuous L (zabczykResBound lam) fun f ↦ by
    have hB_nn : 0 ≤ zabczykResBound lam := by
      dsimp only [zabczykResBound]
      have hnn : 0 ≤ ∑ n' ∈ Finset.range (Nat.ceil |lam.im| + 2),
          ∑ j ∈ Finset.range (n' + 1),
            (‖lam - (((n' : ℝ) + 2 : ℂ) * Complex.I)‖ ^ (j + 1))⁻¹ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    refine (ZeroAtInftyContinuousMap.norm_le (f := L f)
      (mul_nonneg hB_nn (norm_nonneg f))).mpr fun ⟨n, k⟩ ↦ ?_
    change ‖∑ m : Fin (n + 1), zabczykResKernel lam n k m * f ⟨n, m⟩‖ ≤
      zabczykResBound lam * ‖f‖
    calc ‖∑ m : Fin (n + 1), zabczykResKernel lam n k m * f ⟨n, m⟩‖
        ≤ ∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖ * ‖f‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm f ⟨n, m⟩)
            (norm_nonneg _)
      _ = (∑ m : Fin (n + 1), ‖zabczykResKernel lam n k m‖) * ‖f‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ zabczykResBound lam * ‖f‖ :=
          mul_le_mul_of_nonneg_right (sum_zabczykResKernel_norm_le_bound lam n k) (norm_nonneg f)

@[simp]
theorem zabczykResolventCLM_apply (lam : ℂ) (f : C₀(ZabczykIndex, ℂ)) (n : ℕ) (k : Fin (n + 1)) :
    zabczykResolventCLM lam f ⟨n, k⟩ =
      ∑ m : Fin (n + 1), zabczykResKernel lam n k m * f ⟨n, m⟩ := by
  rfl

private lemma zabczykBlock_right_inv {lam : ℂ} (hlam : 0 < lam.re) (f : C₀(ZabczykIndex, ℂ))
    (n : ℕ) (k : Fin (n + 1)) :
    zabczykBlockGen (zabczykResolventCLM lam f) ⟨n, k⟩ =
      lam * zabczykResolventCLM lam f ⟨n, k⟩ - f ⟨n, k⟩ := by
  set z : ℂ := lam - (((n : ℝ) + 2 : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hge := norm_sub_zabczykFreq_ge_re lam n
    have hz_zero : lam - (((n : ℝ) + 2 : ℂ) * Complex.I) = 0 := hz0
    rw [hz_zero, norm_zero] at hge
    linarith [abs_of_pos hlam]
  suffices hsub : z * zabczykResolventCLM lam f ⟨n, k⟩ -
      (if hk : k.1 + 1 < n + 1 then zabczykResolventCLM lam f ⟨n, ⟨k.1 + 1, hk⟩⟩ else 0) =
      f ⟨n, k⟩ by
    dsimp only [zabczykBlockGen]
    have hlam_eq : (((n : ℝ) + 2 : ℂ) * Complex.I) = lam - z := by dsimp only [z]; ring
    rw [hlam_eq]
    linear_combination -hsub
  rw [zabczykResolventCLM_apply, Finset.mul_sum]
  by_cases hk : k.1 + 1 < n + 1
  · simp only [hk, ↓reduceDIte]
    rw [zabczykResolventCLM_apply, ← Finset.sum_sub_distrib]
    have hterm (m : Fin (n + 1)) :
        z * (zabczykResKernel lam n k m * f ⟨n, m⟩) -
          zabczykResKernel lam n ⟨k.1 + 1, hk⟩ m * f ⟨n, m⟩ =
          if m = k then f ⟨n, k⟩ else 0 := by
      dsimp only [zabczykResKernel]
      change z * ((if k.1 ≤ m.1 then (z ^ (m.1 - k.1 + 1))⁻¹ else 0) * f ⟨n, m⟩) -
          (if k.1 + 1 ≤ m.1 then (z ^ (m.1 - (k.1 + 1) + 1))⁻¹ else 0) * f ⟨n, m⟩ = _
      rcases lt_trichotomy m.1 k.1 with hlt | heq | hgt
      · have h1 : ¬ k.1 ≤ m.1 := by omega
        have h2 : ¬ k.1 + 1 ≤ m.1 := by omega
        have hne : m ≠ k := fun h ↦ hlt.ne (congrArg Fin.val h)
        simp [h1, h2, hne]
      · have hmk : m = k := Fin.ext heq
        subst hmk
        have h2 : ¬ m.1 + 1 ≤ m.1 := by omega
        simp [h2, ← mul_assoc, mul_inv_cancel₀ hz_ne]
      · have h1 : k.1 ≤ m.1 := by omega
        have h2 : k.1 + 1 ≤ m.1 := by omega
        have hne : m ≠ k := fun h ↦ hgt.ne' (congrArg Fin.val h)
        have hexp : m.1 - k.1 + 1 = (m.1 - (k.1 + 1) + 1) + 1 := by omega
        simp only [h1, h2, hne, ↓reduceIte]
        rw [hexp, pow_succ', mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hz_ne,
          one_mul, sub_self]
    simp_rw [hterm]
    simp
  · simp only [hk, ↓reduceDIte, sub_zero]
    have hkn : k.1 = n := by have := k.2; omega
    have hterm (m : Fin (n + 1)) :
        z * (zabczykResKernel lam n k m * f ⟨n, m⟩) = if m = k then f ⟨n, k⟩ else 0 := by
      dsimp only [zabczykResKernel]
      change z * ((if k.1 ≤ m.1 then (z ^ (m.1 - k.1 + 1))⁻¹ else 0) * f ⟨n, m⟩) = _
      by_cases hmk : m = k
      · subst hmk
        simp [← mul_assoc, mul_inv_cancel₀ hz_ne]
      · have hlt : m.1 < k.1 := by
          have hne_val : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
          have hm_lt : m.1 < n + 1 := m.2
          omega
        have hnot : ¬ k.1 ≤ m.1 := by omega
        simp [hnot, hmk]
    simp_rw [hterm]
    simp

private lemma zabczykBlock_left_inv {lam : ℂ} (hlam : 0 < lam.re) (g : ZabczykIndex → ℂ)
    (n : ℕ) (k : Fin (n + 1)) :
    ∑ m : Fin (n + 1), zabczykResKernel lam n k m *
        (lam * g ⟨n, m⟩ - zabczykBlockGen g ⟨n, m⟩) = g ⟨n, k⟩ := by
  set z : ℂ := lam - (((n : ℝ) + 2 : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hge := norm_sub_zabczykFreq_ge_re lam n
    have hz_zero : lam - (((n : ℝ) + 2 : ℂ) * Complex.I) = 0 := hz0
    rw [hz_zero, norm_zero] at hge
    linarith [abs_of_pos hlam]
  have hrhs (m : Fin (n + 1)) :
      lam * g ⟨n, m⟩ - zabczykBlockGen g ⟨n, m⟩ =
        z * g ⟨n, m⟩ - if hm : m.1 + 1 < n + 1 then g ⟨n, ⟨m.1 + 1, hm⟩⟩ else 0 := by
    dsimp only [zabczykBlockGen, z]
    ring
  simp_rw [hrhs, mul_sub, Finset.sum_sub_distrib]
  let S_gt : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ k.1 < m.1
  have hsum1 : ∑ m : Fin (n + 1), zabczykResKernel lam n k m * (z * g ⟨n, m⟩) =
      g ⟨n, k⟩ + ∑ m ∈ S_gt, (z ^ (m.1 - k.1))⁻¹ * g ⟨n, m⟩ := by
    have hpt (m : Fin (n + 1)) : zabczykResKernel lam n k m * (z * g ⟨n, m⟩) =
        (if m = k then g ⟨n, k⟩ else 0) +
          if k.1 < m.1 then (z ^ (m.1 - k.1))⁻¹ * g ⟨n, m⟩ else 0 := by
      dsimp only [zabczykResKernel]
      change (if k.1 ≤ m.1 then (z ^ (m.1 - k.1 + 1))⁻¹ else 0) * (z * g ⟨n, m⟩) = _
      rcases lt_trichotomy m.1 k.1 with hlt | heq | hgt
      · have h1 : ¬ k.1 ≤ m.1 := by omega
        have h2 : ¬ k.1 < m.1 := by omega
        have hne : m ≠ k := fun h ↦ hlt.ne (congrArg Fin.val h)
        simp [h1, h2, hne]
      · have hmk : m = k := Fin.ext heq
        subst hmk
        simp [inv_mul_cancel₀ hz_ne, ← mul_assoc]
      · have h1 : k.1 ≤ m.1 := by omega
        have hne : m ≠ k := fun h ↦ hgt.ne' (congrArg Fin.val h)
        simp only [h1, hne, hgt, ↓reduceIte, zero_add]
        rw [pow_succ, mul_inv, mul_assoc ((z ^ _)⁻¹), ← mul_assoc z⁻¹,
          inv_mul_cancel₀ hz_ne, one_mul]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hsum2 : ∑ m : Fin (n + 1), zabczykResKernel lam n k m *
        (if hm : m.1 + 1 < n + 1 then g ⟨n, ⟨m.1 + 1, hm⟩⟩ else 0) =
      ∑ m' ∈ S_gt, (z ^ (m'.1 - k.1))⁻¹ * g ⟨n, m'⟩ := by
    let S_src : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ k.1 ≤ m.1 ∧ m.1 + 1 < n + 1
    have hres_src : ∑ m : Fin (n + 1), zabczykResKernel lam n k m *
          (if hm : m.1 + 1 < n + 1 then g ⟨n, ⟨m.1 + 1, hm⟩⟩ else 0) =
        ∑ m ∈ S_src, zabczykResKernel lam n k m *
          (if hm : m.1 + 1 < n + 1 then g ⟨n, ⟨m.1 + 1, hm⟩⟩ else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hnot ↦ ?_
      rw [Finset.mem_filter] at hnot
      by_cases hkm : k.1 ≤ m.1
      · have hmn : ¬ m.1 + 1 < n + 1 := fun h ↦ hnot ⟨Finset.mem_univ _, hkm, h⟩
        simp [hmn]
      · simp [zabczykResKernel, hkm]
    rw [hres_src]
    refine Finset.sum_bij
      (fun m hm ↦ ⟨m.1 + 1, (Finset.mem_filter.mp hm).2.2⟩)
      (fun m hm ↦ ?_)
      (fun m₁ _ m₂ _ heq ↦ ?_)
      (fun m' hm' ↦ ?_)
      (fun m hm ↦ ?_)
    · obtain ⟨_, hkm, _⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · have hkm' := (Finset.mem_filter.mp hm').2
      have hm'_lt : m'.1 < n + 1 := m'.2
      refine ⟨⟨m'.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [S_src, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega⟩
      · exact Fin.ext (by dsimp only; omega)
    · obtain ⟨_, hkm, hmn⟩ := Finset.mem_filter.mp hm
      simp only [hmn, ↓reduceDIte, zabczykResKernel]
      change (if k.1 ≤ m.1 then (z ^ (m.1 - k.1 + 1))⁻¹ else 0) * g ⟨n, ⟨m.1 + 1, hmn⟩⟩ =
        (z ^ (m.1 + 1 - k.1))⁻¹ * g ⟨n, ⟨m.1 + 1, hmn⟩⟩
      simp only [hkm, ↓reduceIte]
      have hexp : m.1 - k.1 + 1 = m.1 + 1 - k.1 := by omega
      rw [hexp]
  rw [hsum1, hsum2, add_sub_cancel_right]

private lemma isResolventAt_zabczyk {lam : ℂ} (hlam : 0 < lam.re) :
    LinearPMap.IsResolventAt
      (zabczykSemigroup.complexGenerator isComplexLinear_zabczykSemigroup)
      lam (zabczykResolventCLM lam) := by
  set S := zabczykSemigroup
  set hS := isComplexLinear_zabczykSemigroup
  set A := S.complexGenerator hS
  have hgen_right (f : C₀(ZabczykIndex, ℂ)) :
      ∃ hg : zabczykResolventCLM lam f ∈ A.domain,
        A ⟨zabczykResolventCLM lam f, hg⟩ = lam • zabczykResolventCLM lam f - f := by
    let g : C₀(ZabczykIndex, ℂ) := zabczykResolventCLM lam f
    let w : C₀(ZabczykIndex, ℂ) := lam • g - f
    refine mem_complexGenerator_domain_and_apply_of_orbit_sub_eq_integral hS fun h hh ↦ ?_
    ext p
    rcases p with ⟨n, k⟩
    have hw_eq (ℓ : Fin (n + 1)) : zabczykBlockGen g ⟨n, ℓ⟩ = w ⟨n, ℓ⟩ :=
      zabczykBlock_right_inv hlam f n ℓ
    have hcont_w : Continuous fun s : ℝ ↦ S.realOperator s w := S.continuous_realOperator_apply w
    have hev := (zeroAtInftyEvalCLM ⟨n, k⟩).intervalIntegral_comp_comm
      (hcont_w.intervalIntegrable (μ := volume) 0 h)
    simp only [zeroAtInftyEvalCLM_apply] at hev
    rw [← hev]
    let F : ℝ → ℂ := fun u ↦ ∑ m : Fin (n + 1), zabczykKernel u n k m * g ⟨n, m⟩
    have hF_deriv : ∀ u ∈ Set.uIcc 0 h,
        HasDerivAt F (∑ ℓ : Fin (n + 1), zabczykKernel u n k ℓ * w ⟨n, ℓ⟩) u := by
      intro u _
      simpa only [hw_eq] using hasDerivAt_zabczykOrbit_coord u g n k
    have hF_int : IntervalIntegrable
        (fun u : ℝ ↦ ∑ ℓ : Fin (n + 1), zabczykKernel u n k ℓ * w ⟨n, ℓ⟩) volume 0 h := by
      refine Continuous.intervalIntegrable ?_ 0 h
      refine continuous_sum_finset Finset.univ fun ℓ _ ↦ ?_
      dsimp only [zabczykKernel]
      split_ifs
      · fun_prop
      · exact continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
    have hint_congr : ∫ s in (0 : ℝ)..h, S.realOperator s w ⟨n, k⟩ =
        ∫ u in (0 : ℝ)..h, ∑ ℓ : Fin (n + 1), zabczykKernel u n k ℓ * w ⟨n, ℓ⟩ := by
      rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [S.realOperator_def, zabczykSemigroup_apply, zabczykOp_apply,
        Real.coe_toNNReal u hu.1.le]
    have hFh : F h = S.realOperator h g ⟨n, k⟩ := by
      rw [S.realOperator_def, zabczykSemigroup_apply, zabczykOp_apply, Real.coe_toNNReal h hh.le]
    have hF0 : F 0 = g ⟨n, k⟩ := by simp [F]
    change S.realOperator h g ⟨n, k⟩ - g ⟨n, k⟩ = _
    rw [hint_congr, hftc, hFh, hF0]
  refine ⟨fun f ↦ (hgen_right f).choose, fun f ↦ ?_, fun u ↦ ?_⟩
  · rw [(hgen_right f).choose_spec]
    abel
  · -- Left inverse via `zabczykBlock_left_inv`:
    let u₀ : C₀(ZabczykIndex, ℂ) := u.1
    have hu_dom : u₀ ∈ S.domain := by
      have h1 : u₀ ∈ A.domain := u.2
      rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS] at h1
    have hAu_eq (n : ℕ) (m : Fin (n + 1)) :
        (A u) ⟨n, m⟩ = zabczykBlockGen (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩ := by
      have hgen_lim := S.generator_tendsto (⟨(u : C₀(ZabczykIndex, ℂ)), hu_dom⟩ : S.domain)
      have hev_lim : Tendsto
          (fun h : ℝ ↦ (1 / h) • (S.realOperator h (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩ -
            (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩))
          (𝓝[>] 0) (𝓝 ((A u) ⟨n, m⟩)) := by
        have h1 := ((zeroAtInftyEvalCLM ⟨n, m⟩).continuous.tendsto _).comp hgen_lim
        have hA_gen : S.generator ⟨(u : C₀(ZabczykIndex, ℂ)), by
            rw [S.generator_domain]; exact hu_dom⟩ = A u :=
          (S.complexGenerator_apply hS u).symm
        rw [hA_gen, zeroAtInftyEvalCLM_apply] at h1
        refine h1.congr fun h ↦ ?_
        dsimp only [Function.comp_def]
        simp [Complex.real_smul]
      have hd0 := hasDerivAt_zabczykOrbit_coord 0 (u : C₀(ZabczykIndex, ℂ)) n m
      have hd0_val : (∑ ℓ : Fin (n + 1), zabczykKernel 0 n m ℓ *
            zabczykBlockGen (u : C₀(ZabczykIndex, ℂ)) ⟨n, ℓ⟩) =
          zabczykBlockGen (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩ := by
        simp
      rw [hd0_val] at hd0
      have hsl := hd0.tendsto_slope_zero_right
      have hsl_congr : Tendsto
          (fun h : ℝ ↦ (1 / h) • (S.realOperator h (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩ -
            (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩))
          (𝓝[>] 0) (𝓝 (zabczykBlockGen (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩)) := by
        refine hsl.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh_pos : 0 < h := Set.mem_Ioi.mp hh
        have hreal_op : S.realOperator h (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩ =
            ∑ k' : Fin (n + 1), zabczykKernel h n m k' * (u : C₀(ZabczykIndex, ℂ)) ⟨n, k'⟩ := by
          rw [S.realOperator_def, zabczykSemigroup_apply, zabczykOp_apply,
            Real.coe_toNNReal h hh_pos.le]
        have h0_op : (∑ k' : Fin (n + 1), zabczykKernel 0 n m k' *
              (u : C₀(ZabczykIndex, ℂ)) ⟨n, k'⟩) =
            (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩ := by simp
        simp only [zero_add, h0_op, ← hreal_op, one_div]
      exact tendsto_nhds_unique hev_lim hsl_congr
    ext ⟨n, k⟩
    rw [zabczykResolventCLM_apply]
    have hcongr : ∑ m : Fin (n + 1), zabczykResKernel lam n k m *
          (lam • (u : C₀(ZabczykIndex, ℂ)) - A u) ⟨n, m⟩ =
        ∑ m : Fin (n + 1), zabczykResKernel lam n k m *
          (lam * (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩ -
            zabczykBlockGen (u : C₀(ZabczykIndex, ℂ)) ⟨n, m⟩) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [hAu_eq n m]
    rw [hcongr]
    exact zabczykBlock_left_inv hlam (u : C₀(ZabczykIndex, ℂ)) n k

theorem complexSpectralBound_zabczykSemigroup :
    complexSpectralBound
      (zabczykSemigroup.complexGenerator isComplexLinear_zabczykSemigroup) = 0 := by
  set S := zabczykSemigroup
  set hS := isComplexLinear_zabczykSemigroup
  set A := S.complexGenerator hS
  refine le_antisymm ?_ ?_
  · rw [complexSpectralBound_def, sSup_le_iff]
    rintro _ ⟨lam, hlam_spec, rfl⟩
    dsimp only
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra! hgt
    exact (LinearPMap.mem_spectrum_iff A lam).mp hlam_spec
      (isResolventAt_zabczyk hgt).mem_resolventSet
  · -- Show `2 * Complex.I ∈ A.spectrum` via eigenvector `e₀ = single ⟨0, 0⟩ 1`:
    let e₀ : C₀(ZabczykIndex, ℂ) := ZeroAtInftyContinuousMap.single ⟨0, 0⟩ 1
    have horb_e₀ (t : ℝ) (ht : 0 ≤ t) :
        S.realOperator t e₀ = Complex.exp ((2 * t : ℝ) * Complex.I) • e₀ := by
      ext ⟨n, k⟩
      rw [S.realOperator_def, zabczykSemigroup_apply, zabczykOp_apply, Real.coe_toNNReal t ht]
      simp only [smul_apply, smul_eq_mul]
      by_cases hn0 : n = 0
      · subst hn0
        have hk0 : k = 0 := Fin.ext (by omega)
        subst hk0
        rw [Fin.sum_univ_one]
        simp [e₀, ZeroAtInftyContinuousMap.single_eq_same, zabczykKernel]
      · have hzero_m (m : Fin (n + 1)) : e₀ ⟨n, m⟩ = 0 := by
          have hne : (⟨n, m⟩ : ZabczykIndex) ≠ ⟨0, 0⟩ := fun h ↦ hn0 (congrArg Sigma.fst h)
          exact ZeroAtInftyContinuousMap.single_eq_of_ne hne 1
        simp [hzero_m]
    have hmem_e₀ : ∃ he₀ : e₀ ∈ A.domain, A ⟨e₀, he₀⟩ = (2 * Complex.I) • e₀ := by
      refine mem_complexGenerator_domain_and_apply_of_orbit_sub_eq_integral hS fun h hh ↦ ?_
      have hd : ∀ u ∈ Set.uIcc 0 h,
          HasDerivAt (fun s : ℝ ↦ Complex.exp ((2 * s : ℝ) * Complex.I))
            ((2 * Complex.I) * Complex.exp ((2 * u : ℝ) * Complex.I)) u := by
        intro u _
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
          simpa [mul_one] using (hasDerivAt_id u).const_mul 2
        have h2 : HasDerivAt (fun s : ℝ ↦ ((2 * s : ℝ) : ℂ)) 2 u :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h1
        have h3 : HasDerivAt (fun s : ℝ ↦ ((2 * s : ℝ) : ℂ) * Complex.I) (2 * Complex.I) u :=
          h2.mul_const Complex.I
        simpa [mul_comm] using h3.cexp
      have hint_c : IntervalIntegrable
          (fun u : ℝ ↦ (2 * Complex.I) * Complex.exp ((2 * u : ℝ) * Complex.I)) volume 0 h :=
        (by fun_prop : Continuous _).intervalIntegrable 0 h
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_c
      have hsmul_int : ∫ s in (0 : ℝ)..h, S.realOperator s ((2 * Complex.I) • e₀) =
          (∫ s in (0 : ℝ)..h, (2 * Complex.I) * Complex.exp ((2 * s : ℝ) * Complex.I)) • e₀ := by
        have hclm := (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e₀).intervalIntegral_comp_comm
          hint_c
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at hclm
        rw [← hclm, intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [hS.realOperator_map_smul, horb_e₀ s hs.1.le, smul_smul]
      rw [hsmul_int, hftc, horb_e₀ h hh.le, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      ext p
      simp [sub_mul]
    obtain ⟨he₀_dom, hAe₀⟩ := hmem_e₀
    have h2I_spec : (2 * Complex.I) ∈ A.spectrum := by
      rw [LinearPMap.mem_spectrum_iff]
      intro hres
      have heq0 := LinearPMap.eq_zero_of_apply_eq_smul hres ⟨e₀, he₀_dom⟩ hAe₀
      have he₀_zero : e₀ = 0 := congrArg Subtype.val heq0
      have h10 := DFunLike.congr_fun he₀_zero ⟨0, 0⟩
      simp [e₀, ZeroAtInftyContinuousMap.single_eq_same] at h10
    have hle_s := le_complexSpectralBound_of_mem_spectrum h2I_spec
    simpa using hle_s

/-- **Remark 3.7(i) (`ams-sec3.tex:388-390`, Zabczyk 1975)**: `zabczykSemigroup` is a non-positive
complex-linear $C_0$-semigroup on the commutative $C^*$-algebra $C_0(\mathrm{ZabczykIndex},
\mathbb{C})$ whose spectral bound satisfies $\mathrm{s}(A) = 0 < 1 = \omega_0$, proving that
positivity cannot be omitted in Theorem 3.3(i). -/
theorem remark_3_7_i_zabczyk_counterexample :
    ¬ IsPositiveSemigroup zabczykSemigroup ∧
      complexSpectralBound
        (zabczykSemigroup.complexGenerator isComplexLinear_zabczykSemigroup) = 0 ∧
      zabczykSemigroup.growthBound = 1 ∧
      complexSpectralBound
        (zabczykSemigroup.complexGenerator isComplexLinear_zabczykSemigroup) <
        zabczykSemigroup.growthBound :=
  ⟨not_isPositiveSemigroup_zabczykSemigroup, complexSpectralBound_zabczykSemigroup,
    growthBound_zabczykSemigroup, by
      rw [complexSpectralBound_zabczykSemigroup, growthBound_zabczykSemigroup]
      exact zero_lt_one⟩

end Remark37i

end Papers.arxiv_2601_05025
