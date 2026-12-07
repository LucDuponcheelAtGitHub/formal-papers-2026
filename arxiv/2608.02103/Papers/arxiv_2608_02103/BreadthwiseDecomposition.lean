module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2608_02103.KozyrevWavelets
public import Papers.arxiv_2608_02103.MonnaMeasure
public import Papers.arxiv_2608_02103.PadicDiffusion

import PaperLib.NumberTheory.Padics.DigitPeriodicity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.LocallyConstant.Basic
import Papers.arxiv_2608_02103.MonnaMap
import Papers.arxiv_2608_02103.Wavelets
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Breadthwise Decomposition of $L^2(\mathbb{Z}_p / p^d)$

Formalizes Section 4.1 (`eq:vanishing-scalar-product`, `lem:breadthwise-decomposition`) of Bradley,
Halwas, Nitsche, and Morán Ledezma, *"$p$-Adic Diffusion and Random Walks on $[0, 1]$"*
(`arXiv:2608.02103v2`), under standard Lean axioms:

- Finite-level subspaces `cosetSubspace p d` ($L^2(\mathbb{Z}_p / p^d)$ in
  $L^2(\mathbb{Z}_p, \mu)$), monotonicity `cosetSubspace_mono`, and compactness characterization
  `mem_cosetSubspace_iff_ae_locallyConstant` of locally constant functions on $\mathbb{Z}_p$.
- Vanishing inner product `inner_kozyrevWaveletBasisI_eq_zero_of_le` for fine scales `r ≥ d`,
  breadth components `constComponent` ($f^{(-1)}$) and `breadthComponent` ($f^{(r)}$), truncated sum
  `breadthLevelAvg` ($A^\ell f$), and repaired finite-level expansion `breadthLevelAvg_eq_self`.
- Eigenspace decomposition `padicKernelOpLp_mem_cosetSubspace` and Lemma 4.1
  (`breadthLevelAvg_eq_cosetSum`, `breadthLevelAvg_coeFn`) expressing $A^\ell f$ via local
  averages over $p^\ell \mathbb{Z}_p$-cosets.
-/

public section

namespace Papers.arxiv_2608_02103

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

section BreadthwiseDecomposition

variable (p : ℕ) [Fact p.Prime]

private lemma hp1b : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0b : (0 : ℝ) < p := zero_lt_one.trans (hp1b p)

/-- Coset ball $\{z \in \mathbb{Z}_p \mid |z - b|_p \le p^{-d}\}$ representing
$b + p^d \mathbb{Z}_p \in \mathbb{Z}_p / p^d \mathbb{Z}_p$. -/
def padicCoset (d : ℕ) (b : Fin (p ^ d)) : Set ℤ_[p] :=
  {z : ℤ_[p] | ‖z - (b.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(d : ℤ))}

/-- Definitional unfolding of `padicCoset`. -/
theorem padicCoset_def (d : ℕ) (b : Fin (p ^ d)) :
    padicCoset p d b = {z : ℤ_[p] | ‖z - (b.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(d : ℤ))} := by rfl

/-- Membership in `padicCoset p d b` is equivalent to `z.appr d = b.1`. -/
lemma mem_padicCoset_iff {d : ℕ} {b : Fin (p ^ d)} {z : ℤ_[p]} :
    z ∈ padicCoset p d b ↔ z.appr d = b.1 :=
  (PadicInt.appr_eq_iff_norm_sub_le z b.2).symm

/-- Every `padicCoset p d b` is Borel measurable. -/
lemma measurableSet_padicCoset (d : ℕ) (b : Fin (p ^ d)) :
    MeasurableSet (padicCoset p d b) :=
  measurableSet_closedBall (x := (b.1 : ℤ_[p])) (ε := (p : ℝ) ^ (-(d : ℤ)))

/-- Every `padicCoset p d b` is open in `ℤ_[p]`. -/
lemma isOpen_padicCoset (d : ℕ) (b : Fin (p ^ d)) : IsOpen (padicCoset p d b) := by
  have heq : padicCoset p d b = (fun z : ℤ_[p] ↦ z.appr d) ⁻¹' {b.1} := by
    ext z; exact mem_padicCoset_iff p
  rw [heq]
  exact (PadicInt.continuous_appr d).isOpen_preimage _ (isOpen_discrete _)

/-- Distinct cosets at level `d` are pairwise disjoint. -/
lemma padicCoset_pairwiseDisjoint (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (p ^ d))) (padicCoset p d) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <| Fin.ext <|
    ((mem_padicCoset_iff p).mp h1).symm.trans ((mem_padicCoset_iff p).mp h2)

/-- Cosets at level `d` cover all of `ℤ_[p]`. -/
lemma padicCoset_iUnion (d : ℕ) :
    (⋃ b : Fin (p ^ d), padicCoset p d b) = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr
    ⟨⟨z.appr d, z.appr_lt d⟩, (mem_padicCoset_iff p).mpr rfl⟩

/-- Haar measure of `padicCoset p d b` equals `p ^ (-d)`. -/
lemma padicIntHaar_padicCoset (d : ℕ) (b : Fin (p ^ d)) :
    padicIntHaar p (padicCoset p d b) = (p : ℝ≥0∞) ^ (-(d : ℤ)) :=
  padicIntHaar_closedBall p (b.1 : ℤ_[p]) d

/-- Real-valued Haar measure of `padicCoset p d b` equals `(p : ℝ) ^ (-d)`. -/
lemma padicIntHaar_real_padicCoset (d : ℕ) (b : Fin (p ^ d)) :
    (padicIntHaar p).real (padicCoset p d b) = (p : ℝ) ^ (-(d : ℤ)) := by
  rw [Measure.real, padicIntHaar_padicCoset, ENNReal.zpow_neg, zpow_natCast, zpow_neg,
    zpow_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Indicator vector of `padicCoset p d b` in `Lp ℂ 2 (padicIntHaar p)`. -/
def cosetIndicatorLp (d : ℕ) (b : Fin (p ^ d)) : Lp ℂ 2 (padicIntHaar p) :=
  indicatorConstLp 2 (measurableSet_padicCoset p d b) (measure_ne_top _ _) (1 : ℂ)

/-- Definitional unfolding of `cosetIndicatorLp`. -/
theorem cosetIndicatorLp_def (d : ℕ) (b : Fin (p ^ d)) :
    cosetIndicatorLp p d b =
      indicatorConstLp 2 (measurableSet_padicCoset p d b) (measure_ne_top _ _) (1 : ℂ) := by rfl

/-- Almost-everywhere pointwise value of `cosetIndicatorLp p d b`. -/
theorem cosetIndicatorLp_coeFn (d : ℕ) (b : Fin (p ^ d)) :
    (cosetIndicatorLp p d b : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] (padicCoset p d b).indicator 1 :=
  indicatorConstLp_coeFn

private lemma smul_cosetIndicatorLp_coeFn (d : ℕ) (b : Fin (p ^ d)) (c : ℂ) :
    ((c • cosetIndicatorLp p d b : Lp ℂ 2 (padicIntHaar p)) : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p]
      fun z ↦ c * (padicCoset p d b).indicator 1 z := by
  filter_upwards [Lp.coeFn_smul c (cosetIndicatorLp p d b),
    cosetIndicatorLp_coeFn p d b] with z h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma finsetSum_smul_cosetIndicatorLp_coeFn (d : ℕ) (c : Fin (p ^ d) → ℂ) :
    ((∑ b : Fin (p ^ d), c b • cosetIndicatorLp p d b : Lp ℂ 2 (padicIntHaar p)) : ℤ_[p] → ℂ)
      =ᵐ[padicIntHaar p] fun z ↦ ∑ b : Fin (p ^ d), c b * (padicCoset p d b).indicator 1 z := by
  have hcoe := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (p ^ d)))
    (fun b ↦ c b • cosetIndicatorLp p d b)
  have hall : ∀ᵐ z ∂padicIntHaar p, ∀ b : Fin (p ^ d),
      ((c b • cosetIndicatorLp p d b : Lp ℂ 2 (padicIntHaar p)) : ℤ_[p] → ℂ) z =
        c b * (padicCoset p d b).indicator 1 z :=
    ae_all_iff.mpr fun b ↦ smul_cosetIndicatorLp_coeFn p d b (c b)
  filter_upwards [hcoe, hall] with z h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ ↦ h2 b

/-- Subspace $L^2(\mathbb{Z}_p / p^d)$ embedded in $L^2(\mathbb{Z}_p, \mu)$. -/
def cosetSubspace (d : ℕ) : Submodule ℂ (Lp ℂ 2 (padicIntHaar p)) :=
  Submodule.span ℂ (Set.range (cosetIndicatorLp p d))

/-- Every coset indicator belongs to `cosetSubspace p d`. -/
theorem cosetIndicatorLp_mem_cosetSubspace (d : ℕ) (b : Fin (p ^ d)) :
    cosetIndicatorLp p d b ∈ cosetSubspace p d :=
  Submodule.subset_span ⟨b, rfl⟩

/-- Monotonicity of `cosetSubspace` under refinement `d₁ ≤ d₂`. -/
theorem cosetSubspace_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    cosetSubspace p d₁ ≤ cosetSubspace p d₂ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b₁, rfl⟩
  let S := Finset.univ.filter fun b₂ : Fin (p ^ d₂) ↦ b₂.1 % p ^ d₁ = b₁.1
  have hunion : padicCoset p d₁ b₁ = ⋃ b₂ ∈ S, padicCoset p d₂ b₂ := by
    ext z
    simp only [mem_padicCoset_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, S]
    refine ⟨fun hz ↦ ⟨⟨z.appr d₂, z.appr_lt d₂⟩, ?_, rfl⟩, ?_⟩
    · change z.appr d₂ % p ^ d₁ = b₁.1
      rw [PadicInt.appr_mod_pow z hd, hz]
    · rintro ⟨b₂, hb₂, hz2⟩
      rw [← PadicInt.appr_mod_pow z hd, hz2, hb₂]
  have hsum : cosetIndicatorLp p d₁ b₁ = ∑ b₂ ∈ S, cosetIndicatorLp p d₂ b₂ := by
    ext1
    have hcoe := Lp.coeFn_finsetSum S (cosetIndicatorLp p d₂)
    have hall : ∀ᵐ z ∂padicIntHaar p, ∀ b : Fin (p ^ d₂),
        (cosetIndicatorLp p d₂ b : ℤ_[p] → ℂ) z = (padicCoset p d₂ b).indicator 1 z :=
      ae_all_iff.mpr fun b ↦ cosetIndicatorLp_coeFn p d₂ b
    filter_upwards [cosetIndicatorLp_coeFn p d₁ b₁, hcoe, hall] with z h1 h2 h3
    rw [h1, h2, Finset.sum_apply, Finset.sum_congr rfl fun b _ ↦ h3 b]
    by_cases hz1 : z ∈ padicCoset p d₁ b₁
    · rw [Set.indicator_of_mem hz1]
      have hz2 : z ∈ ⋃ b₂ ∈ S, padicCoset p d₂ b₂ := hunion ▸ hz1
      obtain ⟨b₀, hb₀S, hzb₀⟩ := Set.mem_iUnion₂.mp hz2
      rw [Finset.sum_eq_single b₀
        (fun b _ hne ↦ by
          rw [Set.indicator_of_notMem fun hzb ↦
            Set.disjoint_left.mp (padicCoset_pairwiseDisjoint p d₂ trivial trivial hne) hzb hzb₀])
        (fun h ↦ absurd hb₀S h), Set.indicator_of_mem hzb₀, Pi.one_apply]
    · rw [Set.indicator_of_notMem hz1]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Set.indicator_of_notMem fun hzb ↦ hz1 (hunion ▸ Set.mem_iUnion₂.mpr ⟨b, hb, hzb⟩)]
  rw [hsum]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.subset_span ⟨b, rfl⟩

/-- Compactness characterization (L1796–1800): `u ∈ L^2(ℤ_p)` belongs to some `cosetSubspace p d`
iff `u` is a.e. equal to a locally constant function on `ℤ_[p]`. -/
theorem mem_cosetSubspace_iff_ae_locallyConstant (u : Lp ℂ 2 (padicIntHaar p)) :
    (∃ d : ℕ, u ∈ cosetSubspace p d) ↔
      ∃ g : ℤ_[p] → ℂ, IsLocallyConstant g ∧ (u : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] g := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hd
    let g : ℤ_[p] → ℂ := fun z ↦ ∑ b : Fin (p ^ d), c b * (padicCoset p d b).indicator 1 z
    have hconst (b : Fin (p ^ d)) {z : ℤ_[p]} (hz : z ∈ padicCoset p d b) : g z = c b := by
      dsimp only [g]
      rw [Finset.sum_eq_single b
        (fun b' _ hne ↦ by
          rw [Set.indicator_of_notMem fun h' ↦
            Set.disjoint_left.mp (padicCoset_pairwiseDisjoint p d trivial trivial hne) h' hz,
            mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hz, Pi.one_apply, mul_one]
    have hlc : IsLocallyConstant g := by
      intro s
      rw [isOpen_iff_mem_nhds]
      intro z hz
      let b : Fin (p ^ d) := ⟨z.appr d, z.appr_lt d⟩
      have hzb : z ∈ padicCoset p d b := (mem_padicCoset_iff p).mpr rfl
      refine Filter.mem_of_superset ((isOpen_padicCoset p d b).mem_nhds hzb) fun w hw ↦ ?_
      change g w ∈ s
      rwa [hconst b hw, ← hconst b hzb]
    refine ⟨g, hlc, ?_⟩
    have hu : u = ∑ b : Fin (p ^ d), c b • cosetIndicatorLp p d b := by
      simpa [Finsupp.linearCombination_apply] using hc.symm
    filter_upwards [finsetSum_smul_cosetIndicatorLp_coeFn p d c] with z hsum
    rw [hu, hsum]
  · rintro ⟨g, hlc, hae⟩
    have hex : ∀ x : ℤ_[p], ∃ ε > 0, ∀ z ∈ Metric.ball x ε, g z = g x := fun x ↦
      Metric.isOpen_iff.mp (hlc {g x}) x rfl
    choose ε hε_pos hε_eq using hex
    let cov (x : ℤ_[p]) := Metric.ball x (ε x / 2)
    have hcov_open : ∀ x, IsOpen (cov x) := fun _ ↦ Metric.isOpen_ball
    have hcov_sub : Set.univ ⊆ ⋃ x : ℤ_[p], cov x := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hε_pos x))⟩
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover cov hcov_open hcov_sub
    have hs_ne : s.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hs_cov
      have := hs_cov (Set.mem_univ (0 : ℤ_[p]))
      simp at this
    let δ : ℝ := s.inf' hs_ne fun x ↦ ε x / 2
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ half_pos (hε_pos x)
    obtain ⟨d, hd_lt⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (hp0b p).le)
      (inv_lt_one_of_one_lt₀ (hp1b p)) |>.eventually (gt_mem_nhds hδ_pos)).exists
    have hpow_lt : (p : ℝ) ^ (-(d : ℤ)) < δ := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using hd_lt
    have hconst_coset (b : Fin (p ^ d)) {z : ℤ_[p]} (hz : z ∈ padicCoset p d b) :
        g z = g (b.1 : ℤ_[p]) := by
      have hmem : (b.1 : ℤ_[p]) ∈ ⋃ x ∈ s, cov x := hs_cov (Set.mem_univ _)
      obtain ⟨x, hxs, hbx⟩ := Set.mem_iUnion₂.mp hmem
      have hle_x : ε x / 2 ≥ δ := Finset.inf'_le (fun y ↦ ε y / 2) hxs
      have hdist_b : dist (b.1 : ℤ_[p]) x < ε x :=
        (Metric.mem_ball.mp hbx).trans_le (half_le_self (hε_pos x).le)
      have hdist_z : dist z x < ε x := calc
        dist z x ≤ dist z (b.1 : ℤ_[p]) + dist (b.1 : ℤ_[p]) x := dist_triangle _ _ _
        _ ≤ (p : ℝ) ^ (-(d : ℤ)) + dist (b.1 : ℤ_[p]) x :=
          add_le_add ((dist_eq_norm _ _).trans_le hz) le_rfl
        _ < δ + ε x / 2 := add_lt_add hpow_lt (Metric.mem_ball.mp hbx)
        _ ≤ ε x / 2 + ε x / 2 := add_le_add hle_x le_rfl
        _ = ε x := add_halves _
      exact (hε_eq x z (Metric.mem_ball.mpr hdist_z)).trans
        (hε_eq x (b.1 : ℤ_[p]) (Metric.mem_ball.mpr hdist_b)).symm
    refine ⟨d, ?_⟩
    have hu_eq : u = ∑ b : Fin (p ^ d), g (b.1 : ℤ_[p]) • cosetIndicatorLp p d b := by
      ext1
      filter_upwards [hae,
        finsetSum_smul_cosetIndicatorLp_coeFn p d (fun b ↦ g (b.1 : ℤ_[p]))] with z hz hsum
      rw [hz, hsum]
      let b₀ : Fin (p ^ d) := ⟨z.appr d, z.appr_lt d⟩
      have hzb₀ : z ∈ padicCoset p d b₀ := (mem_padicCoset_iff p).mpr rfl
      rw [Finset.sum_eq_single b₀
        (fun b _ hne ↦ by
          rw [Set.indicator_of_notMem fun hzb ↦
            Set.disjoint_left.mp (padicCoset_pairwiseDisjoint p d trivial trivial hne) hzb hzb₀,
            mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hzb₀, Pi.one_apply, mul_one,
        hconst_coset b₀ hzb₀]
    rw [hu_eq]
    exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- **Eq. (1806–1812)**: Kozyrev wavelets at scale `r ≥ d` are orthogonal to `cosetSubspace p d`. -/
theorem inner_kozyrevWaveletBasisI_eq_zero_of_le {d r : ℕ} (hdr : d ≤ r)
    (n : Fin (p ^ r)) (j : Fin (p - 1)) {h : Lp ℂ 2 (padicIntHaar p)}
    (hh : h ∈ cosetSubspace p d) :
    ⟪kozyrevWaveletBasisI p (some ⟨r, n, j⟩), h⟫_ℂ = 0 := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    let a : ℕ := padicRevDigits p r n.1
    have ha : a < p ^ r := padicRevDigits_lt p n.2
    rw [kozyrevWaveletBasisI_some_eq, L2.inner_def]
    have hae : (fun z : ℤ_[p] ↦ ⟪(kozyrevWaveletIntLp p r (a : ℤ_[p]) j : ℤ_[p] → ℂ) z,
          (cosetIndicatorLp p d b : ℤ_[p] → ℂ) z⟫_ℂ) =ᵐ[padicIntHaar p]
        if a % p ^ d = b.1 then
          (padicCoset p r ⟨a, ha⟩).indicator
            (fun z ↦ star (kozyrevWaveletInt p r (a : ℤ_[p]) j z))
        else 0 := by
      filter_upwards [kozyrevWaveletIntLp_coeFn p r (a : ℤ_[p]) j,
        cosetIndicatorLp_coeFn p d b] with z hz1 hz2
      rw [hz1, hz2, RCLike.inner_apply, RCLike.star_def]
      by_cases hmod : a % p ^ d = b.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
        by_cases hza : z ∈ padicCoset p r ⟨a, ha⟩
        · have hzap : z.appr d = b.1 := by
            have hapr := (mem_padicCoset_iff p).mp hza
            rw [← PadicInt.appr_mod_pow z hdr, hapr, hmod]
          have hzb : z ∈ padicCoset p d b := (mem_padicCoset_iff p).mpr hzap
          rw [Set.indicator_of_mem hza, Set.indicator_of_mem hzb, Pi.one_apply, one_mul]
        · have h0 : kozyrevWaveletInt p r (a : ℤ_[p]) j z = 0 := by
            rw [kozyrevWaveletInt_def, ite_eq_right_iff]; exact fun h ↦ absurd h hza
          rw [h0, map_zero, mul_zero, Set.indicator_of_notMem hza]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, Pi.zero_apply]
        by_cases hza : z ∈ padicCoset p r ⟨a, ha⟩
        · have hzb : z ∉ padicCoset p d b := fun hzb ↦ hmod <| by
            have hapr := (mem_padicCoset_iff p).mp hza
            have hzbd := (mem_padicCoset_iff p).mp hzb
            rw [← PadicInt.appr_mod_pow z hdr, hapr] at hzbd
            exact hzbd
          rw [Set.indicator_of_notMem hzb, zero_mul]
        · have h0 : kozyrevWaveletInt p r (a : ℤ_[p]) j z = 0 := by
            rw [kozyrevWaveletInt_def, ite_eq_right_iff]; exact fun h ↦ absurd h hza
          rw [h0, map_zero, mul_zero]
    rw [integral_congr_ae hae]
    by_cases hmod : a % p ^ d = b.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h,
        integral_indicator (measurableSet_padicCoset p r ⟨a, ha⟩)]
      change ∫ z in {z : ℤ_[p] | ‖z - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r : ℤ))},
        star (kozyrevWaveletInt p r (a : ℤ_[p]) j z) ∂padicIntHaar p = 0
      simp_rw [RCLike.star_def]
      rw [integral_conj, kozyrevWaveletInt_integral_eq_zero, map_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
      simp only [Pi.zero_apply, integral_zero]
  | zero => rw [inner_zero_right]
  | add x y _ _ ihx ihy => rw [inner_add_right, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [inner_smul_right, ihx, mul_zero]

/-- Constant (global-average) component $f^{(-1)}$ of $f \in L^2(\mathbb{Z}_p)$. -/
def constComponent (f : Lp ℂ 2 (padicIntHaar p)) : Lp ℂ 2 (padicIntHaar p) :=
  ⟪kozyrevWaveletBasisI p none, f⟫_ℂ • kozyrevWaveletBasisI p none

/-- Definitional unfolding of `constComponent`. -/
theorem constComponent_def (f : Lp ℂ 2 (padicIntHaar p)) :
    constComponent p f = ⟪kozyrevWaveletBasisI p none, f⟫_ℂ • kozyrevWaveletBasisI p none := by
  rfl

/-- Pointwise a.e. formula $f^{(-1)}(x) = \int_{\mathbb{Z}_p} f(z)\,d_p z$ (L1838). -/
theorem constComponent_coeFn (f : Lp ℂ 2 (padicIntHaar p)) :
    (constComponent p f : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p]
      fun _ ↦ ∫ z : ℤ_[p], (f : ℤ_[p] → ℂ) z ∂padicIntHaar p := by
  have hinner : ⟪kozyrevWaveletBasisI p none, f⟫_ℂ =
      ∫ z : ℤ_[p], (f : ℤ_[p] → ℂ) z ∂padicIntHaar p := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [kozyrevWaveletBasisI_none p] with z hz
    rw [hz, Pi.one_apply, RCLike.inner_apply, map_one, mul_one]
  filter_upwards [Lp.coeFn_smul ⟪kozyrevWaveletBasisI p none, f⟫_ℂ (kozyrevWaveletBasisI p none),
    kozyrevWaveletBasisI_none p] with z hz1 hz2
  rw [constComponent_def, hz1, Pi.smul_apply, smul_eq_mul, hz2, Pi.one_apply, mul_one, hinner]

/-- Level-`r` breadth component $f^{(r)} = \sum_{n < p^r} \sum_{j=1}^{p-1}
\langle \psi_{r,n,j}, f \rangle \psi_{r,n,j}$ (repaired with full sum over cosets, L1841–1845). -/
def breadthComponent (f : Lp ℂ 2 (padicIntHaar p)) (r : ℕ) : Lp ℂ 2 (padicIntHaar p) :=
  ∑ n : Fin (p ^ r), ∑ j : Fin (p - 1),
    ⟪kozyrevWaveletBasisI p (some ⟨r, n, j⟩), f⟫_ℂ • kozyrevWaveletBasisI p (some ⟨r, n, j⟩)

/-- Definitional unfolding of `breadthComponent`. -/
theorem breadthComponent_def (f : Lp ℂ 2 (padicIntHaar p)) (r : ℕ) :
    breadthComponent p f r = ∑ n : Fin (p ^ r), ∑ j : Fin (p - 1),
      ⟪kozyrevWaveletBasisI p (some ⟨r, n, j⟩), f⟫_ℂ •
        kozyrevWaveletBasisI p (some ⟨r, n, j⟩) := by rfl

/-- Truncated breadthwise sum $A^\ell f = f^{(-1)} + \sum_{r=0}^{\ell-1} f^{(r)}$ (Lemma 4.1). -/
def breadthLevelAvg (f : Lp ℂ 2 (padicIntHaar p)) (ℓ : ℕ) : Lp ℂ 2 (padicIntHaar p) :=
  constComponent p f + ∑ r ∈ Finset.range ℓ, breadthComponent p f r

/-- Definitional unfolding of `breadthLevelAvg`. -/
theorem breadthLevelAvg_def (f : Lp ℂ 2 (padicIntHaar p)) (ℓ : ℕ) :
    breadthLevelAvg p f ℓ = constComponent p f + ∑ r ∈ Finset.range ℓ, breadthComponent p f r := by
  rfl

/-- At `ℓ = 0`, `breadthLevelAvg p f 0 = constComponent p f`. -/
@[simp] theorem breadthLevelAvg_zero (f : Lp ℂ 2 (padicIntHaar p)) :
    breadthLevelAvg p f 0 = constComponent p f := by
  simp [breadthLevelAvg_def]

/-- Breadth component relation $f^{(\ell)} = A^{\ell + 1} f - A^\ell f$ (L1896). -/
theorem breadthComponent_eq_sub_breadthLevelAvg (f : Lp ℂ 2 (padicIntHaar p)) (ℓ : ℕ) :
    breadthComponent p f ℓ = breadthLevelAvg p f (ℓ + 1) - breadthLevelAvg p f ℓ := by
  simp [breadthLevelAvg_def, Finset.sum_range_succ]

private lemma inner_basis_some_ne_none (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    ⟪kozyrevWaveletBasisI p (some ⟨r, n, j⟩), kozyrevWaveletBasisI p none⟫_ℂ = 0 := by
  have horth := orthonormal_iff_ite.mp (kozyrevWaveletBasisI p).orthonormal
    (some ⟨r, n, j⟩) none
  simpa using horth

private lemma inner_basis_none_some (r : ℕ) (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    ⟪kozyrevWaveletBasisI p none, kozyrevWaveletBasisI p (some ⟨r, n, j⟩)⟫_ℂ = 0 := by
  have horth := orthonormal_iff_ite.mp (kozyrevWaveletBasisI p).orthonormal
    none (some ⟨r, n, j⟩)
  simpa using horth

private lemma inner_basis_some_some (r₁ : ℕ) (n₁ : Fin (p ^ r₁)) (j₁ : Fin (p - 1))
    (r₂ : ℕ) (n₂ : Fin (p ^ r₂)) (j₂ : Fin (p - 1)) :
    ⟪kozyrevWaveletBasisI p (some ⟨r₁, n₁, j₁⟩), kozyrevWaveletBasisI p (some ⟨r₂, n₂, j₂⟩)⟫_ℂ =
      if (⟨r₁, n₁, j₁⟩ : Σ r, Fin (p ^ r) × Fin (p - 1)) = ⟨r₂, n₂, j₂⟩ then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (kozyrevWaveletBasisI p).orthonormal
    (some ⟨r₁, n₁, j₁⟩) (some ⟨r₂, n₂, j₂⟩)
  by_cases h : (⟨r₁, n₁, j₁⟩ : Σ r, Fin (p ^ r) × Fin (p - 1)) = ⟨r₂, n₂, j₂⟩
  · simpa [h] using horth
  · simpa [h] using horth

private lemma inner_breadthComponent_some (f : Lp ℂ 2 (padicIntHaar p))
    (r₀ r : ℕ) (n₀ : Fin (p ^ r₀)) (j₀ : Fin (p - 1)) :
    ⟪kozyrevWaveletBasisI p (some ⟨r₀, n₀, j₀⟩), breadthComponent p f r⟫_ℂ =
      if r = r₀ then ⟪kozyrevWaveletBasisI p (some ⟨r₀, n₀, j₀⟩), f⟫_ℂ else 0 := by
  rw [breadthComponent_def, inner_sum]
  simp_rw [inner_sum, inner_smul_right, inner_basis_some_some]
  by_cases hrr : r = r₀
  · subst hrr
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [show (⟨r, n₀, j₀⟩ : Σ k, Fin (p ^ k) × Fin (p - 1)) ≠ ⟨r, n, j⟩ from
          fun h ↦ hne (by cases h; rfl)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
        simp [show (⟨r, n₀, j₀⟩ : Σ k, Fin (p ^ k) × Fin (p - 1)) ≠ ⟨r, n₀, j⟩ from
          fun h ↦ hne (by cases h; rfl)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrr]
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (⟨r₀, n₀, j₀⟩ : Σ k, Fin (p ^ k) × Fin (p - 1)) ≠ ⟨r, n, j⟩ := fun h ↦
      hrr (congrArg Sigma.fst h).symm
    simp [hne]

/-- Inner product of `kozyrevWaveletBasisI p none` with `breadthLevelAvg p f ℓ`. -/
lemma inner_kozyrev_none_breadthLevelAvg (f : Lp ℂ 2 (padicIntHaar p)) (ℓ : ℕ) :
    ⟪kozyrevWaveletBasisI p none, breadthLevelAvg p f ℓ⟫_ℂ =
      ⟪kozyrevWaveletBasisI p none, f⟫_ℂ := by
  rw [breadthLevelAvg_def, inner_add_right, constComponent_def, inner_smul_right,
    orthonormal_iff_ite.mp (kozyrevWaveletBasisI p).orthonormal none none,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, inner_sum]
  have hzero : ∑ r ∈ Finset.range ℓ, ⟪kozyrevWaveletBasisI p none, breadthComponent p f r⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [breadthComponent_def, inner_sum]
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [inner_smul_right, inner_basis_none_some, mul_zero]
  rw [hzero, add_zero]

/-- Inner product of `kozyrevWaveletBasisI p (some ⟨r, n, j⟩)` with `breadthLevelAvg p f ℓ`. -/
lemma inner_kozyrev_some_breadthLevelAvg (f : Lp ℂ 2 (padicIntHaar p)) (ℓ r : ℕ)
    (n : Fin (p ^ r)) (j : Fin (p - 1)) :
    ⟪kozyrevWaveletBasisI p (some ⟨r, n, j⟩), breadthLevelAvg p f ℓ⟫_ℂ =
      if r < ℓ then ⟪kozyrevWaveletBasisI p (some ⟨r, n, j⟩), f⟫_ℂ else 0 := by
  rw [breadthLevelAvg_def, inner_add_right, constComponent_def, inner_smul_right,
    inner_basis_some_ne_none, mul_zero, zero_add, inner_sum]
  simp_rw [inner_breadthComponent_some]
  by_cases hrl : r < ℓ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrl h,
      Finset.sum_eq_single r (fun r' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd (Finset.mem_range.mpr hrl) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrl]
    exact Finset.sum_eq_zero fun r' hr' ↦
      ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hr'; omega

/-- **Repaired eq. (1820–1826)**: Any $f \in L^2(\mathbb{Z}_p / p^d)$ equals its truncated
breadthwise expansion $A^d f = f^{(-1)} + \sum_{r=0}^{d-1} f^{(r)}$. -/
theorem breadthLevelAvg_eq_self {d : ℕ} {f : Lp ℂ 2 (padicIntHaar p)}
    (hf : f ∈ cosetSubspace p d) :
    breadthLevelAvg p f d = f := by
  apply (kozyrevWaveletBasisI p).repr.injective
  ext idx
  simp_rw [HilbertBasis.repr_apply_apply]
  rcases idx with _ | ⟨r, n, j⟩
  · exact inner_kozyrev_none_breadthLevelAvg p f d
  · rw [inner_kozyrev_some_breadthLevelAvg]
    split_ifs with hlt
    · rfl
    · exact (inner_kozyrevWaveletBasisI_eq_zero_of_le p (Nat.le_of_not_lt hlt) n j hf).symm

/-- `constComponent p f` lies in the kernel of `padicKernelOpLp p w hw`. -/
theorem padicKernelOpLp_constComponent (w : ℝ → ℝ)
    (hw : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |w ((p : ℝ) ^ (-(k : ℤ)))|)
    (f : Lp ℂ 2 (padicIntHaar p)) :
    padicKernelOpLp p w hw (constComponent p f) = 0 := by
  rw [constComponent_def, map_smul, padicKernelOpLp_kozyrevWaveletBasisI_none, smul_zero]

/-- Each breadth component `breadthComponent p f r` lies in the `-padicEigenvalue p w r`
eigenspace of `padicKernelOpLp p w hw`. -/
theorem padicKernelOpLp_breadthComponent (w : ℝ → ℝ)
    (hw : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |w ((p : ℝ) ^ (-(k : ℤ)))|)
    (f : Lp ℂ 2 (padicIntHaar p)) (r : ℕ) :
    padicKernelOpLp p w hw (breadthComponent p f r) =
      ((-padicEigenvalue p w r : ℝ) : ℂ) • breadthComponent p f r := by
  rw [breadthComponent_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, padicKernelOpLp_kozyrevWaveletBasisI_some, smul_comm]

/-- Action of `padicKernelOpLp p w hw` on $f \in L^2(\mathbb{Z}_p / p^d)$ decomposes into the
eigenspaces $E_0 \oplus \bigoplus_{r=0}^{d-1} E_{-\lambda_r}$ (L1770–1773). -/
theorem padicKernelOpLp_mem_cosetSubspace (w : ℝ → ℝ)
    (hw : Summable fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℤ)) * |w ((p : ℝ) ^ (-(k : ℤ)))|)
    {d : ℕ} {f : Lp ℂ 2 (padicIntHaar p)} (hf : f ∈ cosetSubspace p d) :
    padicKernelOpLp p w hw f =
      ∑ r ∈ Finset.range d, ((-padicEigenvalue p w r : ℝ) : ℂ) • breadthComponent p f r := by
  conv_lhs => rw [← breadthLevelAvg_eq_self p hf, breadthLevelAvg_def]
  rw [map_add, padicKernelOpLp_constComponent, zero_add, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ padicKernelOpLp_breadthComponent p w hw f r

private lemma kozyrevWaveletBasisI_const_on_coset {r ℓ : ℕ} (hrl : r < ℓ)
    (n : Fin (p ^ r)) (j : Fin (p - 1)) (m : Fin (p ^ ℓ)) :
    ∃ c : ℂ, ∀ᵐ z ∂padicIntHaar p,
      z ∈ padicCoset p ℓ m → (kozyrevWaveletBasisI p (some ⟨r, n, j⟩) : ℤ_[p] → ℂ) z = c := by
  let a : ℕ := padicRevDigits p r n.1
  have ha : a < p ^ r := padicRevDigits_lt p n.2
  have hrl1 : r + 1 ≤ ℓ := hrl
  let d_r := (m.1 / p ^ r) % p
  let c : ℂ := if m.1 % p ^ r = a then
    Complex.ofReal ((p : ℝ) ^ ((r : ℝ) / 2)) *
      padicWaveletChar p ((j.1 + 1 : ℕ) : ℤ) (d_r : ℤ)
    else 0
  refine ⟨c, ?_⟩
  rw [kozyrevWaveletBasisI_some_eq]
  filter_upwards [kozyrevWaveletIntLp_coeFn p r (a : ℤ_[p]) j] with z hz hzm
  rw [hz, kozyrevWaveletInt_def]
  have hzm_eq := (mem_padicCoset_iff p).mp hzm
  have hapr_r : z.appr r = m.1 % p ^ r := by
    rw [← PadicInt.appr_mod_pow z (Nat.le_of_lt hrl), hzm_eq]
  have hapr_r1 : z.appr (r + 1) = m.1 % p ^ (r + 1) := by
    rw [← PadicInt.appr_mod_pow z hrl1, hzm_eq]
  have hball : ‖z - (a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(r : ℤ)) ↔ m.1 % p ^ r = a := by
    rw [← PadicInt.appr_eq_iff_norm_sub_le z ha, hapr_r]
  have hdig_eq : z.digit r = d_r := by
    rw [PadicInt.digit_eq_appr_div z r, hapr_r1]
    dsimp only [d_r]
    rw [pow_succ, Nat.mod_mul_right_div_self]
  dsimp only [c]
  by_cases hm : m.1 % p ^ r = a
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hball.mpr hm) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hm h, hdig_eq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hball.mp h) hm,
      ite_eq_right_iff.mpr fun h ↦ absurd h hm]

/-- **Lemma 4.1 (`lem:breadthwise-decomposition`, global coset projection)**: For every
`f : Lp ℂ 2 (padicIntHaar p)` and level `ℓ : ℕ`, $A^\ell f$ equals the piecewise-constant
projection taking value $p^\ell \int_C f\,d_p x$ on each coset $C \in \mathbb{Z}_p / p^\ell$. -/
theorem breadthLevelAvg_eq_cosetSum (f : Lp ℂ 2 (padicIntHaar p)) (ℓ : ℕ) :
    breadthLevelAvg p f ℓ =
      ∑ m : Fin (p ^ ℓ),
        ((p : ℂ) ^ ℓ * ∫ z in padicCoset p ℓ m, (f : ℤ_[p] → ℂ) z ∂padicIntHaar p) •
          cosetIndicatorLp p ℓ m := by
  let coeff (m : Fin (p ^ ℓ)) : ℂ :=
    (p : ℂ) ^ ℓ * ∫ z in padicCoset p ℓ m, (f : ℤ_[p] → ℂ) z ∂padicIntHaar p
  let g : Lp ℂ 2 (padicIntHaar p) := ∑ m : Fin (p ^ ℓ), coeff m • cosetIndicatorLp p ℓ m
  have hg_mem : g ∈ cosetSubspace p ℓ :=
    Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  have hg_coeFn : (g : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] fun z ↦
      ∑ m : Fin (p ^ ℓ), coeff m * (padicCoset p ℓ m).indicator 1 z :=
    finsetSum_smul_cosetIndicatorLp_coeFn p ℓ coeff
  have hcoset_int (m : Fin (p ^ ℓ)) :
      ∫ z in padicCoset p ℓ m, (g : ℤ_[p] → ℂ) z ∂padicIntHaar p =
        ∫ z in padicCoset p ℓ m, (f : ℤ_[p] → ℂ) z ∂padicIntHaar p := by
    have hcon : (g : ℤ_[p] → ℂ) =ᵐ[(padicIntHaar p).restrict (padicCoset p ℓ m)]
        fun _ ↦ coeff m := by
      filter_upwards [ae_restrict_of_ae hg_coeFn,
        ae_restrict_mem (measurableSet_padicCoset p ℓ m)] with z hz hzm
      rw [hz, Finset.sum_eq_single m
        (fun m' _ hne ↦ by
          rw [Set.indicator_of_notMem fun hzm' ↦
            Set.disjoint_left.mp (padicCoset_pairwiseDisjoint p ℓ trivial trivial hne) hzm' hzm,
            mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hzm, Pi.one_apply, mul_one]
    rw [integral_congr_ae hcon, setIntegral_const, Complex.real_smul,
      padicIntHaar_real_padicCoset p ℓ m, Complex.ofReal_zpow, Complex.ofReal_natCast,
      zpow_neg, zpow_natCast]
    dsimp only [coeff]
    rw [← mul_assoc]
    have hp0C : (p : ℂ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rw [inv_mul_cancel₀ hp0C, one_mul]
  have hint_f : Integrable (f : ℤ_[p] → ℂ) (padicIntHaar p) :=
    (Lp.memLp f).integrable one_le_two
  have hint_g : Integrable (g : ℤ_[p] → ℂ) (padicIntHaar p) :=
    (Lp.memLp g).integrable one_le_two
  have huniv_bi : Set.univ = ⋃ m ∈ (Finset.univ : Finset (Fin (p ^ ℓ))), padicCoset p ℓ m := by
    simp [padicCoset_iUnion]
  apply (kozyrevWaveletBasisI p).repr.injective
  ext idx
  simp_rw [HilbertBasis.repr_apply_apply]
  rcases idx with _ | ⟨r, n, j⟩
  · rw [inner_kozyrev_none_breadthLevelAvg, L2.inner_def, L2.inner_def]
    have hlhs : ∫ z : ℤ_[p], ⟪(kozyrevWaveletBasisI p none : ℤ_[p] → ℂ) z,
        (f : ℤ_[p] → ℂ) z⟫_ℂ ∂padicIntHaar p = ∫ z : ℤ_[p], (f : ℤ_[p] → ℂ) z ∂padicIntHaar p :=
      integral_congr_ae <| (kozyrevWaveletBasisI_none p).mono fun z hz ↦ by
        dsimp only
        rw [hz, Pi.one_apply, RCLike.inner_apply, map_one, mul_one]
    have hrhs : ∫ z : ℤ_[p], ⟪(kozyrevWaveletBasisI p none : ℤ_[p] → ℂ) z,
        (g : ℤ_[p] → ℂ) z⟫_ℂ ∂padicIntHaar p = ∫ z : ℤ_[p], (g : ℤ_[p] → ℂ) z ∂padicIntHaar p :=
      integral_congr_ae <| (kozyrevWaveletBasisI_none p).mono fun z hz ↦ by
        dsimp only
        rw [hz, Pi.one_apply, RCLike.inner_apply, map_one, mul_one]
    rw [hlhs, hrhs, ← setIntegral_univ (f := (f : ℤ_[p] → ℂ)),
      ← setIntegral_univ (f := (g : ℤ_[p] → ℂ)), huniv_bi,
      integral_biUnion_finset Finset.univ (fun m _ ↦ measurableSet_padicCoset p ℓ m)
        (fun i _ j _ hij ↦ padicCoset_pairwiseDisjoint p ℓ trivial trivial hij)
        (fun m _ ↦ hint_f.integrableOn),
      integral_biUnion_finset Finset.univ (fun m _ ↦ measurableSet_padicCoset p ℓ m)
        (fun i _ j _ hij ↦ padicCoset_pairwiseDisjoint p ℓ trivial trivial hij)
        (fun m _ ↦ hint_g.integrableOn)]
    exact Finset.sum_congr rfl fun m _ ↦ (hcoset_int m).symm
  · rw [inner_kozyrev_some_breadthLevelAvg]
    split_ifs with hrl
    · have hconst_all : ∀ m : Fin (p ^ ℓ), ∃ cm : ℂ, ∀ᵐ z ∂padicIntHaar p,
          z ∈ padicCoset p ℓ m → (kozyrevWaveletBasisI p (some ⟨r, n, j⟩) : ℤ_[p] → ℂ) z = cm :=
        fun m ↦ kozyrevWaveletBasisI_const_on_coset p hrl n j m
      have hi_f : Integrable (fun z : ℤ_[p] ↦
          ⟪(kozyrevWaveletBasisI p (some ⟨r, n, j⟩) : ℤ_[p] → ℂ) z, (f : ℤ_[p] → ℂ) z⟫_ℂ)
          (padicIntHaar p) := L2.integrable_inner _ f
      have hi_g : Integrable (fun z : ℤ_[p] ↦
          ⟪(kozyrevWaveletBasisI p (some ⟨r, n, j⟩) : ℤ_[p] → ℂ) z, (g : ℤ_[p] → ℂ) z⟫_ℂ)
          (padicIntHaar p) := L2.integrable_inner _ g
      rw [L2.inner_def, L2.inner_def, ← setIntegral_univ (μ := padicIntHaar p),
        ← setIntegral_univ (μ := padicIntHaar p)
          (f := fun z ↦ ⟪(kozyrevWaveletBasisI p (some ⟨r, n, j⟩) : ℤ_[p] → ℂ) z,
            (g : ℤ_[p] → ℂ) z⟫_ℂ),
        huniv_bi,
        integral_biUnion_finset Finset.univ (fun m _ ↦ measurableSet_padicCoset p ℓ m)
          (fun i _ j _ hij ↦ padicCoset_pairwiseDisjoint p ℓ trivial trivial hij)
          (fun m _ ↦ hi_f.integrableOn),
        integral_biUnion_finset Finset.univ (fun m _ ↦ measurableSet_padicCoset p ℓ m)
          (fun i _ j _ hij ↦ padicCoset_pairwiseDisjoint p ℓ trivial trivial hij)
          (fun m _ ↦ hi_g.integrableOn)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      obtain ⟨cm, hcm⟩ := hconst_all m
      have hmf : ∫ z in padicCoset p ℓ m,
          ⟪(kozyrevWaveletBasisI p (some ⟨r, n, j⟩) : ℤ_[p] → ℂ) z, (f : ℤ_[p] → ℂ) z⟫_ℂ
          ∂padicIntHaar p =
          star cm * ∫ z in padicCoset p ℓ m, (f : ℤ_[p] → ℂ) z ∂padicIntHaar p := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae (measurableSet_padicCoset p ℓ m) ?_
        filter_upwards [hcm] with z hz hzm
        rw [RCLike.inner_apply, RCLike.star_def, hz hzm, mul_comm]
      have hmg : ∫ z in padicCoset p ℓ m,
          ⟪(kozyrevWaveletBasisI p (some ⟨r, n, j⟩) : ℤ_[p] → ℂ) z, (g : ℤ_[p] → ℂ) z⟫_ℂ
          ∂padicIntHaar p =
          star cm * ∫ z in padicCoset p ℓ m, (g : ℤ_[p] → ℂ) z ∂padicIntHaar p := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae (measurableSet_padicCoset p ℓ m) ?_
        filter_upwards [hcm] with z hz hzm
        rw [RCLike.inner_apply, RCLike.star_def, hz hzm, mul_comm]
      rw [hmf, hmg, hcoset_int m]
    · exact (inner_kozyrevWaveletBasisI_eq_zero_of_le p (Nat.le_of_not_lt hrl) n j hg_mem).symm

/-- **Lemma 4.1 (`lem:breadthwise-decomposition`)**: almost everywhere on $\mathbb{Z}_p$,
$A^\ell f(z) = p^\ell \int_{z + p^\ell \mathbb{Z}_p} f(\eta)\,d_p \eta$. -/
theorem breadthLevelAvg_coeFn (f : Lp ℂ 2 (padicIntHaar p)) (ℓ : ℕ) :
    (breadthLevelAvg p f ℓ : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] fun z ↦
      (p : ℂ) ^ ℓ * ∫ η in {w : ℤ_[p] | ‖w - z‖ ≤ (p : ℝ) ^ (-(ℓ : ℤ))},
        (f : ℤ_[p] → ℂ) η ∂padicIntHaar p := by
  rw [breadthLevelAvg_eq_cosetSum]
  let coeff (m : Fin (p ^ ℓ)) : ℂ :=
    (p : ℂ) ^ ℓ * ∫ w in padicCoset p ℓ m, (f : ℤ_[p] → ℂ) w ∂padicIntHaar p
  filter_upwards [finsetSum_smul_cosetIndicatorLp_coeFn p ℓ coeff] with z hcoe
  rw [hcoe]
  let m₀ : Fin (p ^ ℓ) := ⟨z.appr ℓ, z.appr_lt ℓ⟩
  have hzm₀ : z ∈ padicCoset p ℓ m₀ := (mem_padicCoset_iff p).mpr rfl
  have hball_eq : {w : ℤ_[p] | ‖w - z‖ ≤ (p : ℝ) ^ (-(ℓ : ℤ))} = padicCoset p ℓ m₀ := by
    ext w
    change ‖w - z‖ ≤ (p : ℝ) ^ (-(ℓ : ℤ)) ↔ w ∈ padicCoset p ℓ m₀
    rw [mem_padicCoset_iff, PadicInt.appr_eq_iff_norm_sub_le w m₀.2]
    have hzd : ‖z - (m₀.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(ℓ : ℤ)) := hzm₀
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rw [show w - (m₀.1 : ℤ_[p]) = (w - z) + (z - (m₀.1 : ℤ_[p])) by ring]
      exact (PadicInt.nonarchimedean _ _).trans (max_le hw hzd)
    · rw [show w - z = (w - (m₀.1 : ℤ_[p])) + ((m₀.1 : ℤ_[p]) - z) by ring]
      exact (PadicInt.nonarchimedean _ _).trans
        (max_le hw (by simpa [norm_sub_rev] using hzd))
  rw [hball_eq, Finset.sum_eq_single m₀
    (fun m _ hne ↦ by
      rw [Set.indicator_of_notMem fun hzm ↦
        Set.disjoint_left.mp (padicCoset_pairwiseDisjoint p ℓ trivial trivial hne) hzm hzm₀,
        mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hzm₀, Pi.one_apply, mul_one]

/-- `breadthLevelAvg p f ℓ` belongs to `cosetSubspace p ℓ` (L1889–1891). -/
theorem breadthLevelAvg_mem_cosetSubspace (f : Lp ℂ 2 (padicIntHaar p)) (ℓ : ℕ) :
    breadthLevelAvg p f ℓ ∈ cosetSubspace p ℓ := by
  rw [breadthLevelAvg_eq_cosetSum]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- `constComponent p f` belongs to `cosetSubspace p 0` (and hence every `cosetSubspace p d`). -/
theorem constComponent_mem_cosetSubspace (f : Lp ℂ 2 (padicIntHaar p)) (d : ℕ) :
    constComponent p f ∈ cosetSubspace p d := by
  rw [← breadthLevelAvg_zero]
  exact cosetSubspace_mono p (Nat.zero_le d) (breadthLevelAvg_mem_cosetSubspace p f 0)

/-- `breadthComponent p f r` belongs to `cosetSubspace p d` whenever `r < d`. -/
theorem breadthComponent_mem_cosetSubspace (f : Lp ℂ 2 (padicIntHaar p)) {r d : ℕ}
    (hrd : r < d) : breadthComponent p f r ∈ cosetSubspace p d := by
  rw [breadthComponent_eq_sub_breadthLevelAvg]
  exact Submodule.sub_mem _
    (cosetSubspace_mono p hrd (breadthLevelAvg_mem_cosetSubspace p f (r + 1)))
    (cosetSubspace_mono p (Nat.le_of_lt hrd) (breadthLevelAvg_mem_cosetSubspace p f r))

end BreadthwiseDecomposition

end

end Papers.arxiv_2608_02103
