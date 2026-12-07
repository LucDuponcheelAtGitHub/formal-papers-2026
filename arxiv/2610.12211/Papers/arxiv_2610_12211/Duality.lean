module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12211.Benchmark

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Rate–Distortion Duality, Gibbs Representation, and Finite Certificates

Formalizes Appendix C (`app:duality`), the shape of `Rn` (`app:calls`), and Appendix U finite
primal/dual certificates (`app:compute`) from `arXiv:2610.12211v1`: eq. (4) attainment and shape,
eq. (18) KL decomposition and Gibbs KKT/channel/bridge eq. (23), Appendix U certificates, eq. (17)
Gibbs strong duality, eq. (5) reference-prior dual, and strict monotonicity on `[V_n(q), 1]`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

section Helpers

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma toReal_pos_of_mem_support {α : Type*} {p : PMF α} {x : α} (hx : x ∈ p.support) :
    0 < (p x).toReal := ENNReal.toReal_pos ((p.mem_support_iff x).mp hx) (p.apply_ne_top x)

private lemma toReal_pos_of_subset {α : Type*} {p q : PMF α} (hpq : p.support ⊆ q.support)
    {x : α} (hx : 0 < (p x).toReal) : 0 < (q x).toReal :=
  toReal_pos_of_mem_support (hpq ((p.mem_support_iff x).mpr fun h0 ↦ by simp [h0] at hx))

private lemma channelOutputPMF_pos {Θ α : Type*} [Finite Θ] {q : PMF Θ} {W : DiscreteChannel Θ α}
    {θ : Θ} {L : α} (hq : 0 < (q θ).toReal) (hw : 0 < (W θ L).toReal) :
    0 < (channelOutputPMF q W L).toReal := by
  let _ := Fintype.ofFinite Θ; rw [toReal_channelOutputPMF_apply]
  refine lt_of_lt_of_le (mul_pos hq hw) (Finset.single_le_sum (f := fun θ' ↦ (q θ').toReal *
    (W θ' L).toReal) (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_)
  exact mem_univ θ

private lemma toReal_mix_apply {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF α) (x : α) :
    (p₁.mix hab p₂ x).toReal = (a : ℝ) * (p₁ x).toReal + (b : ℝ) * (p₂ x).toReal := by
  rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top x))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₂.apply_ne_top x)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma sum_channel_const_left {Θ α : Type*} [Fintype α] (q : PMF Θ)
    (W : DiscreteChannel Θ α) (θ : Θ) (c : ℝ) :
    ∑ L : α, (q θ).toReal * (W θ L).toReal * c = (q θ).toReal * c := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, (W θ).sum_toReal_eq_one, mul_one]

private lemma sum_channel_cov {Θ Y : Type*} [Fintype Θ] [Fintype Y] {n : ℕ} (f : Θ → Y → Bool)
    (q : PMF Θ) (W : DiscreteChannel Θ (ListCand Y n)) (β : ℝ) :
    ∑ θ : Θ, ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * (β * cov f θ L.val) =
      β * listCov f q W := by
  rw [listCov_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ ↦ by ring

private lemma sum_channelOutput_mul_pos {Θ α : Type*} [Fintype α] (q : PMF Θ)
    (W : DiscreteChannel Θ α) {h : α → ℝ} (hpos : ∀ L, 0 < h L) :
    0 < ∑ L : α, (channelOutputPMF q W L).toReal * h L := by
  obtain ⟨L₀, hL₀⟩ := (channelOutputPMF q W).support_nonempty
  exact lt_of_lt_of_le (mul_pos (toReal_pos_of_mem_support hL₀) (hpos L₀)) (Finset.single_le_sum
    (fun L _ ↦ mul_nonneg ENNReal.toReal_nonneg (hpos L).le) (mem_univ L₀))

private lemma pmf_sum_mul_eq_one_imp {α : Type*} [Fintype α] {μ : PMF α} {g : α → ℝ}
    (hg1 : ∀ a, g a ≤ 1) (hsum : ∑ a : α, (μ a).toReal * g a = 1) {a : α} (ha : μ a ≠ 0) :
    g a = 1 := by
  have hdiff : ∑ a' : α, (μ a').toReal * (1 - g a') = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μ.sum_toReal_eq_one, hsum, sub_self]
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hg1 a'))).mp hdiff a (mem_univ a)
  exact (mul_eq_zero.mp ht).elim (fun h0 ↦ absurd h0 (ENNReal.toReal_pos ha
    (μ.apply_ne_top a)).ne') fun h1 ↦ (sub_eq_zero.mp h1).symm

private lemma real_log_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, a i ≠ 0 → b i ≠ 0) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / ∑ i ∈ s, b i) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  have hbits := log_sum_le_bits s a b ha hb hab
  simp_rw [Real.logb, ← mul_div_assoc, ← Finset.sum_div] at hbits
  exact (div_le_div_iff_of_pos_right log_two_pos).mp hbits

private lemma log_two_mul_logb_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≠ 0 → 0 < b) (hc : 0 < c) :
    a * Real.log (a / (b * c)) = Real.log 2 * (a * Real.logb 2 (a / b)) - a * Real.log c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp
  have hb_pos := hb ha_pos.ne'; have h2 := log_two_pos.ne'
  rw [div_mul_eq_div_div, Real.log_div (div_pos ha_pos hb_pos).ne' hc.ne', Real.logb]; field_simp

private def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {m | (∀ a, 0 ≤ m a) ∧ ∑ a : α, m a = 1}

private lemma isCompact_probSimplex (α : Type*) [Fintype α] : IsCompact (probSimplex α) := by
  have hcl : IsClosed (probSimplex α) := by
    rw [show probSimplex α = (⋂ a : α, {m : α → ℝ | 0 ≤ m a}) ∩ {m : α → ℝ | ∑ a : α, m a = 1}
      by ext m; simp [probSimplex]]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  exact isCompact_Icc.of_isClosed_subset hcl fun m ⟨hm0, hm1⟩ ↦ ⟨hm0, fun a ↦
    (Finset.single_le_sum (f := m) (fun a' _ ↦ hm0 a') (mem_univ a)).trans_eq hm1⟩

private def pmfOfSimplex {α : Type*} [Fintype α] (m : α → ℝ) (hm : m ∈ probSimplex α) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (m a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hm.1 a), hm.2, ENNReal.ofReal_one])

private lemma toReal_pmfOfSimplex {α : Type*} [Fintype α] {m : α → ℝ} (hm : m ∈ probSimplex α)
    (a : α) : (pmfOfSimplex m hm a).toReal = m a := by
  rw [pmfOfSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hm.1 a)]

private def chanSimplex (Θ α : Type*) [Fintype α] : Set (Θ → α → ℝ) :=
  Set.univ.pi fun _ ↦ probSimplex α

private def chanOfReal {Θ α : Type*} [Fintype α] (w : Θ → α → ℝ) (hw : w ∈ chanSimplex Θ α) :
    DiscreteChannel Θ α := fun θ ↦ pmfOfSimplex (w θ) (hw θ (Set.mem_univ θ))

private def chanToReal {Θ α : Type*} (W : DiscreteChannel Θ α) : Θ → α → ℝ :=
  fun θ L ↦ (W θ L).toReal

private lemma chanToReal_mem {Θ α : Type*} [Fintype α] (W : DiscreteChannel Θ α) :
    chanToReal W ∈ chanSimplex Θ α :=
  fun θ _ ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, (W θ).sum_toReal_eq_one⟩

end Helpers

/-! ### Eq. (4) attainment and shape of $\mathcal{R}_n(q, \cdot)$ -/

section AttainmentAndShape

variable {Θ Y : Type*} [Fintype Θ] [Fintype Y]

private def covPoly {n : ℕ} (f : Θ → Y → Bool) (q : PMF Θ) (w : Θ → ListCand Y n → ℝ) : ℝ :=
  ∑ θ : Θ, ∑ L : ListCand Y n, (q θ).toReal * w θ L * cov f θ L.val

private def miPoly {α : Type*} [Fintype α] (q : PMF Θ) (w : Θ → α → ℝ) : ℝ :=
  ((∑ L : α, Real.negMulLog (∑ θ : Θ, (q θ).toReal * w θ L)) -
    ∑ θ : Θ, (q θ).toReal * ∑ L : α, Real.negMulLog (w θ L)) / Real.log 2

private lemma miPoly_chanToReal {α : Type*} [Fintype α] (q : PMF Θ) (W : DiscreteChannel Θ α) :
    miPoly q (chanToReal W) = channelMutualInfo q W := by
  rw [channelMutualInfo_def]; simp_rw [pmfShannonEntropyReal_def, toReal_channelOutputPMF_apply]
  rfl

private lemma chanSeq_subseq_tendsto {n : ℕ} (f : Θ → Y → Bool) (q : PMF Θ)
    (W : ℕ → DiscreteChannel Θ (ListCand Y n)) :
    ∃ (Wstar : DiscreteChannel Θ (ListCand Y n)) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ listCov f q (W (φ k))) Filter.atTop (nhds (listCov f q Wstar)) ∧
      Filter.Tendsto (fun k ↦ channelMutualInfo q (W (φ k))) Filter.atTop
        (nhds (channelMutualInfo q Wstar)) := by
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ_pi fun _ : Θ ↦ isCompact_probSimplex (ListCand Y n)).tendsto_subseq
      fun k ↦ chanToReal_mem (W k)
  let Wstar : DiscreteChannel Θ (ListCand Y n) := chanOfReal w hw_mem
  have hchan : chanToReal Wstar = w :=
    funext fun θ ↦ funext fun L ↦ toReal_pmfOfSimplex (hw_mem θ (Set.mem_univ θ)) L
  have hcov (W' : DiscreteChannel Θ (ListCand Y n)) :
      covPoly f q (chanToReal W') = listCov f q W' := (listCov_def f q W').symm
  have h1 := ((by unfold covPoly; fun_prop : Continuous (covPoly f q (n := n)))).continuousAt
    |>.tendsto.comp hφ_lim
  have h2 := ((by unfold miPoly; fun_prop :
    Continuous (miPoly (α := ListCand Y n) q))).continuousAt.tendsto.comp hφ_lim
  rw [← hchan, hcov] at h1; rw [← hchan, miPoly_chanToReal] at h2
  exact ⟨Wstar, φ, hφ_mono, by simpa only [Function.comp_def, hcov] using h1,
    by simpa only [Function.comp_def, miPoly_chanToReal] using h2⟩

private lemma exists_full_cov_channel (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (hacc : ∀ θ, ∃ y, f θ y = true) :
    ∃ W : DiscreteChannel Θ (ListCand Y n), listCov f q W = 1 := by
  let W : DiscreteChannel Θ (ListCand Y n) := fun θ ↦ PMF.pure ⟨{Classical.choose (hacc θ)}, by
    simp⟩
  refine ⟨W, ?_⟩; rw [listCov_def]
  have hrow (θ : Θ) :
      (∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * cov f θ L.val) = (q θ).toReal := by
    let Lθ : ListCand Y n := ⟨{Classical.choose (hacc θ)}, by simp⟩
    rw [Finset.sum_eq_single Lθ (fun _ _ hne ↦ by simp [W, Lθ, PMF.pure_apply, hne])
      (fun hm ↦ (hm (mem_univ Lθ)).elim)]
    simp [W, Lθ, cov_of_covers ⟨_, mem_singleton_self _, Classical.choose_spec (hacc θ)⟩]
  simp_rw [hrow, q.sum_toReal_eq_one]

private lemma listCov_channelMix {n : ℕ} (f : Θ → Y → Bool) (q : PMF Θ) {a b : ℝ≥0}
    (hab : a + b = 1) (W₁ W₂ : DiscreteChannel Θ (ListCand Y n)) :
    listCov f q (channelMix hab W₁ W₂) =
      (a : ℝ) * listCov f q W₁ + (b : ℝ) * listCov f q W₂ := by
  simp only [listCov_def, channelMix_apply, toReal_mix_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun L _ ↦ by ring

/-- Upper bound on $\mathcal{R}_n(q, s)$ from any channel achieving coverage at least `s`. -/
theorem Rn_le_of_le_listCov (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) {s : ℝ}
    {W : DiscreteChannel Θ (ListCand Y n)} (hW : s ≤ listCov f q W) :
    Rn f n q s ≤ channelMutualInfo q W :=
  (Rn_def f n q s).symm ▸
    csInf_le ⟨0, by rintro _ ⟨W', _, rfl⟩; exact channelMutualInfo_nonneg q W'⟩ ⟨W, hW, rfl⟩

/-- Nonnegativity of $\mathcal{R}_n(q, s)$ for all `s`. -/
theorem Rn_nonneg (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (s : ℝ) : 0 ≤ Rn f n q s := by
  rw [Rn_def]; by_cases hne : ({x : ℝ | ∃ W : DiscreteChannel Θ (ListCand Y n),
      s ≤ listCov f q W ∧ x = channelMutualInfo q W}).Nonempty
  · exact le_csInf hne fun _ ⟨W, _, hx⟩ ↦ hx ▸ channelMutualInfo_nonneg q W
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Attainment of eq. (4): for `s ≤ 1`, the infimum defining $\mathcal{R}_n(q, s)$ is achieved. -/
theorem Rn_attained (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    {s : ℝ} (hs : s ≤ 1) :
    ∃ W : DiscreteChannel Θ (ListCand Y n),
      s ≤ listCov f q W ∧ channelMutualInfo q W = Rn f n q s := by
  let F : Set (Θ → ListCand Y n → ℝ) := chanSimplex Θ (ListCand Y n) ∩ {w | s ≤ covPoly f q w}
  have hF_comp : IsCompact F := (isCompact_univ_pi fun _ : Θ ↦
    isCompact_probSimplex (ListCand Y n)).inter_right (isClosed_le continuous_const
      (by unfold covPoly; fun_prop : Continuous (covPoly f q (n := n))))
  obtain ⟨W₁, hW₁⟩ := exists_full_cov_channel f n q hacc
  have hcov (W' : DiscreteChannel Θ (ListCand Y n)) :
      covPoly f q (chanToReal W') = listCov f q W' := (listCov_def f q W').symm
  have hF_ne : F.Nonempty := ⟨chanToReal W₁, chanToReal_mem W₁, by
    change s ≤ covPoly f q (chanToReal W₁); rw [hcov, hW₁]; exact hs⟩
  obtain ⟨w₀, ⟨hw₀_mem, hw₀_cov⟩, hw₀_min⟩ := hF_comp.exists_isMinOn hF_ne
    (by unfold miPoly; fun_prop : Continuous (miPoly (α := ListCand Y n) q)).continuousOn
  let W₀ : DiscreteChannel Θ (ListCand Y n) := chanOfReal w₀ hw₀_mem
  have hchan : chanToReal W₀ = w₀ :=
    funext fun θ ↦ funext fun L ↦ toReal_pmfOfSimplex (hw₀_mem θ (Set.mem_univ θ)) L
  have hcov₀ : s ≤ listCov f q W₀ := by rw [← hcov, hchan]; exact hw₀_cov
  have hleast : IsLeast {x : ℝ | ∃ W : DiscreteChannel Θ (ListCand Y n),
      s ≤ listCov f q W ∧ x = channelMutualInfo q W} (channelMutualInfo q W₀) := by
    refine ⟨⟨W₀, hcov₀, rfl⟩, fun _ ⟨W, hW, hx⟩ ↦ ?_⟩; rw [hx, ← miPoly_chanToReal,
      ← miPoly_chanToReal, hchan]; exact hw₀_min ⟨chanToReal_mem W, by
        change s ≤ covPoly f q (chanToReal W); rwa [hcov]⟩
  exact ⟨W₀, hcov₀, (Rn_def f n q s).symm ▸ hleast.csInf_eq.symm⟩

/-- Monotonicity of $\mathcal{R}_n(q, \cdot)$ on `(-∞, 1]`. -/
theorem Rn_mono (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true)
    {s₁ s₂ : ℝ} (hss : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) : Rn f n q s₁ ≤ Rn f n q s₂ := by
  obtain ⟨W₂, hW₂, hI₂⟩ := Rn_attained f n q hacc hs₂
  exact (Rn_le_of_le_listCov f n q (hss.trans hW₂)).trans_eq hI₂

/-- Convexity of $\mathcal{R}_n(q, \cdot)$ on `Set.Iic 1`. -/
theorem Rn_convexOn (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) :
    ConvexOn ℝ (Set.Iic 1) (Rn f n q) := by
  refine ⟨convex_Iic 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨W₁, hW₁, hI₁⟩ := Rn_attained f n q hacc hs₁
  obtain ⟨W₂, hW₂, hI₂⟩ := Rn_attained f n q hacc hs₂
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩; have hab' : a' + b' = 1 := Subtype.ext hab
  have hcov : a • s₁ + b • s₂ ≤ listCov f q (channelMix hab' W₁ W₂) := by
    rw [listCov_channelMix f q hab', smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hW₁ ha) (mul_le_mul_of_nonneg_left hW₂ hb)
  calc Rn f n q (a • s₁ + b • s₂) ≤ channelMutualInfo q (channelMix hab' W₁ W₂) :=
        Rn_le_of_le_listCov f n q hcov
    _ ≤ a * channelMutualInfo q W₁ + b * channelMutualInfo q W₂ :=
        channelMutualInfo_channelMix_le hab' q W₁ W₂
    _ = a • Rn f n q s₁ + b • Rn f n q s₂ := by rw [hI₁, hI₂, smul_eq_mul, smul_eq_mul]

/-- Zero-information regime: $\mathcal{R}_n(q, s) = 0$ whenever $s \le V_n(q)$. -/
theorem Rn_eq_zero_of_le_Vn (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) {s : ℝ}
    (hs : s ≤ coverageVal f n fun θ ↦ (q θ).toReal) : Rn f n q s = 0 := by
  obtain ⟨L₀, hL₀⟩ := exists_listCand_eq_coverageVal f n fun θ ↦ (q θ).toReal
  let W : DiscreteChannel Θ (ListCand Y n) := fun _ ↦ PMF.pure L₀
  have hcov : listCov f q W = coverageVal f n fun θ ↦ (q θ).toReal := by
    rw [listCov_def, ← hL₀]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_eq_single L₀ (fun _ _ hne ↦ by simp [W, PMF.pure_apply, hne])
      (fun hm ↦ (hm (mem_univ L₀)).elim)]
    simp [W]
  have hI0 : channelMutualInfo q W = 0 := by
    rw [channelMutualInfo_def, channelOutputPMF_def, PMF.bind_const, pmfShannonEntropyReal_pure]
    simp [W]
  exact le_antisymm ((Rn_le_of_le_listCov f n q (hs.trans_eq hcov.symm)).trans_eq hI0)
    (Rn_nonneg f n q s)

/-- Left-continuity of $\mathcal{R}_n(q, \cdot)$ at `s = 1`. -/
theorem Rn_leftContinuous_one (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (hacc : ∀ θ, ∃ y, f θ y = true) :
    Filter.Tendsto (Rn f n q) (nhdsWithin 1 (Set.Iio 1)) (nhds (Rn f n q 1)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; by_contra hnot; push Not at hnot
  obtain ⟨ε, _, hstep⟩ := hnot
  choose x hx_lt hx_dist hx_far using fun k : ℕ ↦ hstep (((k : ℝ) + 1)⁻¹) (by positivity)
  have hRn_le (k : ℕ) : Rn f n q (x k) ≤ Rn f n q 1 - ε := by
    have hdist := hx_far k
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (Rn_mono f n q hacc (hx_lt k).le le_rfl))]
      at hdist
    linarith
  choose W hW_cov hW_I using fun k : ℕ ↦ Rn_attained f n q hacc (hx_lt k).le
  obtain ⟨Wstar, φ, hφ_mono, hcov_t, hmi_t⟩ := chanSeq_subseq_tendsto f q W
  have hx_t : Filter.Tendsto (fun k ↦ x (φ k)) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ (hx_dist (φ k)).trans (lt_of_le_of_lt ?_ (by simpa [one_div] using hN))⟩
    have hk_le : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ_mono.id_le k)
    exact inv_anti₀ (by positivity) (by linarith)
  have hcov1 : 1 ≤ listCov f q Wstar := le_of_tendsto_of_tendsto' hx_t hcov_t fun k ↦ hW_cov (φ k)
  have hmi_le : channelMutualInfo q Wstar ≤ Rn f n q 1 - ε :=
    le_of_tendsto hmi_t (Filter.Eventually.of_forall fun k ↦ (hW_I (φ k)).symm ▸ hRn_le (φ k))
  linarith [Rn_le_of_le_listCov f n q hcov1]

end AttainmentAndShape

/-! ### Eq. (18) KL decomposition and Gibbs variational machinery -/

section GibbsMachinery

/-- Eq. (18) KL divergence identity:
$\sum_\theta q_\theta D(W(\cdot \mid \theta) \| \mu) = I(q, W) + D(qW \| \mu)$. -/
theorem kl_channel_decompose {Θ α : Type*} [Fintype Θ] [Fintype α] (q : PMF Θ)
    (W : DiscreteChannel Θ α) (μ : PMF α) (hsupp : (channelOutputPMF q W).support ⊆ μ.support) :
    ∑ θ : Θ, (q θ).toReal * klPMF (W θ) μ =
      channelMutualInfo q W + klPMF (channelOutputPMF q W) μ := by
  simp_rw [klPMF_eq_sum, channelMutualInfo_eq_sum, Finset.mul_sum]
  have hsplit (θ : Θ) (L : α) : (q θ).toReal * ((W θ L).toReal * Real.logb 2 ((W θ L).toReal /
      (μ L).toReal)) = (q θ).toReal * (W θ L).toReal * Real.logb 2 ((W θ L).toReal /
      (channelOutputPMF q W L).toReal) + ((q θ).toReal * (W θ L).toReal) *
      Real.logb 2 ((channelOutputPMF q W L).toReal / (μ L).toReal) := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hq_pos; · simp [← hq0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W θ L)) with hw0 | hw_pos; · simp [← hw0]
    have hp := channelOutputPMF_pos hq_pos hw_pos; have hm := toReal_pos_of_subset hsupp hp
    rw [show Real.logb 2 ((W θ L).toReal / (μ L).toReal) = Real.logb 2 ((W θ L).toReal /
        (channelOutputPMF q W L).toReal) + Real.logb 2 ((channelOutputPMF q W L).toReal /
        (μ L).toReal) by
      simp only [Real.logb, ← add_div, ← Real.log_mul (div_pos hw_pos hp).ne' (div_pos hp hm).ne']
      congr 2; field_simp]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun L _ ↦ by rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply]

/-- Variational characterization of mutual information: $I(q, W) = \min_\mu \sum_\theta
q_\theta D(W(\cdot \mid \theta) \| \mu)$, attained at $\mu = qW$. -/
theorem channelMutualInfo_isLeast {Θ α : Type*} [Fintype Θ] [Fintype α] (q : PMF Θ)
    (W : DiscreteChannel Θ α) :
    IsLeast {x : ℝ | ∃ μ : PMF α, (channelOutputPMF q W).support ⊆ μ.support ∧
      x = ∑ θ : Θ, (q θ).toReal * klPMF (W θ) μ} (channelMutualInfo q W) :=
  ⟨⟨channelOutputPMF q W, Set.Subset.rfl, by
    rw [kl_channel_decompose q W (channelOutputPMF q W) Set.Subset.rfl, klPMF_self, add_zero]⟩,
    fun _ ⟨μ, hsupp, hx⟩ ↦ hx ▸ (kl_channel_decompose q W μ hsupp).symm ▸
      le_add_of_nonneg_right (klPMF_nonneg hsupp)⟩

/-- Partition function $Z_\theta(\mu) = \sum_L \mu_L e^{\beta c_{\theta L}}$. -/
def gibbsZ {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (β : ℝ)
    (μ : PMF (ListCand Y n)) (θ : Θ) : ℝ :=
  ∑ L : ListCand Y n, (μ L).toReal * Real.exp (β * cov f θ L.val)

lemma gibbsZ_def {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (β : ℝ)
    (μ : PMF (ListCand Y n)) (θ : Θ) :
    gibbsZ f n β μ θ = ∑ L : ListCand Y n, (μ L).toReal * Real.exp (β * cov f θ L.val) := by rfl

lemma gibbsZ_pos {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (β : ℝ)
    (μ : PMF (ListCand Y n)) (θ : Θ) : 0 < gibbsZ f n β μ θ := by
  obtain ⟨L₀, hL₀⟩ := μ.support_nonempty
  exact lt_of_lt_of_le (mul_pos (toReal_pos_of_mem_support hL₀) (Real.exp_pos _))
    (Finset.single_le_sum (f := fun L : ListCand Y n ↦ (μ L).toReal * Real.exp (β * cov f θ L.val))
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (mem_univ L₀))

/-- Dual Gibbs objective $F_\beta(\mu) = \sum_\theta q_\theta \ln Z_\theta(\mu)$ in nats. -/
def gibbsF {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (β : ℝ)
    (μ : PMF (ListCand Y n)) : ℝ := ∑ θ : Θ, (q θ).toReal * Real.log (gibbsZ f n β μ θ)

lemma gibbsF_def {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (β : ℝ) (μ : PMF (ListCand Y n)) :
    gibbsF f n q β μ = ∑ θ : Θ, (q θ).toReal * Real.log (gibbsZ f n β μ θ) := by rfl

/-- Gradient $g_L(\mu) = \sum_\theta q_\theta e^{\beta c_{\theta L}} / Z_\theta(\mu)$. -/
def gibbsGrad {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (β : ℝ) (μ : PMF (ListCand Y n)) (L : ListCand Y n) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ

lemma gibbsGrad_def {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (β : ℝ) (μ : PMF (ListCand Y n)) (L : ListCand Y n) : gibbsGrad f n q β μ L =
    ∑ θ : Θ, (q θ).toReal * Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ := by rfl

lemma gibbsGrad_nonneg {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (β : ℝ) (μ : PMF (ListCand Y n)) (L : ListCand Y n) :
    0 ≤ gibbsGrad f n q β μ L := Finset.sum_nonneg fun θ _ ↦
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (gibbsZ_pos f n β μ θ).le

lemma gibbsGrad_pos {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (β : ℝ) (μ : PMF (ListCand Y n)) (L : ListCand Y n) : 0 < gibbsGrad f n q β μ L := by
  obtain ⟨θ₀, hθ₀⟩ := q.support_nonempty
  exact lt_of_lt_of_le (div_pos (mul_pos (toReal_pos_of_mem_support hθ₀) (Real.exp_pos _))
    (gibbsZ_pos f n β μ θ₀)) (Finset.single_le_sum (f := fun θ ↦ (q θ).toReal *
    Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ) (fun θ _ ↦ div_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (gibbsZ_pos f n β μ θ).le) (mem_univ θ₀))

private lemma sum_mul_gibbsGrad {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (β : ℝ) (μ : PMF (ListCand Y n)) :
    ∑ L : ListCand Y n, (μ L).toReal * gibbsGrad f n q β μ L = 1 := by
  simp_rw [gibbsGrad_def, Finset.mul_sum]; rw [Finset.sum_comm]
  have hrow (θ : Θ) : (∑ L : ListCand Y n, (μ L).toReal * ((q θ).toReal *
      Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ)) = (q θ).toReal := by
    rw [show (∑ L : ListCand Y n, (μ L).toReal * ((q θ).toReal * Real.exp (β * cov f θ L.val) /
        gibbsZ f n β μ θ)) = (q θ).toReal / gibbsZ f n β μ θ * gibbsZ f n β μ θ by
      rw [gibbsZ_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ ↦ by ring]
    exact div_mul_cancel₀ _ (gibbsZ_pos f n β μ θ).ne'
  simp_rw [hrow, q.sum_toReal_eq_one]

/-- Maximum value $\max_\mu F_\beta(\mu)$ of the Gibbs objective over `PMF (ListCand Y n)`. -/
def gibbsFMax {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (β : ℝ) : ℝ := sSup (Set.range fun μ : PMF (ListCand Y n) ↦ gibbsF f n q β μ)

lemma gibbsFMax_def {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ)
    (β : ℝ) :
    gibbsFMax f n q β =
      sSup (Set.range fun μ : PMF (ListCand Y n) ↦ gibbsF f n q β μ) := by rfl

/-- Existence of a maximizer `μ* : PMF (ListCand Y n)` attaining `gibbsFMax f n q β`. -/
theorem exists_gibbsF_eq_gibbsFMax {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool)
    (n : ℕ) (q : PMF Θ) (β : ℝ) : ∃ μ : PMF (ListCand Y n), gibbsF f n q β μ = gibbsFMax f n q β ∧
      ∀ μ' : PMF (ListCand Y n), gibbsF f n q β μ' ≤ gibbsF f n q β μ := by
  have hΔ_ne : (probSimplex (ListCand Y n)).Nonempty :=
    ⟨fun L ↦ ((PMF.pure (default : ListCand Y n) : PMF (ListCand Y n)) L).toReal,
      fun _ ↦ ENNReal.toReal_nonneg, (PMF.pure (default : ListCand Y n)).sum_toReal_eq_one⟩
  have hZ_ne (m : ListCand Y n → ℝ) (hm : m ∈ probSimplex (ListCand Y n)) (θ : Θ) :
      (∑ L : ListCand Y n, m L * Real.exp (β * cov f θ L.val)) ≠ 0 := by
    obtain ⟨L₀, hL₀⟩ : ∃ L : ListCand Y n, m L ≠ 0 := by
      by_contra h; push Not at h
      have h0 : ∑ L : ListCand Y n, m L = 0 :=
        Finset.sum_eq_zero (s := (Finset.univ : Finset (ListCand Y n))) fun L _ ↦ h L
      linarith [hm.2]
    exact (lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hm.1 L₀) hL₀.symm) (Real.exp_pos _))
      (Finset.single_le_sum (f := fun L : ListCand Y n ↦ m L * Real.exp (β * cov f θ L.val))
        (fun L _ ↦ mul_nonneg (hm.1 L) (Real.exp_pos _).le) (mem_univ L₀))).ne'
  let obj : (ListCand Y n → ℝ) → ℝ := fun m ↦
    ∑ θ : Θ, (q θ).toReal * Real.log (∑ L : ListCand Y n, m L * Real.exp (β * cov f θ L.val))
  have hcont : ContinuousOn obj (probSimplex (ListCand Y n)) :=
    continuousOn_finsetSum Finset.univ fun θ _ ↦
      (continuousOn_const (c := (q θ).toReal)).mul
        (ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun m hm ↦ hZ_ne m hm θ)
  obtain ⟨mstar, hmstar_mem, hm_max⟩ :=
    (isCompact_probSimplex (ListCand Y n)).exists_isMaxOn hΔ_ne hcont
  let μstar := pmfOfSimplex mstar hmstar_mem
  have hm_eq (L : ListCand Y n) : (μstar L).toReal = mstar L := toReal_pmfOfSimplex hmstar_mem L
  have hmax (μ' : PMF (ListCand Y n)) : gibbsF f n q β μ' ≤ gibbsF f n q β μstar := by
    have h1 : gibbsF f n q β μ' = obj (fun L ↦ (μ' L).toReal) := rfl
    have h2 : gibbsF f n q β μstar = obj mstar := by simp [obj, gibbsF_def, gibbsZ_def, hm_eq]
    rw [h1, h2]
    exact hm_max ⟨fun _ ↦ ENNReal.toReal_nonneg, μ'.sum_toReal_eq_one⟩
  have hgr : IsGreatest (Set.range fun μ : PMF (ListCand Y n) ↦ gibbsF f n q β μ)
      (gibbsF f n q β μstar) := ⟨⟨μstar, rfl⟩, by rintro _ ⟨μ', rfl⟩; exact hmax μ'⟩
  exact ⟨μstar, (gibbsFMax_def f n q β).symm ▸ hgr.csSup_eq.symm, hmax⟩

lemma gibbsF_le_gibbsFMax {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (β : ℝ) (μ : PMF (ListCand Y n)) : gibbsF f n q β μ ≤ gibbsFMax f n q β :=
  let ⟨_, hstar, hmax⟩ := exists_gibbsF_eq_gibbsFMax f n q β; (hmax μ).trans_eq hstar

/-- Simplex KKT first-order optimality for `gibbsF`: at a maximizer `μ`, `gibbsGrad ≤ 1`
everywhere with equality on `μ.support`. -/
theorem gibbsF_max_kkt {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (β : ℝ) {μ : PMF (ListCand Y n)}
    (hmax : ∀ μ' : PMF (ListCand Y n), gibbsF f n q β μ' ≤ gibbsF f n q β μ) :
    (∀ L : ListCand Y n, gibbsGrad f n q β μ L ≤ 1) ∧
      (∀ L : ListCand Y n, μ L ≠ 0 → gibbsGrad f n q β μ L = 1) := by
  classical
  have hle (L : ListCand Y n) : gibbsGrad f n q β μ L ≤ 1 := by
    let Z := gibbsZ f n β μ; let E : Θ → ℝ := fun θ ↦ Real.exp (β * cov f θ L.val)
    let φ : ℝ → ℝ := fun t ↦ ∑ θ : Θ, (q θ).toReal * Real.log ((1 - t) * Z θ + t * E θ)
    have hderiv : HasDerivAt φ (gibbsGrad f n q β μ L - 1) 0 := by
      have hterm (θ : Θ) : HasDerivAt (fun t ↦ (q θ).toReal * Real.log ((1 - t) * Z θ + t * E θ))
          ((q θ).toReal * ((E θ - Z θ) / Z θ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * Z θ + t * E θ) (E θ - Z θ) 0 := by
          rw [show E θ - Z θ = (0 - 1) * Z θ + 1 * E θ by ring]
          exact (((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (Z θ)).add
            ((hasDerivAt_id 0).mul_const (E θ))
        simpa using (hlin.log (by simpa using (gibbsZ_pos f n β μ θ).ne')).const_mul (q θ).toReal
      have hval : (∑ θ : Θ, (q θ).toReal * ((E θ - Z θ) / Z θ)) = gibbsGrad f n q β μ L - 1 := by
        rw [gibbsGrad_def, ← q.sum_toReal_eq_one, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        have hZ := (gibbsZ_pos f n β μ θ).ne'; dsimp [E, Z]; field_simp [hZ]
      simpa [φ, hval] using HasDerivAt.fun_sum fun θ (_ : θ ∈ Finset.univ) ↦ hterm θ
    have hnhds : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1))
        (nhds (gibbsGrad f n q β μ L - 1)) := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht.1)
    have h_le0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, slope φ 0 t ≤ 0 := fun t ht ↦ by
      let s' : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht.2.le⟩; let t' : ℝ≥0 := ⟨t, ht.1.le⟩
      have hst : s' + t' = 1 := Subtype.ext (show (1 - t) + t = 1 by ring)
      let μt : PMF (ListCand Y n) := μ.mix hst (PMF.pure L)
      have hmix (L' : ListCand Y n) :
          (μt L').toReal = (1 - t) * (μ L').toReal + t * if L' = L then 1 else 0 := by
        have hs' : (s' : ℝ) = 1 - t := rfl
        have ht' : (t' : ℝ) = t := rfl
        dsimp only [μt]; rw [toReal_mix_apply, hs', ht', PMF.pure_apply]
        by_cases h : L' = L <;> simp [h]
      have hZ_eq (θ : Θ) : gibbsZ f n β μt θ = (1 - t) * Z θ + t * E θ := by
        simp only [gibbsZ_def, hmix, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]; rfl
      have h1 : φ t = gibbsF f n q β μt := by simp [φ, gibbsF_def, hZ_eq]
      have h0 : φ 0 = gibbsF f n q β μ := by simp [φ, gibbsF_def, Z]
      rw [slope_def_field, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h1 ▸ h0 ▸ hmax μt)) ht.1.le
    have : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
    linarith [le_of_tendsto hnhds (eventually_nhdsWithin_of_forall h_le0)]
  exact ⟨hle, fun L hL ↦ pmf_sum_mul_eq_one_imp hle (sum_mul_gibbsGrad f n q β μ) hL⟩

/-- Gibbs conditional channel $W_{\beta,\mu}(L \mid \theta) = \mu_L e^{\beta c_{\theta L}} /
Z_\theta(\mu)$. -/
def gibbsChannel {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (β : ℝ)
    (μ : PMF (ListCand Y n)) : DiscreteChannel Θ (ListCand Y n) := fun θ ↦ PMF.ofFintype
  (fun L ↦ ENNReal.ofReal ((μ L).toReal * Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun L _ ↦ div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (Real.exp_pos _).le) (gibbsZ_pos f n β μ θ).le, ← Finset.sum_div, ← gibbsZ_def,
      div_self (gibbsZ_pos f n β μ θ).ne', ENNReal.ofReal_one])

lemma toReal_gibbsChannel_apply {Θ Y : Type*} [Fintype Y] (f : Θ → Y → Bool) (n : ℕ) (β : ℝ)
    (μ : PMF (ListCand Y n)) (θ : Θ) (L : ListCand Y n) : (gibbsChannel f n β μ θ L).toReal =
    (μ L).toReal * Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ := by
  rw [gibbsChannel, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg
    ENNReal.toReal_nonneg (Real.exp_pos _).le) (gibbsZ_pos f n β μ θ).le)]

lemma support_channelOutputPMF_gibbsChannel_subset {Θ Y : Type*} [Finite Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (β : ℝ) (μ : PMF (ListCand Y n)) :
    (channelOutputPMF q (gibbsChannel f n β μ)).support ⊆ μ.support := by
  let _ := Fintype.ofFinite Θ; intro L hL; by_contra hnot
  have hμ0 : (μ L).toReal = 0 := by simp [(μ.apply_eq_zero_iff L).mpr hnot]
  exact (toReal_pos_of_mem_support hL).ne' (by
    rw [toReal_channelOutputPMF_apply]
    exact Finset.sum_eq_zero fun θ _ ↦ by simp [toReal_gibbsChannel_apply, hμ0])

lemma toReal_channelOutputPMF_gibbsChannel {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (β : ℝ) (μ : PMF (ListCand Y n)) (L : ListCand Y n) :
    (channelOutputPMF q (gibbsChannel f n β μ) L).toReal =
      (μ L).toReal * gibbsGrad f n q β μ L := by
  rw [toReal_channelOutputPMF_apply, gibbsGrad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [toReal_gibbsChannel_apply]; ring

/-- At a maximizer `μ` of `gibbsF`, `gibbsChannel f n β μ` has exact output marginal `μ`. -/
theorem channelOutputPMF_gibbsChannel_eq_of_max {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) (β : ℝ) {μ : PMF (ListCand Y n)}
    (hmax : ∀ μ' : PMF (ListCand Y n), gibbsF f n q β μ' ≤ gibbsF f n q β μ) :
    channelOutputPMF q (gibbsChannel f n β μ) = μ := by
  have hkkt := (gibbsF_max_kkt f n q β hmax).2
  refine PMF.ext fun L ↦ (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF q _).apply_ne_top L)
    (μ.apply_ne_top L)).mp ?_
  rw [toReal_channelOutputPMF_gibbsChannel]
  by_cases hL : μ L = 0 <;> [simp [hL]; rw [hkkt L hL, mul_one]]

private lemma exp_mul_cov {Θ Y : Type*} (f : Θ → Y → Bool) (β : ℝ) (θ : Θ) (L : Finset Y) :
    Real.exp (β * cov f θ L) = 1 + (Real.exp β - 1) * cov f θ L := by
  rw [cov_def]; split_ifs <;> simp

private lemma gibbsF_le_klPMF_add_log_coverageVal {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (f : Θ → Y → Bool) (n : ℕ) (q : PMF Θ) {β : ℝ} (hβ : 0 ≤ β) (μ : PMF (ListCand Y n))
    {r : PMF Θ} (hqr : q.support ⊆ r.support) : gibbsF f n q β μ ≤ Real.log 2 * klPMF q r +
      Real.log (1 + (Real.exp β - 1) * coverageVal f n fun θ ↦ (r θ).toReal) := by
  have hb_nn (θ : Θ) : 0 ≤ (r θ).toReal * gibbsZ f n β μ θ :=
    mul_nonneg ENNReal.toReal_nonneg (gibbsZ_pos f n β μ θ).le
  have hlog := real_log_sum_le Finset.univ (fun θ ↦ (q θ).toReal) (fun θ ↦ (r θ).toReal *
    gibbsZ f n β μ θ) (fun _ _ ↦ ENNReal.toReal_nonneg) (fun θ _ ↦ hb_nn θ) (fun θ _ hq0 ↦
    mul_ne_zero (toReal_pos_of_subset hqr (lt_of_le_of_ne ENNReal.toReal_nonneg hq0.symm)).ne'
      (gibbsZ_pos f n β μ θ).ne')
  rw [q.sum_toReal_eq_one, one_mul, one_div, Real.log_inv] at hlog
  have hsplit : (∑ θ : Θ, (q θ).toReal * Real.log ((q θ).toReal /
      ((r θ).toReal * gibbsZ f n β μ θ))) = Real.log 2 * klPMF q r - gibbsF f n q β μ := by
    rw [klPMF_eq_sum, gibbsF_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun θ _ ↦ log_two_mul_logb_eq ENNReal.toReal_nonneg (fun hq0 ↦
      toReal_pos_of_subset hqr (lt_of_le_of_ne ENNReal.toReal_nonneg hq0.symm))
      (gibbsZ_pos f n β μ θ)
  have hsum_b_pos : 0 < ∑ θ : Θ, (r θ).toReal * gibbsZ f n β μ θ := by
    obtain ⟨θ₀, hθ₀⟩ := r.support_nonempty
    exact lt_of_lt_of_le (mul_pos (toReal_pos_of_mem_support hθ₀) (gibbsZ_pos f n β μ θ₀))
      (Finset.single_le_sum (fun θ _ ↦ hb_nn θ) (mem_univ θ₀))
  have hsum_b_le : (∑ θ : Θ, (r θ).toReal * gibbsZ f n β μ θ) ≤
      1 + (Real.exp β - 1) * coverageVal f n fun θ ↦ (r θ).toReal := by
    simp_rw [gibbsZ_def, Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ L : ListCand Y n, ∑ θ : Θ, (r θ).toReal * ((μ L).toReal * Real.exp (β * cov f θ L.val))
        = ∑ L : ListCand Y n, (μ L).toReal * (1 + (Real.exp β - 1) *
            ∑ θ : Θ, (r θ).toReal * cov f θ L.val) := Finset.sum_congr rfl fun L _ ↦ by
          simp_rw [mul_left_comm (r _).toReal (μ L).toReal, ← Finset.mul_sum]; congr 1
          simp_rw [exp_mul_cov, mul_add, mul_one, Finset.sum_add_distrib, r.sum_toReal_eq_one,
            mul_left_comm (r _).toReal (Real.exp β - 1), ← Finset.mul_sum]
      _ ≤ ∑ L : ListCand Y n, (μ L).toReal * (1 + (Real.exp β - 1) * coverageVal f n fun θ ↦
            (r θ).toReal) := Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_left (by
              have hle := sum_cov_le_coverageVal f n (fun θ ↦ (r θ).toReal) L
              have hexp : 0 ≤ Real.exp β - 1 := sub_nonneg.mpr (Real.one_le_exp hβ); nlinarith)
            ENNReal.toReal_nonneg
      _ = 1 + (Real.exp β - 1) * coverageVal f n fun θ ↦ (r θ).toReal := by
          rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
  linarith [Real.log_le_log hsum_b_pos hsum_b_le]

/-- Eq. (23) Gibbs-to-prior bridge: $\max_\mu F_\beta(\mu) = \inf_{r:\, q \ll r}
\{D_{\mathrm{nat}}(q \| r) + \ln(1 + (e^\beta - 1) V_n(r))\}$. -/
theorem gibbs_bridge {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) {β : ℝ} (hβ : 0 ≤ β) : gibbsFMax f n q β = sInf {x : ℝ | ∃ r : PMF Θ,
      q.support ⊆ r.support ∧ x = Real.log 2 * klPMF q r +
        Real.log (1 + (Real.exp β - 1) * coverageVal f n fun θ ↦ (r θ).toReal)} := by
  obtain ⟨μ, hμ_eq, hμ_max⟩ := exists_gibbsF_eq_gibbsFMax f n q β
  have hkkt := gibbsF_max_kkt f n q β hμ_max
  let w : Θ → ℝ := fun θ ↦ (q θ).toReal / gibbsZ f n β μ θ
  have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦ div_nonneg ENNReal.toReal_nonneg (gibbsZ_pos f n β μ θ).le
  have hw_pos : 0 < ∑ θ : Θ, w θ := by
    obtain ⟨θ₀, hθ₀⟩ := q.support_nonempty
    exact lt_of_lt_of_le (div_pos (toReal_pos_of_mem_support hθ₀) (gibbsZ_pos f n β μ θ₀))
      (Finset.single_le_sum (fun θ _ ↦ hw_nn θ) (mem_univ θ₀))
  set C₀ : ℝ := ∑ θ : Θ, w θ; let rstar : PMF Θ := weightPMF w hw_nn hw_pos
  have hrstar_toReal : ∀ θ : Θ, (rstar θ).toReal = w θ / C₀ := weightPMF_toReal w hw_nn hw_pos
  have hrstar_supp : q.support ⊆ rstar.support := fun θ hθ ↦ by
    rw [PMF.mem_support_iff]; intro h0; have htr : (rstar θ).toReal = 0 := by simp [h0]
    rw [hrstar_toReal] at htr; exact (div_pos (toReal_pos_of_mem_support hθ)
      (gibbsZ_pos f n β μ θ)).ne' ((div_eq_zero_iff.mp htr).resolve_right hw_pos.ne')
  have hkl : Real.log 2 * klPMF q rstar = gibbsFMax f n q β + Real.log C₀ := by
    rw [← hμ_eq, gibbsF_def, klPMF_eq_sum, Finset.mul_sum,
      show Real.log C₀ = ∑ θ : Θ, (q θ).toReal * Real.log C₀ by
        rw [← Finset.sum_mul, q.sum_toReal_eq_one, one_mul], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hq_pos; · simp [← hq0]
    have hZ_pos := gibbsZ_pos f n β μ θ; have h2 := log_two_pos.ne'
    have hdiv : (q θ).toReal / (rstar θ).toReal = gibbsZ f n β μ θ * C₀ := by
      rw [hrstar_toReal]; dsimp [w]; field_simp [hq_pos.ne', hZ_pos.ne', hw_pos.ne']
    rw [Real.logb, hdiv, Real.log_mul hZ_pos.ne' hw_pos.ne']; field_simp
  have hcov : 1 + (Real.exp β - 1) * coverageVal f n (fun θ ↦ (rstar θ).toReal) = C₀⁻¹ := by
    have hlin (L : ListCand Y n) :
        1 + (Real.exp β - 1) * ∑ θ : Θ, (rstar θ).toReal * cov f θ L.val =
          gibbsGrad f n q β μ L / C₀ := by
      rw [gibbsGrad_def, Finset.sum_div]
      calc 1 + (Real.exp β - 1) * ∑ θ : Θ, (rstar θ).toReal * cov f θ L.val
          = ∑ θ : Θ, (rstar θ).toReal * (1 + (Real.exp β - 1) * cov f θ L.val) := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib, rstar.sum_toReal_eq_one,
              Finset.mul_sum, mul_left_comm (Real.exp β - 1)]
        _ = ∑ θ : Θ, (q θ).toReal * Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ / C₀ :=
            Finset.sum_congr rfl fun θ _ ↦ by rw [← exp_mul_cov, hrstar_toReal]; dsimp [w]; ring
    have hexp_nn : 0 ≤ Real.exp β - 1 := sub_nonneg.mpr (Real.one_le_exp hβ)
    refine le_antisymm ?_ ?_
    · obtain ⟨L, hL⟩ := exists_listCand_eq_coverageVal f n fun θ ↦ (rstar θ).toReal
      rw [← hL, hlin L, ← one_div]; exact div_le_div_of_nonneg_right (hkkt.1 L) hw_pos.le
    · obtain ⟨L₀, hL₀⟩ := μ.support_nonempty
      have h1 : (1 : ℝ) = gibbsGrad f n q β μ L₀ := (hkkt.2 L₀ ((μ.mem_support_iff L₀).mp hL₀)).symm
      have h2 : C₀⁻¹ = 1 + (Real.exp β - 1) * ∑ θ : Θ, (rstar θ).toReal * cov f θ L₀.val := by
        rw [hlin L₀, ← h1, one_div]
      have hle := sum_cov_le_coverageVal f n (fun θ ↦ (rstar θ).toReal) L₀; nlinarith
  have hval : Real.log 2 * klPMF q rstar + Real.log (1 + (Real.exp β - 1) *
      coverageVal f n fun θ ↦ (rstar θ).toReal) = gibbsFMax f n q β := by
    rw [hkl, hcov, Real.log_inv]; ring
  let S : Set ℝ := {x : ℝ | ∃ r : PMF Θ, q.support ⊆ r.support ∧ x = Real.log 2 * klPMF q r +
    Real.log (1 + (Real.exp β - 1) * coverageVal f n fun θ ↦ (r θ).toReal)}
  have hleast : IsLeast S (gibbsFMax f n q β) :=
    ⟨⟨rstar, hrstar_supp, hval.symm⟩, fun _ ⟨_, hqr, hrx⟩ ↦ hrx ▸ hμ_eq ▸
      gibbsF_le_klPMF_add_log_coverageVal f n q hβ μ hqr⟩
  exact hleast.csInf_eq.symm

end GibbsMachinery

/-! ### Appendix U finite primal/dual certificates (`app:compute`) -/

section Certificates

/-- Appendix U actual channel information certificate. -/
theorem cert_actual_info {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (β : ℝ) (μ : PMF (ListCand Y n)) :
    let W := gibbsChannel f n β μ
    channelMutualInfo q W = (β * listCov f q W - gibbsF f n q β μ -
      Real.log 2 * klPMF (channelOutputPMF q W) μ) / Real.log 2 := by
  intro W; have hdecomp := kl_channel_decompose q W μ
    (support_channelOutputPMF_gibbsChannel_subset f n q β μ)
  have hnat : Real.log 2 * ∑ θ : Θ, (q θ).toReal * klPMF (W θ) μ =
      β * listCov f q W - gibbsF f n q β μ := by
    simp_rw [klPMF_eq_sum, Finset.mul_sum, listCov_def, gibbsF_def, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [← sum_channel_const_left q W θ (Real.log (gibbsZ f n β μ θ)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hq_pos; · simp [← hq0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W θ L)) with hw0 | hw_pos; · simp [← hw0]
    have hμ_pos : 0 < (μ L).toReal := by
      by_contra hle
      have hμ0 : (μ L).toReal = 0 := le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
      have hW0 : (W θ L).toReal = 0 := by simp [W, toReal_gibbsChannel_apply, hμ0]
      linarith
    have hZ_pos := gibbsZ_pos f n β μ θ; have h2 := log_two_pos.ne'
    have hrat : (W θ L).toReal / (μ L).toReal = Real.exp (β * cov f θ L.val) / gibbsZ f n β μ θ :=
      by simp only [W, toReal_gibbsChannel_apply]; field_simp [hμ_pos.ne', hZ_pos.ne']
    rw [Real.logb, hrat, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; field_simp
  rw [hdecomp, mul_add] at hnat; rw [eq_div_iff log_two_pos.ne']; linarith

/-- Exact Lagrangian attainment of a maximizing Gibbs channel. -/
theorem lagrangian_gibbsChannel_max {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool)
    (n : ℕ) (q : PMF Θ) (β : ℝ) {μ : PMF (ListCand Y n)}
    (hmax : ∀ μ' : PMF (ListCand Y n), gibbsF f n q β μ' ≤ gibbsF f n q β μ) :
    let W := gibbsChannel f n β μ
    β * listCov f q W - Real.log 2 * channelMutualInfo q W = gibbsFMax f n q β := by
  intro W; have hcert := cert_actual_info f n q β μ; dsimp only at hcert
  rw [channelOutputPMF_gibbsChannel_eq_of_max f n q β hmax, klPMF_self, mul_zero, sub_zero,
    eq_div_iff log_two_pos.ne'] at hcert
  have hgr : IsGreatest (Set.range fun μ' : PMF (ListCand Y n) ↦ gibbsF f n q β μ')
      (gibbsF f n q β μ) := ⟨⟨μ, rfl⟩, by rintro _ ⟨μ', rfl⟩; exact hmax μ'⟩
  have heq : gibbsF f n q β μ = gibbsFMax f n q β :=
    (gibbsFMax_def f n q β).symm ▸ hgr.csSup_eq.symm
  linarith

private lemma channel_gibbs_duality_bound {Θ α : Type*} [Fintype Θ] [Fintype α]
    (q : PMF Θ) (W : DiscreteChannel Θ α) (g : Θ → α → ℝ) :
    (∑ θ : Θ, ∑ L : α, (q θ).toReal * (W θ L).toReal * g θ L) -
      Real.log (∑ L : α, (channelOutputPMF q W L).toReal *
        ∑ θ : Θ, (q θ).toReal * Real.exp (g θ L)) ≤ Real.log 2 * channelMutualInfo q W := by
  let b : Θ → α → ℝ := fun θ L ↦ (channelOutputPMF q W L).toReal * (q θ).toReal * Real.exp (g θ L)
  let s := (Finset.univ : Finset (Θ × α)); let a : Θ × α → ℝ := fun x ↦ (q x.1).toReal *
    (W x.1 x.2).toReal
  have hlog := real_log_sum_le s a (fun x ↦ b x.1 x.2)
    (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun x _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Real.exp_pos _).le) fun x _ hx ↦ by
    dsimp only [a] at hx
    have hq : 0 < (q x.1).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ hx (by simp [← h0])
    have hw : 0 < (W x.1 x.2).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ hx (by simp [← h0])
    exact (mul_pos (mul_pos (channelOutputPMF_pos hq hw) hq) (Real.exp_pos _)).ne'
  have hsum_a : ∑ x ∈ s, a x = 1 := by
    simp only [s, a, Fintype.sum_prod_type, ← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one,
      PMF.sum_toReal_eq_one]
  rw [hsum_a, one_mul, one_div, Real.log_inv] at hlog
  simp only [s, a, Fintype.sum_prod_type] at hlog
  have hsum_b : (∑ θ : Θ, ∑ L : α, b θ L) = ∑ L : α, (channelOutputPMF q W L).toReal *
      ∑ θ : Θ, (q θ).toReal * Real.exp (g θ L) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun L _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ ↦ by dsimp [b]; ring
  have hsplit : (∑ θ : Θ, ∑ L : α, (q θ).toReal * (W θ L).toReal * Real.log (((q θ).toReal *
      (W θ L).toReal) / b θ L)) = Real.log 2 * channelMutualInfo q W -
      ∑ θ : Θ, ∑ L : α, (q θ).toReal * (W θ L).toReal * g θ L := by
    rw [channelMutualInfo_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hq_pos; · simp [← hq0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W θ L)) with hw0 | hw_pos; · simp [← hw0]
    have hp := channelOutputPMF_pos hq_pos hw_pos; have h2 := log_two_pos.ne'
    have hrat : ((q θ).toReal * (W θ L).toReal) / b θ L =
        ((W θ L).toReal / (channelOutputPMF q W L).toReal) / Real.exp (g θ L) := by
      dsimp [b]; field_simp [hq_pos.ne']
    rw [hrat, Real.log_div (div_pos hw_pos hp).ne' (Real.exp_pos _).ne', Real.log_exp, Real.logb]
    field_simp
  rw [hsum_b] at hlog; linarith

/-- Appendix U channel-level lower bound certificate for `μ` and `W` with `s ≤ listCov f q W`. -/
theorem cert_lower_bound_channel {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool)
    (n : ℕ) (q : PMF Θ) {β : ℝ} (s : ℝ) (hβ : 0 ≤ β) (μ : PMF (ListCand Y n))
    {W : DiscreteChannel Θ (ListCand Y n)} (hW : s ≤ listCov f q W) :
    (β * s - gibbsF f n q β μ - Real.log (Finset.univ.sup' Finset.univ_nonempty
      (gibbsGrad f n q β μ))) / Real.log 2 ≤ channelMutualInfo q W := by
  let g : Θ → ListCand Y n → ℝ := fun θ L ↦ β * cov f θ L.val - Real.log (gibbsZ f n β μ θ)
  have hdv := channel_gibbs_duality_bound q W g
  have hlin : (∑ θ : Θ, ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * g θ L) =
      β * listCov f q W - gibbsF f n q β μ := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, sum_channel_const_left, ← gibbsF_def,
      sum_channel_cov]
  have hgrad (L : ListCand Y n) :
      (∑ θ : Θ, (q θ).toReal * Real.exp (g θ L)) = gibbsGrad f n q β μ L := by
    rw [gibbsGrad_def]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
    simp_rw [g, Real.exp_sub, Real.exp_log (gibbsZ_pos f n β μ θ), ← mul_div_assoc]
  simp_rw [hgrad] at hdv
  have hsum_pos := sum_channelOutput_mul_pos q W (gibbsGrad_pos f n q β μ)
  let M := Finset.univ.sup' Finset.univ_nonempty (gibbsGrad f n q β μ)
  have hle (L : ListCand Y n) : gibbsGrad f n q β μ L ≤ M := Finset.le_sup' _ (mem_univ L)
  have hsum_le :
      (∑ L : ListCand Y n, (channelOutputPMF q W L).toReal * gibbsGrad f n q β μ L) ≤ M :=
    (Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_left (hle L) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, (channelOutputPMF q W).sum_toReal_eq_one, one_mul])
  rw [div_le_iff₀ log_two_pos]; linarith [mul_le_mul_of_nonneg_left hW hβ,
    Real.log_le_log hsum_pos hsum_le]

/-- Appendix U rate–distortion lower bound certificate for any `μ : PMF (ListCand Y n)`. -/
theorem cert_lower_bound {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {β s : ℝ} (hβ : 0 ≤ β) (hs : s ≤ 1)
    (μ : PMF (ListCand Y n)) : (β * s - gibbsF f n q β μ - Real.log (Finset.univ.sup'
      Finset.univ_nonempty (gibbsGrad f n q β μ))) / Real.log 2 ≤ Rn f n q s := by
  obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained f n q hacc hs
  exact (cert_lower_bound_channel f n q s hβ μ hW_cov).trans_eq hW_I

/-- Appendix U geometric-programming dual lower bound certificate in log-odds coordinates. -/
theorem cert_gp_lower_bound {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {β s : ℝ} (hβ : 0 ≤ β) (hs : s ≤ 1)
    (t : Θ → ℝ) (hgp : ∀ L : ListCand Y n, ∑ θ : Θ, Real.exp (t θ + β * cov f θ L.val) ≤ 1) :
    (∑ θ : Θ, (q θ).toReal * t θ - ∑ θ : Θ, (q θ).toReal * Real.log (q θ).toReal + β * s) /
      Real.log 2 ≤ Rn f n q s := by
  obtain ⟨W, hW_cov, hW_I⟩ := Rn_attained f n q hacc hs
  let g : Θ → ListCand Y n → ℝ := fun θ L ↦ t θ - Real.log (q θ).toReal + β * cov f θ L.val
  have hdv := channel_gibbs_duality_bound q W g
  have hlin : (∑ θ : Θ, ∑ L : ListCand Y n, (q θ).toReal * (W θ L).toReal * g θ L) =
      ∑ θ : Θ, (q θ).toReal * t θ - ∑ θ : Θ, (q θ).toReal * Real.log (q θ).toReal +
        β * listCov f q W := by simp only [g, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_channel_const_left, sum_channel_cov]
  have hterm (L : ListCand Y n) (θ : Θ) :
      (q θ).toReal * Real.exp (g θ L) ≤ Real.exp (t θ + β * cov f θ L.val) := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q θ)) with hq0 | hq_pos
    · rw [← hq0, zero_mul]; exact (Real.exp_pos _).le
    · rw [show g θ L = (t θ + β * cov f θ L.val) - Real.log (q θ).toReal by dsimp [g]; ring,
        Real.exp_sub, Real.exp_log hq_pos, mul_div_cancel₀ _ hq_pos.ne']
  have hinner_pos (L : ListCand Y n) : 0 < ∑ θ : Θ, (q θ).toReal * Real.exp (g θ L) := by
    obtain ⟨θ₀, hθ₀⟩ := q.support_nonempty
    exact lt_of_lt_of_le (mul_pos (toReal_pos_of_mem_support hθ₀) (Real.exp_pos _))
      (Finset.single_le_sum (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
        (mem_univ θ₀))
  have hsum_pos := sum_channelOutput_mul_pos q W hinner_pos
  have hsum_le :
      (∑ L : ListCand Y n, (channelOutputPMF q W L).toReal *
        ∑ θ : Θ, (q θ).toReal * Real.exp (g θ L)) ≤ 1 :=
    (Finset.sum_le_sum fun L _ ↦ mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun θ _ ↦ hterm L θ).trans (hgp L)) ENNReal.toReal_nonneg).trans_eq
      (by simp)
  have hlog_le := (Real.log_le_log hsum_pos hsum_le).trans_eq Real.log_one
  rw [← hW_I, div_le_iff₀ log_two_pos]; linarith [mul_le_mul_of_nonneg_left hW_cov hβ]

end Certificates

/-! ### Strong duality: Gibbs variational form (eq. (17)) and reference-prior dual (eq. (5)) -/

section StrongDuality

private lemma gibbs_dual_term_le {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool)
    (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {β s : ℝ} (hβ : 0 ≤ β) (hs : s ≤ 1) :
    β * s - gibbsFMax f n q β ≤ Real.log 2 * Rn f n q s := by
  obtain ⟨μ, hμ_eq, hμ_max⟩ := exists_gibbsF_eq_gibbsFMax f n q β
  have hkkt := (gibbsF_max_kkt f n q β hμ_max).1
  have hcert := cert_lower_bound f n q hacc hβ hs μ; rw [div_le_iff₀ log_two_pos] at hcert
  have hlog_le : Real.log (Finset.univ.sup' Finset.univ_nonempty (gibbsGrad f n q β μ)) ≤ 0 :=
    (Real.log_le_log (lt_of_lt_of_le (gibbsGrad_pos f n q β μ default)
      (Finset.le_sup' (gibbsGrad f n q β μ) (mem_univ default)))
      (Finset.sup'_le _ _ fun L _ ↦ hkkt L)).trans_eq Real.log_one
  linarith [hμ_eq]

private lemma gibbs_variational_lt_one {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool)
    (n : ℕ) (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {s : ℝ} (hs1 : s < 1) :
    Real.log 2 * Rn f n q s ≤ sSup {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * s - gibbsFMax f n q β} := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ W : DiscreteChannel Θ (ListCand Y n),
    p.1 ≤ listCov f q W ∧ Real.log 2 * channelMutualInfo q W ≤ p.2}
  have hE_conv : Convex ℝ E := by
    rintro ⟨c₁, y₁⟩ ⟨W₁, hc₁, hy₁⟩ ⟨c₂, y₂⟩ ⟨W₂, hc₂, hy₂⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩; have hab' : a' + b' = 1 := Subtype.ext hab
    refine ⟨channelMix hab' W₁ W₂, ?_, ?_⟩
    · change a * c₁ + b * c₂ ≤ listCov f q (channelMix hab' W₁ W₂)
      rw [listCov_channelMix f q hab']
      exact add_le_add (mul_le_mul_of_nonneg_left hc₁ ha) (mul_le_mul_of_nonneg_left hc₂ hb)
    · change Real.log 2 * channelMutualInfo q (channelMix hab' W₁ W₂) ≤ a * y₁ + b * y₂
      have hmi : Real.log 2 * channelMutualInfo q (channelMix hab' W₁ W₂) ≤ Real.log 2 *
          (a * channelMutualInfo q W₁ + b * channelMutualInfo q W₂) :=
        mul_le_mul_of_nonneg_left (channelMutualInfo_channelMix_le hab' q W₁ W₂) log_two_pos.le
      dsimp only at hy₁ hy₂; nlinarith [mul_le_mul_of_nonneg_left hy₁ ha,
        mul_le_mul_of_nonneg_left hy₂ hb]
  have hE_seq : IsSeqClosed E := by
    intro p p₀ hp hp_lim; choose W hWc hWy using hp
    obtain ⟨Wstar, φ, hφ_mono, hcov_t, hmi_t⟩ := chanSeq_subseq_tendsto f q W
    exact ⟨Wstar, le_of_tendsto_of_tendsto' ((continuous_fst.continuousAt.tendsto.comp hp_lim).comp
      hφ_mono.tendsto_atTop) hcov_t fun k ↦ hWc (φ k), le_of_tendsto_of_tendsto'
      (hmi_t.const_mul (Real.log 2)) ((continuous_snd.continuousAt.tendsto.comp hp_lim).comp
        hφ_mono.tendsto_atTop) fun k ↦ hWy (φ k)⟩
  obtain ⟨W₁, hW₁⟩ := exists_full_cov_channel f n q hacc
  let M₀ : ℝ := Real.log 2 * channelMutualInfo q W₁
  have hW₁_mem (c y : ℝ) (hc : c ≤ 1) (hy : M₀ ≤ y) : (c, y) ∈ E := ⟨W₁, hc.trans_eq hW₁.symm, hy⟩
  have hbdd : BddAbove {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * s - gibbsFMax f n q β} :=
    ⟨Real.log 2 * Rn f n q s, fun _ ⟨_, hβ, hx⟩ ↦ hx ▸ gibbs_dual_term_le f n q hacc hβ hs1.le⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let x₀ : ℝ × ℝ := (s, Real.log 2 * Rn f n q s - ε)
  have hx₀ : x₀ ∉ E := by
    rintro ⟨W, hWc, hWy⟩
    linarith [mul_le_mul_of_nonneg_left (Rn_le_of_le_listCov f n q hWc) log_two_pos.le]
  obtain ⟨φ, u, hφ_x₀, hφ_E⟩ := geometric_hahn_banach_point_closed hE_conv hE_seq.isClosed hx₀
  let a : ℝ := φ (1, 0); let b : ℝ := φ (0, 1)
  have hφ_eq (p : ℝ × ℝ) : φ p = a * p.1 + b * p.2 := by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; simp [a, b, mul_comm]
  have hb_nn : 0 ≤ b := by
    by_contra hlt; have hb_neg : b < 0 := not_le.mp hlt
    let t : ℝ := max 0 ((u - a - b * M₀ - 1) / b)
    have hsep := hφ_E _ (hW₁_mem 1 (M₀ + t) le_rfl (le_add_of_nonneg_right (le_max_left _ _)))
    rw [hφ_eq] at hsep
    have hbt : t * b ≤ u - a - b * M₀ - 1 := (div_le_iff_of_neg hb_neg).mp (le_max_right _ _)
    linarith
  have ha_np : a ≤ 0 := by
    by_contra hlt; have ha_pos : 0 < a := not_le.mp hlt
    let t : ℝ := max 0 ((a + b * M₀ - u + 1) / a)
    have hsep := hφ_E _ (hW₁_mem (1 - t) M₀ (sub_le_self 1 (le_max_left _ _)) le_rfl)
    rw [hφ_eq] at hsep
    have hat : a + b * M₀ - u + 1 ≤ t * a := (div_le_iff₀ ha_pos).mp (le_max_right _ _)
    linarith
  have hb_pos : 0 < b := lt_of_le_of_ne hb_nn fun hb0 ↦ by
    have hsep0 := hφ_x₀.trans (hφ_E _ (hW₁_mem 1 M₀ le_rfl le_rfl))
    rw [hφ_eq, hφ_eq, ← hb0, zero_mul, zero_mul, add_zero, add_zero] at hsep0; nlinarith
  let β : ℝ := -a / b; obtain ⟨μ, _, hμ_max⟩ := exists_gibbsF_eq_gibbsFMax f n q β
  let Wstar := gibbsChannel f n β μ
  have hsep := hφ_x₀.trans (hφ_E (listCov f q Wstar, Real.log 2 * channelMutualInfo q Wstar)
    ⟨Wstar, le_rfl, le_rfl⟩)
  rw [hφ_eq, hφ_eq] at hsep; have hdiv := div_lt_div_of_pos_right hsep hb_pos
  have ha_eq : a = -β * b := by dsimp [β]; field_simp [hb_pos.ne']
  rw [ha_eq, show (-β * b * s + b * (Real.log 2 * Rn f n q s - ε)) / b = Real.log 2 * Rn f n q s -
      ε - β * s by field_simp [hb_pos.ne']; ring,
    show (-β * b * listCov f q Wstar + b * (Real.log 2 * channelMutualInfo q Wstar)) / b =
      Real.log 2 * channelMutualInfo q Wstar - β * listCov f q Wstar by
      field_simp [hb_pos.ne']; ring] at hdiv
  have hlag := lagrangian_gibbsChannel_max f n q β hμ_max; dsimp only at hlag
  linarith [le_csSup hbdd ⟨β, div_nonneg (neg_nonneg.mpr ha_np) hb_pos.le, rfl⟩]

/-- Eq. (17) Gibbs variational strong duality:
$(\ln 2)\mathcal{R}_n(q, s) = \sup_{\beta \ge 0}\{\beta s - \max_\mu F_\beta(\mu)\}$. -/
theorem gibbs_variational {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    Real.log 2 * Rn f n q s =
      sSup {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * s - gibbsFMax f n q β} := by
  have hweak : sSup {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * s - gibbsFMax f n q β} ≤
      Real.log 2 * Rn f n q s := csSup_le ⟨0 * s - gibbsFMax f n q 0, 0, le_rfl, rfl⟩
    fun _ ⟨_, hβ, hx⟩ ↦ hx ▸ gibbs_dual_term_le f n q hacc hβ hs.2
  refine le_antisymm ?_ hweak; rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · have hleft := (Rn_leftContinuous_one f n q hacc).const_mul (Real.log 2)
    have hbdd1 : BddAbove {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * 1 - gibbsFMax f n q β} :=
      ⟨Real.log 2 * Rn f n q 1, fun _ ⟨_, hβ, hx⟩ ↦ hx ▸ gibbs_dual_term_le f n q hacc hβ le_rfl⟩
    have hle_t : ∀ t ∈ Set.Iio (1 : ℝ), Real.log 2 * Rn f n q t ≤
        sSup {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * 1 - gibbsFMax f n q β} := fun t ht ↦ by
      refine (gibbs_variational_lt_one f n q hacc ht).trans (csSup_le
        ⟨0 * t - gibbsFMax f n q 0, 0, le_rfl, rfl⟩ ?_)
      rintro _ ⟨β, hβ, rfl⟩; have ht1 : t < 1 := ht
      exact (show β * t - gibbsFMax f n q β ≤ β * 1 - gibbsFMax f n q β by nlinarith).trans
        (le_csSup hbdd1 ⟨β, hβ, rfl⟩)
    have h_nebot : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]; exact right_nhdsWithin_Ioo_neBot zero_lt_one
    exact le_of_tendsto hleft (eventually_nhdsWithin_of_forall hle_t)
  · exact gibbs_variational_lt_one f n q hacc hs1

private lemma one_add_exp_sub_one_mul (c β : ℝ) :
    1 + (Real.exp β - 1) * c = (c + (1 - c) * Real.exp (-β)) * Real.exp β := by
  have he := (Real.exp_pos β).ne'; rw [Real.exp_neg]; field_simp; ring

private lemma log_two_mul_klb (s c : ℝ) :
    Real.log 2 * klb s c = s * Real.log (s / c) + (1 - s) * Real.log ((1 - s) / (1 - c)) := by
  rw [klb_eq_logb, Real.logb, Real.logb]; have h2 := log_two_pos.ne'; field_simp

private lemma log_two_mul_klb_one (c : ℝ) : Real.log 2 * klb 1 c = -Real.log c := by
  rw [log_two_mul_klb]; simp [Real.log_inv]

/-- Log-moment upper bound for the one-sided binary KL divergence. -/
lemma klp_beta_upper {s c β : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hβ : 0 ≤ β) : β * s - Real.log (1 + (Real.exp β - 1) * c) ≤ Real.log 2 * klp s c := by
  by_cases hsc : s ≤ c
  · rw [klp_of_le hsc, mul_zero, sub_nonpos]
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (by simp : (1 : ℝ) ∈ Set.Ioi 0)
      (Real.exp_pos β : Real.exp β ∈ Set.Ioi 0) (sub_nonneg.mpr hc1) hc0.le (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, Real.log_exp] at hconc
    rw [show (1 - c) * 1 + c * Real.exp β = 1 + (Real.exp β - 1) * c by ring] at hconc
    exact (mul_le_mul_of_nonneg_left hsc hβ).trans (by linarith)
  · have hcs : c < s := not_le.mp hsc; rw [klp_of_lt hcs]
    rcases eq_or_lt_of_le hs1 with rfl | hs_lt
    · rw [log_two_mul_klb_one]
      have hpos_in : 0 < c + (1 - c) * Real.exp (-β) :=
        add_pos_of_pos_of_nonneg hc0 (mul_nonneg (sub_nonneg.mpr hcs.le) (Real.exp_pos _).le)
      have hlog_in : Real.log c ≤ Real.log (c + (1 - c) * Real.exp (-β)) := Real.log_le_log hc0
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hcs.le) (Real.exp_pos _).le))
      rw [one_add_exp_sub_one_mul, Real.log_mul hpos_in.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    · have h1s : 0 < 1 - s := sub_pos.mpr hs_lt
      have h1c : 0 < 1 - c := sub_pos.mpr (hcs.trans hs_lt)
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2
        (div_pos h1c h1s : (1 - c) / (1 - s) ∈ Set.Ioi 0)
        (div_pos (mul_pos hc0 (Real.exp_pos β)) (hc0.trans hcs) : c * Real.exp β / s ∈ Set.Ioi 0)
        h1s.le hs0 (by ring)
      have hsum : (1 - s) * ((1 - c) / (1 - s)) + s * (c * Real.exp β / s) =
          1 + (Real.exp β - 1) * c := by
        have hs0' := (hc0.trans hcs).ne'; have h1s' := h1s.ne'; field_simp; ring
      simp only [smul_eq_mul] at hconc
      rw [hsum, Real.log_div h1c.ne' h1s.ne',
        Real.log_div (mul_pos hc0 (Real.exp_pos β)).ne' (hc0.trans hcs).ne',
        Real.log_mul hc0.ne' (Real.exp_pos β).ne', Real.log_exp] at hconc
      rw [log_two_mul_klb, Real.log_div (hc0.trans hcs).ne' hc0.ne',
        Real.log_div h1s.ne' h1c.ne']; linarith

/-- Binary log-moment variational identity:
$(\ln 2)\,\mathrm{kl}_+(s \| c) = \sup_{\beta \ge 0} \{\beta s - \ln(1 + (e^\beta - 1)c)\}$. -/
theorem klp_eq_sup_beta {s c : ℝ} (hs : s ∈ Set.Icc 0 1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Real.log 2 * klp s c =
      sSup {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * s - Real.log (1 + (Real.exp β - 1) * c)} := by
  have hbdd : BddAbove {x : ℝ | ∃ β : ℝ, 0 ≤ β ∧ x = β * s - Real.log (1 + (Real.exp β - 1) * c)} :=
    ⟨Real.log 2 * klp s c, fun _ ⟨_, hβ, hx⟩ ↦ hx ▸ klp_beta_upper hs.1 hs.2 hc0 hc1 hβ⟩
  refine le_antisymm ?_ (csSup_le ⟨0 * s - Real.log (1 + (Real.exp 0 - 1) * c), 0, le_rfl, rfl⟩
    fun _ ⟨β, hβ, hx⟩ ↦ hx ▸ klp_beta_upper hs.1 hs.2 hc0 hc1 hβ)
  by_cases hsc : s ≤ c
  · rw [klp_of_le hsc, mul_zero]; exact le_trans (by simp) (le_csSup hbdd ⟨0, le_rfl, rfl⟩)
  · have hcs : c < s := not_le.mp hsc; rw [klp_of_lt hcs]
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · rw [log_two_mul_klb_one]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_; let δ : ℝ := c * (Real.exp ε - 1)
      have hδ : 0 < δ := mul_pos hc0 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
      let β : ℝ := max 0 (Real.log ((1 - c) / δ))
      have hle_exp : (1 - c) * Real.exp (-β) ≤ δ := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos β)]
        have h1 : (1 - c) / δ ≤ Real.exp β := by
          rw [← Real.exp_log (div_pos (sub_pos.mpr hcs) hδ)]
          exact Real.exp_le_exp.mpr (le_max_right _ _)
        rw [div_le_iff₀ hδ] at h1; linarith
      have hpos_in : 0 < c + (1 - c) * Real.exp (-β) :=
        add_pos_of_pos_of_nonneg hc0 (mul_nonneg (sub_nonneg.mpr hcs.le) (Real.exp_pos _).le)
      have hlog_in : Real.log (c + (1 - c) * Real.exp (-β)) ≤ Real.log (c * Real.exp ε) :=
        Real.log_le_log hpos_in (by dsimp [δ] at hle_exp; linarith)
      rw [Real.log_mul hc0.ne' (Real.exp_pos ε).ne', Real.log_exp] at hlog_in
      have hpt := le_csSup hbdd ⟨β, le_max_left _ _, rfl⟩
      rw [one_add_exp_sub_one_mul, Real.log_mul hpos_in.ne' (Real.exp_pos β).ne', Real.log_exp,
        mul_one] at hpt; linarith
    · have h1s : 0 < 1 - s := sub_pos.mpr hs_lt
      have h1c : 0 < 1 - c := sub_pos.mpr (hcs.trans hs_lt)
      let u : ℝ := s * (1 - c) / (c * (1 - s))
      have hu1 : 1 < u := by rw [one_lt_div (mul_pos hc0 h1s)]; nlinarith
      let β : ℝ := Real.log u
      have harg : 1 + (Real.exp β - 1) * c = (1 - c) / (1 - s) := by
        rw [Real.exp_log (zero_lt_one.trans hu1)]; dsimp [u]
        have hc0' := hc0.ne'; have h1s' := h1s.ne'; field_simp; ring
      have hval : β * s - Real.log (1 + (Real.exp β - 1) * c) = Real.log 2 * klb s c := by
        have hβ_eq : β = Real.log (s / c) - Real.log ((1 - s) / (1 - c)) := by
          dsimp [β, u]; rw [show s * (1 - c) / (c * (1 - s)) = (s / c) / ((1 - s) / (1 - c)) by
            have hc0' := hc0.ne'; have h1c' := h1c.ne'; have h1s' := h1s.ne'; field_simp]
          exact Real.log_div (div_pos (hc0.trans hcs) hc0).ne' (div_pos h1s h1c).ne'
        rw [harg, log_two_mul_klb, hβ_eq, show Real.log ((1 - c) / (1 - s)) =
          -Real.log ((1 - s) / (1 - c)) by rw [← Real.log_inv, inv_div]]; ring
      exact hval ▸ le_csSup hbdd ⟨β, (Real.log_pos hu1).le, rfl⟩

/-- Weak duality for eq. (5): $\mathrm{kl}_+(s \| V_n(r)) - D(q \| r) \le \mathcal{R}_n(q, s)$
for every reference prior `r` with `q.support ⊆ r.support`. -/
theorem thm2_dual_weak {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    {r : PMF Θ} (hqr : q.support ⊆ r.support) :
    klp s (coverageVal f n fun θ ↦ (r θ).toReal) - klPMF q r ≤ Rn f n q s := by
  obtain ⟨θ₀, hθ₀⟩ := r.support_nonempty
  have hc0 := coverageVal_pos_of_pos f n (fun _ ↦ ENNReal.toReal_nonneg)
    (toReal_pos_of_mem_support hθ₀) (hacc θ₀)
  have hc1 : coverageVal f n (fun θ ↦ (r θ).toReal) ≤ 1 :=
    (coverageVal_le_sum f n fun _ ↦ ENNReal.toReal_nonneg).trans_eq r.sum_toReal_eq_one
  have hsup : Real.log 2 * klp s (coverageVal f n fun θ ↦ (r θ).toReal) ≤
      Real.log 2 * (Rn f n q s + klPMF q r) := by
    rw [klp_eq_sup_beta hs hc0 hc1]
    refine csSup_le ⟨0 * s - Real.log (1 + (Real.exp 0 - 1) *
      coverageVal f n fun θ ↦ (r θ).toReal), 0, le_rfl, rfl⟩ fun _ ⟨β, hβ, hx⟩ ↦ hx ▸ ?_
    obtain ⟨μ, hμ_eq, _⟩ := exists_gibbsF_eq_gibbsFMax f n q β
    have hbr := hμ_eq ▸ gibbsF_le_klPMF_add_log_coverageVal f n q hβ μ hqr
    linarith [gibbs_dual_term_le f n q hacc hβ hs.2]
  linarith [(mul_le_mul_iff_right₀ log_two_pos).mp hsup]

/-- **Eq. (5) strong duality**: $\mathcal{R}_n(q, s) = \sup_{r:\, q \ll r}
\{\mathrm{kl}_+(s \| V_n(r)) - D(q \| r)\}$ for $s \in [0, 1]$. -/
theorem thm2_dual {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    Rn f n q s = sSup {x : ℝ | ∃ r : PMF Θ, q.support ⊆ r.support ∧
      x = klp s (coverageVal f n fun θ ↦ (r θ).toReal) - klPMF q r} := by
  let Sset : Set ℝ := {x : ℝ | ∃ r : PMF Θ, q.support ⊆ r.support ∧
    x = klp s (coverageVal f n fun θ ↦ (r θ).toReal) - klPMF q r}
  have hbdd : BddAbove Sset := ⟨Rn f n q s, fun _ ⟨_, hqr, hx⟩ ↦
    hx ▸ thm2_dual_weak f n q hacc hs hqr⟩
  refine le_antisymm ?_ (csSup_le ⟨_, q, Set.Subset.rfl, rfl⟩ fun _ ⟨_, hqr, hx⟩ ↦
    hx ▸ thm2_dual_weak f n q hacc hs hqr)
  have hsup_le : Real.log 2 * Rn f n q s ≤ Real.log 2 * sSup Sset := by
    rw [gibbs_variational f n q hacc hs]
    refine csSup_le ⟨0 * s - gibbsFMax f n q 0, 0, le_rfl, rfl⟩ ?_; rintro _ ⟨β, hβ, rfl⟩
    have hsub (r : PMF Θ) (hqr : q.support ⊆ r.support) :
        β * s - (Real.log 2 * klPMF q r + Real.log (1 + (Real.exp β - 1) *
          coverageVal f n fun θ ↦ (r θ).toReal)) ≤ Real.log 2 * sSup Sset := by
      obtain ⟨θ₀, hθ₀⟩ := r.support_nonempty
      have hc0 := coverageVal_pos_of_pos f n (fun _ ↦ ENNReal.toReal_nonneg)
        (toReal_pos_of_mem_support hθ₀) (hacc θ₀)
      have hc1 : coverageVal f n (fun θ ↦ (r θ).toReal) ≤ 1 :=
        (coverageVal_le_sum f n fun _ ↦ ENNReal.toReal_nonneg).trans_eq r.sum_toReal_eq_one
      have hklp := klp_beta_upper hs.1 hs.2 hc0 hc1 hβ
      have hmem := mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨r, hqr, rfl⟩) log_two_pos.le; linarith
    have hneg_le : -(Real.log 2 * sSup Sset - β * s) ≤ gibbsFMax f n q β := by
      rw [gibbs_bridge f n q hβ]
      exact le_csInf ⟨_, q, Set.Subset.rfl, rfl⟩ fun _ ⟨r, hqr, hx⟩ ↦ by linarith [hsub r hqr]
    linarith
  exact (mul_le_mul_iff_right₀ log_two_pos).mp hsup_le

end StrongDuality

/-! ### Positivity of `klb`, zero-information threshold, strict monotonicity, and exact coverage -/

section StrictMonotonicity

private lemma real_mul_log_div_sub_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : v = 0 → u = 0) : 0 ≤ u * Real.log (u / v) - (u - v) := by
  rcases eq_or_lt_of_le hu with rfl | hupos; · simp [hv]
  have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm (mt huv hupos.ne'))
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hupos hvpos); rw [inv_div] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
  have hvu : u * (1 - v / u) = u - v := by field_simp [hupos.ne']
  linarith

/-- Strict positivity of binary relative entropy when `0 < b < a ≤ 1`. -/
theorem klb_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha1 : a ≤ 1) : 0 < klb a b := by
  have ha_pos : 0 < a := hb.trans hba
  have hlog1 := Real.log_lt_sub_one_of_pos (div_pos hb ha_pos) ((div_lt_one ha_pos).mpr hba).ne
  rw [show Real.log (b / a) = -Real.log (a / b) by rw [← Real.log_inv, inv_div]] at hlog1
  have hterm1 : 0 < a * Real.log (a / b) - (a - b) := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : 1 - b / a < Real.log (a / b)) ha_pos
    have hsimp : a * (1 - b / a) = a - b := by field_simp [ha_pos.ne']
    linarith
  have hterm2 := real_mul_log_div_sub_nonneg (sub_nonneg.mpr ha1)
    (sub_nonneg.mpr (hba.le.trans ha1)) fun h1b ↦ by linarith
  have hklb := log_two_mul_klb a b
  exact (mul_pos_iff_of_pos_left log_two_pos).mp (by linarith)

/-- Exact zero-information threshold: $\mathcal{R}_n(q, s) = 0 \iff s \le V_n(q)$ for `s ≤ 1`. -/
theorem Rn_eq_zero_iff {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {s : ℝ} (hs : s ≤ 1) :
    Rn f n q s = 0 ↔ s ≤ coverageVal f n fun θ ↦ (q θ).toReal := by
  refine ⟨fun h0 ↦ ?_, Rn_eq_zero_of_le_Vn f n q⟩
  by_contra hlt; have hVn_lt : coverageVal f n (fun θ ↦ (q θ).toReal) < s := not_le.mp hlt
  obtain ⟨θ₀, hθ₀⟩ := q.support_nonempty
  have hVn_pos := coverageVal_pos_of_pos f n (fun _ ↦ ENNReal.toReal_nonneg)
    (toReal_pos_of_mem_support hθ₀) (hacc θ₀)
  have hdual := thm2_dual_weak f n q hacc ⟨(hVn_pos.trans hVn_lt).le, hs⟩ Set.Subset.rfl
  rw [klPMF_self, sub_zero, klp_of_lt hVn_lt, h0] at hdual
  exact (klb_pos hVn_pos hVn_lt hs).not_ge hdual

/-- Strict monotonicity of $\mathcal{R}_n(q, \cdot)$ on $[V_n(q), 1]$. -/
theorem Rn_strictMonoOn {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) :
    StrictMonoOn (Rn f n q) (Set.Icc (coverageVal f n fun θ ↦ (q θ).toReal) 1) := by
  let Vn := coverageVal f n fun θ ↦ (q θ).toReal; have hconv := Rn_convexOn f n q hacc
  intro s₁ hs₁ s₂ hs₂ h12
  have hR2_pos : 0 < Rn f n q s₂ := lt_of_le_of_ne (Rn_nonneg f n q s₂) fun h0 ↦
    (not_le.mpr (lt_of_le_of_lt hs₁.1 h12)) ((Rn_eq_zero_iff f n q hacc hs₂.2).mp h0.symm)
  rcases eq_or_lt_of_le hs₁.1 with hEq | _
  · rw [← hEq, Rn_eq_zero_of_le_Vn f n q le_rfl]; exact hR2_pos
  · let t : ℝ := (s₂ - s₁) / (s₂ - Vn); have hden : 0 < s₂ - Vn := by linarith
    have ht_pos : 0 < t := div_pos (sub_pos.mpr h12) hden
    have ht_lt : t < 1 := (div_lt_one hden).mpr (by linarith)
    have hVn1 : Vn ≤ 1 := (coverageVal_le_sum f n fun _ ↦
      ENNReal.toReal_nonneg).trans_eq q.sum_toReal_eq_one
    have hcomb : t * Vn + (1 - t) * s₂ = s₁ := by dsimp [t]; field_simp [hden.ne']; ring
    have hle := hconv.2 hVn1 hs₂.2 ht_pos.le (sub_nonneg.mpr ht_lt.le) (by ring)
    simp only [smul_eq_mul] at hle; rw [hcomb, Rn_eq_zero_of_le_Vn f n q le_rfl, mul_zero,
      zero_add] at hle; exact hle.trans_lt (mul_lt_of_lt_one_left hR2_pos (by linarith))

/-- An optimal list channel for $s \in [V_n(q), 1]$ attains coverage exactly $s$. -/
theorem opt_channel_coverage_eq {Θ Y : Type*} [Fintype Θ] [Fintype Y] (f : Θ → Y → Bool) (n : ℕ)
    (q : PMF Θ) (hacc : ∀ θ, ∃ y, f θ y = true) {s : ℝ}
    (hs : s ∈ Set.Icc (coverageVal f n fun θ ↦ (q θ).toReal) 1)
    {W : DiscreteChannel Θ (ListCand Y n)} (hW_cov : s ≤ listCov f q W)
    (hW_opt : channelMutualInfo q W = Rn f n q s) : listCov f q W = s := by
  refine le_antisymm ?_ hW_cov; by_contra hlt; have hgt : s < listCov f q W := not_le.mp hlt
  have hstrict := Rn_strictMonoOn f n q hacc hs ⟨hs.1.trans hgt.le, listCov_le_one f q W⟩ hgt
  linarith [Rn_le_of_le_listCov f n q (le_refl (listCov f q W))]

end StrictMonotonicity

end Papers.arxiv_2610_12211
end
