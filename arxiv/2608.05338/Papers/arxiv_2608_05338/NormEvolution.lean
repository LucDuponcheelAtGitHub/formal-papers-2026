module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mashrab E. Akramov, Jambul R. Yusupov,
   Matthias Ehrhardt, Davron U. Matrasulov, "Transparent boundary conditions for the spatially
   discrete Schrödinger equation: Reflectionless quantum transport in 1D lattices",
   arXiv:2608.05338 (v1), https://arxiv.org/abs/2608.05338v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05338.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.PSeries

/-!
# Lattice Norm Evolution and Gaussian Wave Packet Data

Formalization of the Section 3 Gaussian wave packet initial data (`paper.tex:581-586`) and
continuous-time lattice discrete norm evolution (`paper.tex:590-592`) of `arXiv:2608.05338v1`:

- Square-summability and $\ell^2(\mathbb{Z})$ membership of `gaussianWavePacket`, monotonicity
  `discreteNorm h J ψ ≤ wholeLatticeNorm h ψ`, and existence of a positive normalization
  constant $A > 0$ for both general positive $(h, \sigma)$ and the Section 3 parameters.
- Time derivative of site probability density $|\Psi_j(t)|^2$ along local solutions of
  `\eqref{sdse}`, continuous-time whole-lattice norm conservation $M_{\mathbb{Z}}(t) =
  M_{\mathbb{Z}}(0)$, and explicit verification of $M_{\mathbb{Z}}(t) = h$ alongside
  finite-box evacuation $M(t) \to 0$ as $t \to \infty$ for the lattice Bessel Green's function.

## Main declarations

- `Papers.arxiv_2608_05338.summable_norm_sq_gaussianWavePacket`,
  `Papers.arxiv_2608_05338.memℓp_gaussianWavePacket`,
  `Papers.arxiv_2608_05338.discreteNorm_le_wholeLatticeNorm`,
  `Papers.arxiv_2608_05338.exists_unit_norm_gaussianWavePacket_of_pos`,
  `Papers.arxiv_2608_05338.exists_unit_norm_gaussianWavePacket`
- `Papers.arxiv_2608_05338.hasDerivAt_norm_sq_discreteSchrodingerAt`,
  `Papers.arxiv_2608_05338.wholeLatticeNorm_const_of_sol`,
  `Papers.arxiv_2608_05338.wholeLatticeNorm_const_of_bounded_sol`,
  `Papers.arxiv_2608_05338.bessel_green_wholeLatticeNorm_eq_and_box_tendsto_zero`

## Source correspondence

- `paper.tex:581-586`: `summable_norm_sq_gaussianWavePacket`, `memℓp_gaussianWavePacket`,
  `exists_unit_norm_gaussianWavePacket_of_pos`, `exists_unit_norm_gaussianWavePacket`
- Eq. `\eqref{norm}` (`paper.tex:590-592`): `discreteNorm_le_wholeLatticeNorm`,
  `hasDerivAt_norm_sq_discreteSchrodingerAt`, `wholeLatticeNorm_const_of_sol`,
  `wholeLatticeNorm_const_of_bounded_sol`, `bessel_green_wholeLatticeNorm_eq_and_box_tendsto_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05338

open Filter MeasureTheory Set
open scoped Topology ENNReal

private lemma im_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).im = 0 := by
  simp [Complex.mul_im]
  ring

private lemma im_two_mul (z : ℂ) : (2 * z).im = 2 * z.im := by simp

private lemma im_conj_mul_swap (a b : ℂ) :
    (starRingEnd ℂ a * b).im = -(starRingEnd ℂ b * a).im := by
  simp [Complex.mul_im]
  ring

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {u : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) u) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) u := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_atTop_cofinite_of_injective {f : ℕ → ℤ} (hf : Function.Injective f) :
    Tendsto f atTop cofinite := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cofinite] at hs
  obtain ⟨N, hN⟩ := (hs.preimage hf.injOn).bddAbove
  rw [Filter.mem_atTop_sets]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hns
  have hle : n ≤ N := hN hns
  omega

private lemma sum_Icc_neg_sub (f : ℤ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (f (j - 1) - f j) = f (-(N : ℤ) - 1) - f (N : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ)
          (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert, ih]
    · push_cast
      ring
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

private lemma summable_norm_sq_of_memℓp {ι : Type*} {f : ι → ℂ} (hf : Memℓp f 2) :
    Summable (fun j : ι ↦ ‖f j‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hf
  simpa using h

private lemma tendsto_symm_Icc_sum_of_summable {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f j) atTop (𝓝 (∑' j : ℤ, f j)) := by
  have hIcc : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN j hj ↦ ?_⟩
    rw [Finset.mem_Icc]
    have hle : j.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hj).trans hN
    omega
  exact hf.hasSum.comp hIcc

/-! ### Gaussian wave packet initial data and Section 3 parameters -/

/-- Square-summability of the Gaussian wave packet initial data (`paper.tex:583`) for $h > 0$ and
$\sigma > 0$. -/
theorem summable_norm_sq_gaussianWavePacket {A h x₀ σ k₀ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    Summable (fun j : ℤ ↦ ‖gaussianWavePacket A h x₀ σ k₀ j‖ ^ 2) := by
  let m : ℝ := min 1 (h ^ 2 / (2 * σ ^ 2))
  have hm : 0 < m := lt_min zero_lt_one (by positivity)
  let C : ℝ := A ^ 2 * ((1 + x₀ ^ 2 / σ ^ 2) / m)
  have hinv_sum : Summable (fun j : ℤ ↦ (1 + (j : ℝ) ^ 2)⁻¹) := by
    have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective)
      dsimp only [Function.comp_apply]
      refine inv_anti₀ (by positivity) ?_
      push_cast
      nlinarith
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat, hnat.congr fun n ↦ by simp⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) (hinv_sum.mul_left C)
  rw [norm_gaussianWavePacket_sq, latticeCoord_def]
  let u : ℝ := ((j : ℝ) * h - x₀) ^ 2 / σ ^ 2
  have hu_nn : 0 ≤ u := by positivity
  have hexp_ge : 1 + u ≤ Real.exp u := by
    linarith [Real.add_one_le_exp u]
  have hexp_le : Real.exp (-((j : ℝ) * h - x₀) ^ 2 / σ ^ 2) ≤ (1 + u)⁻¹ := by
    rw [show -((j : ℝ) * h - x₀) ^ 2 / σ ^ 2 = -u by dsimp [u]; ring, Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  have hpoly : m * (1 + (j : ℝ) ^ 2) ≤ (1 + x₀ ^ 2 / σ ^ 2) * (1 + u) := by
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ h ^ 2 / (2 * σ ^ 2) := min_le_right _ _
    have hsq : ((j : ℝ) * h) ^ 2 ≤ 2 * ((j : ℝ) * h - x₀) ^ 2 + 2 * x₀ ^ 2 := by
      nlinarith [sq_nonneg (((j : ℝ) * h - x₀) - x₀)]
    have hdiv : h ^ 2 / (2 * σ ^ 2) * (j : ℝ) ^ 2 ≤ u + x₀ ^ 2 / σ ^ 2 := by
      rw [show h ^ 2 / (2 * σ ^ 2) * (j : ℝ) ^ 2 = ((j : ℝ) * h) ^ 2 / (2 * σ ^ 2) by ring,
        show u + x₀ ^ 2 / σ ^ 2 = (2 * ((j : ℝ) * h - x₀) ^ 2 + 2 * x₀ ^ 2) / (2 * σ ^ 2) by
          dsimp [u]; field_simp [hσ.ne']]
      gcongr
    have haux : 1 + (u + x₀ ^ 2 / σ ^ 2) ≤ (1 + x₀ ^ 2 / σ ^ 2) * (1 + u) := by
      nlinarith [div_nonneg (sq_nonneg x₀) (sq_nonneg σ), hu_nn]
    calc m * (1 + (j : ℝ) ^ 2) = m + m * (j : ℝ) ^ 2 := by ring
      _ ≤ 1 + (h ^ 2 / (2 * σ ^ 2)) * (j : ℝ) ^ 2 := by gcongr
      _ ≤ 1 + (u + x₀ ^ 2 / σ ^ 2) := by gcongr
      _ ≤ (1 + x₀ ^ 2 / σ ^ 2) * (1 + u) := haux
  have hinv_le : (1 + u)⁻¹ ≤ ((1 + x₀ ^ 2 / σ ^ 2) / m) * (1 + (j : ℝ) ^ 2)⁻¹ := by
    rw [← one_div (1 + u), ← one_div (1 + (j : ℝ) ^ 2), div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by linarith) (by positivity)]
    simpa only [one_mul] using hpoly
  calc A ^ 2 * Real.exp (-((j : ℝ) * h - x₀) ^ 2 / σ ^ 2)
      ≤ A ^ 2 * (1 + u)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg A)
    _ ≤ A ^ 2 * (((1 + x₀ ^ 2 / σ ^ 2) / m) * (1 + (j : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_le (sq_nonneg A)
    _ = C * (1 + (j : ℝ) ^ 2)⁻¹ := by dsimp [C]; ring

/-- $\ell^2(\mathbb{Z})$ membership (`Memℓp ... 2`) of `gaussianWavePacket A h x₀ σ k₀`
(`paper.tex:583`) for $h > 0$ and $\sigma > 0$. -/
theorem memℓp_gaussianWavePacket {A h x₀ σ k₀ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    Memℓp (gaussianWavePacket A h x₀ σ k₀) 2 := by
  refine memℓp_gen ?_
  simpa using summable_norm_sq_gaussianWavePacket (A := A) (k₀ := k₀) (x₀ := x₀) hh hσ

/-- Monotonicity of truncated norm vs whole-lattice norm: $M(t) \le M_{\mathbb{Z}}(t)$
(`paper.tex:590, 592`) for $h \ge 0$ and $\psi \in \ell^2(\mathbb{Z})$. -/
theorem discreteNorm_le_wholeLatticeNorm {h : ℝ} (hh : 0 ≤ h) (J : ℕ) {ψ : ℤ → ℂ}
    (hψ : Memℓp ψ 2) :
    discreteNorm h J ψ ≤ wholeLatticeNorm h ψ := by
  rw [discreteNorm_def, wholeLatticeNorm_def]
  refine mul_le_mul_of_nonneg_left ?_ hh
  have hsum := summable_norm_sq_of_memℓp hψ
  let s : Finset ℤ := (Finset.range (J + 1)).map Nat.castEmbedding
  have hle := hsum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
  simpa [s] using hle

/-- Unit-norm Gaussian wave packet existence for any $h > 0$, $x_0$, $\sigma > 0$, $k_0$: there
exists $A > 0$ with `wholeLatticeNorm h (gaussianWavePacket A h x₀ σ k₀) = 1`. -/
theorem exists_unit_norm_gaussianWavePacket_of_pos {h x₀ σ k₀ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    ∃ A : ℝ, 0 < A ∧ wholeLatticeNorm h (gaussianWavePacket A h x₀ σ k₀) = 1 := by
  have hsum1 : Summable (fun j : ℤ ↦ Real.exp (-((latticeCoord h j - x₀) ^ 2) / σ ^ 2)) := by
    simpa [norm_gaussianWavePacket_sq] using
      summable_norm_sq_gaussianWavePacket (A := 1) (k₀ := k₀) (x₀ := x₀) hh hσ
  set S : ℝ := ∑' j : ℤ, Real.exp (-((latticeCoord h j - x₀) ^ 2) / σ ^ 2)
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (Real.exp_pos _) (hsum1.le_tsum 0 (fun _ _ ↦ (Real.exp_pos _).le))
  have hhS_pos : 0 < h * S := mul_pos hh hS_pos
  let A : ℝ := (Real.sqrt (h * S))⁻¹
  refine ⟨A, inv_pos.mpr (Real.sqrt_pos.mpr hhS_pos), ?_⟩
  rw [wholeLatticeNorm_def]
  simp only [norm_gaussianWavePacket_sq, tsum_mul_left]
  rw [show A ^ 2 = (h * S)⁻¹ by simp [A, inv_pow, Real.sq_sqrt hhS_pos.le]]
  change h * ((h * S)⁻¹ * S) = 1
  field_simp [hh.ne', hS_pos.ne']

/-- Section 3 parameter instantiation (`paper.tex:581-592`): $L = 10$, $x_0 = L / 2 = 5$,
$\sigma = 1$, $k_0 = 5$, $J = 400$, $h = 0.025$, $\Delta t = 6.25 \times 10^{-6}$, with positive
unit-norm constant $A > 0$, `Memℓp ψ₀ 2`, and `0 ≤ discreteNorm h J ψ₀ ≤ wholeLatticeNorm h ψ₀`. -/
theorem exists_unit_norm_gaussianWavePacket :
    let L : ℝ := 10
    let x₀ : ℝ := 5
    let σ : ℝ := 1
    let k₀ : ℝ := 5
    let J : ℕ := 400
    let h : ℝ := 0.025
    let dt : ℝ := 6.25e-6
    L / (J : ℝ) = h ∧ x₀ = L / 2 ∧ 0 < dt ∧
      ∃ A : ℝ, 0 < A ∧
        let ψ₀ := gaussianWavePacket A h x₀ σ k₀
        Memℓp ψ₀ 2 ∧
        wholeLatticeNorm h ψ₀ = 1 ∧
        0 ≤ discreteNorm h J ψ₀ ∧
        discreteNorm h J ψ₀ ≤ wholeLatticeNorm h ψ₀ := by
  intro L x₀ σ k₀ J h dt
  have hh : 0 < h := by norm_num [h]
  have hσ : 0 < σ := by norm_num [σ]
  obtain ⟨A, hA, hnorm⟩ := exists_unit_norm_gaussianWavePacket_of_pos (x₀ := x₀) (k₀ := k₀) hh hσ
  have hmem : Memℓp (gaussianWavePacket A h x₀ σ k₀) 2 := memℓp_gaussianWavePacket hh hσ
  refine ⟨by norm_num [L, J, h], by norm_num [L, x₀], by norm_num [dt],
    A, hA, hmem, hnorm, discreteNorm_nonneg hh.le J _,
    discreteNorm_le_wholeLatticeNorm hh.le J hmem⟩

/-! ### Continuous-time whole-lattice norm conservation and finite-box exit -/

/-- Time derivative of the site probability density $|\Psi_j(t)|^2$ for a local solution of the
spatially discrete Schrödinger equation (`paper.tex:169, 590`) when $h \ne 0$. -/
theorem hasDerivAt_norm_sq_discreteSchrodingerAt {h : ℝ} (hh : h ≠ 0) {Ψ : ℤ → ℝ → ℂ}
    {j : ℤ} {t : ℝ} (hsol : IsDiscreteSchrodingerAt h Ψ j t) :
    HasDerivAt (fun s ↦ ‖Ψ j s‖ ^ 2)
      (((starRingEnd ℂ (Ψ (j - 1) t) * Ψ j t).im -
        (starRingEnd ℂ (Ψ j t) * Ψ (j + 1) t).im) / h ^ 2) t := by
  rw [isDiscreteSchrodingerAt_iff] at hsol
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hre : HasDerivAt (fun s ↦ (Ψ j s).re)
      (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hsol
  have him : HasDerivAt (fun s ↦ (Ψ j s).im)
      (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hsol
  have hsq : HasDerivAt (fun s ↦ (Ψ j s).re ^ 2 + (Ψ j s).im ^ 2)
      (2 * (Ψ j t).re * (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j).re +
        2 * (Ψ j t).im * (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j).im) t := by
    refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hfun : (fun s ↦ (Ψ j s).re ^ 2 + (Ψ j s).im ^ 2) = fun s ↦ ‖Ψ j s‖ ^ 2 := by
    ext s
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hfun] at hsq
  refine hsq.congr_deriv ?_
  have hre_inner : 2 * (Ψ j t).re * (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j).re +
        2 * (Ψ j t).im * (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j).im =
      2 * (starRingEnd ℂ (Ψ j t) * (Complex.I * discreteLaplacian h (fun k ↦ Ψ k t) j)).re := by
    simp [Complex.mul_re]
    ring
  rw [hre_inner, discreteLaplacian_def]
  have hprod : starRingEnd ℂ (Ψ j t) *
        (Complex.I * ((Ψ (j - 1) t - 2 * Ψ j t + Ψ (j + 1) t) / ((2 : ℂ) * (h : ℂ) ^ 2))) =
      ((1 / (2 * h ^ 2) : ℝ) : ℂ) * (Complex.I *
        (starRingEnd ℂ (Ψ j t) * Ψ (j - 1) t -
          2 * (starRingEnd ℂ (Ψ j t) * Ψ j t) +
          starRingEnd ℂ (Ψ j t) * Ψ (j + 1) t)) := by
    push_cast
    field_simp [hc]
  rw [hprod, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.add_im, Complex.sub_im,
    im_two_mul, im_conj_mul_self, im_conj_mul_swap (Ψ j t) (Ψ (j - 1) t)]
  ring

/-- Conservation of the whole-lattice discrete norm $M_{\mathbb{Z}}(t) = M_{\mathbb{Z}}(0)$
(`paper.tex:592`) for any $\ell^2(\mathbb{Z})$ solution of `\eqref{sdse}` whose norm is
integrable on $[0, t]$. -/
theorem wholeLatticeNorm_const_of_sol {h : ℝ} {Ψ : ℤ → ℝ → ℂ}
    (hsol : IsWholeLatticeSchrodingerSol h Ψ) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntegrableOn (fun s ↦ wholeLatticeNorm h (fun j ↦ Ψ j s)) (Icc 0 t)) :
    wholeLatticeNorm h (fun j ↦ Ψ j t) = wholeLatticeNorm h (fun j ↦ Ψ j 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  rw [isWholeLatticeSchrodingerSol_iff] at hsol
  rcases hsol with ⟨hh, hmem, hcont, hode⟩
  have hcont_sq : ∀ k : ℤ, ContinuousOn (fun s ↦ ‖Ψ k s‖ ^ 2) (Icc 0 t) := fun k ↦
    ((hcont k).mono Icc_subset_Ici_self).norm.pow 2
  have hInt_Ioc : ∀ k : ℤ, IntegrableOn (fun s ↦ ‖Ψ k s‖ ^ 2) (Ioc 0 t) := fun k ↦
    (hcont_sq k).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hAEM : ∀ k : ℤ, AEMeasurable (fun s ↦ ENNReal.ofReal (‖Ψ k s‖ ^ 2))
      (volume.restrict (Ioc 0 t)) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((hcont_sq k).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hton := MeasureTheory.lintegral_tsum hAEM
  have hlhs_eq : ∫⁻ s in Ioc 0 t, ∑' k : ℤ, ENNReal.ofReal (‖Ψ k s‖ ^ 2) =
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (wholeLatticeNorm h (fun k ↦ Ψ k s) / h) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsum_s : Summable (fun k : ℤ ↦ ‖Ψ k s‖ ^ 2) :=
      summable_norm_sq_of_memℓp (hmem s hs.1.le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_s, wholeLatticeNorm_def,
      mul_div_cancel_left₀ _ hh.ne']
  have hlhs_lt : ∫⁻ s in Ioc 0 t,
      ENNReal.ofReal (wholeLatticeNorm h (fun k ↦ Ψ k s) / h) < ⊤ := by
    have hdiv : IntegrableOn (fun s ↦ wholeLatticeNorm h (fun k ↦ Ψ k s) / h) (Ioc 0 t) :=
      (hint.mono_set Ioc_subset_Icc_self).div_const h
    have hfin := hdiv.2
    refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hfin
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
      (div_nonneg (wholeLatticeNorm_nonneg hh.le _) hh.le)]
  have htsum_ne_top : ∑' k : ℤ, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (‖Ψ k s‖ ^ 2) ≠ ⊤ := by
    rw [← hton, hlhs_eq]
    exact hlhs_lt.ne
  have hI_lim_ennreal : Tendsto
      (fun k : ℤ ↦ ∫⁻ s in Ioc 0 t, ENNReal.ofReal (‖Ψ k s‖ ^ 2)) cofinite (𝓝 0) :=
    ENNReal.tendsto_cofinite_zero_of_tsum_ne_top htsum_ne_top
  let I : ℤ → ℝ := fun k ↦ ∫ s in Ioc 0 t, ‖Ψ k s‖ ^ 2
  have hI_lim : Tendsto I cofinite (𝓝 0) := by
    have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hI_lim_ennreal
    rw [ENNReal.toReal_zero] at hto
    refine hto.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, I]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hInt_Ioc k)
      (Eventually.of_forall fun _ ↦ sq_nonneg _), ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  let flux : ℤ → ℝ → ℝ := fun k s ↦ (starRingEnd ℂ (Ψ k s) * Ψ (k + 1) s).im / h ^ 2
  have hflux_cont : ∀ k : ℤ, ContinuousOn (flux k) (Icc 0 t) := fun k ↦
    (((Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn ((hcont k).mono Icc_subset_Ici_self)).mul
        ((hcont (k + 1)).mono Icc_subset_Ici_self)))).div_const (h ^ 2))
  have hpart : ∀ N : ℕ,
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j t‖ ^ 2) -
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j 0‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, (flux (-(N : ℤ) - 1) s - flux (N : ℤ) s) := fun N ↦ by
    let P : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j s‖ ^ 2
    have hP_cont : ContinuousOn P (Icc 0 t) :=
      continuousOn_finset_sum' _ fun j _ ↦ hcont_sq j
    have hP_deriv : ∀ s ∈ Ioo 0 t,
        HasDerivAt P (flux (-(N : ℤ) - 1) s - flux (N : ℤ) s) s := fun s hs ↦ by
      have hsum : HasDerivAt P
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (flux (j - 1) s - flux j s)) s := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        simpa only [flux, sub_add_cancel, sub_div] using
          hasDerivAt_norm_sq_discreteSchrodingerAt hh.ne' (hode j s hs.1)
      rwa [sum_Icc_neg_sub (fun k ↦ flux k s) N] at hsum
    have hD_int : IntervalIntegrable (fun s ↦ flux (-(N : ℤ) - 1) s - flux (N : ℤ) s)
        volume 0 t :=
      ((hflux_cont _).sub (hflux_cont _)).intervalIntegrable_of_Icc ht_pos.le
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      hP_cont hP_deriv hD_int).symm
  have hbound : ∀ N : ℕ,
      |(∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j t‖ ^ 2) -
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j 0‖ ^ 2)| ≤
        (1 / (2 * h ^ 2)) *
          (I (-(N : ℤ) - 1) + I (-(N : ℤ)) + I (N : ℤ) + I ((N : ℤ) + 1)) := fun N ↦ by
    rw [hpart N]
    have h_abs_int : |∫ s in (0 : ℝ)..t, (flux (-(N : ℤ) - 1) s - flux (N : ℤ) s)| ≤
        ∫ s in Ioc 0 t, |flux (-(N : ℤ) - 1) s - flux (N : ℤ) s| := by
      rw [← intervalIntegral.integral_of_le ht_pos.le]
      exact intervalIntegral.abs_integral_le_integral_abs ht_pos.le
    have h_dom : IntegrableOn (fun s ↦ (1 / (2 * h ^ 2)) *
        (‖Ψ (-(N : ℤ) - 1) s‖ ^ 2 + ‖Ψ (-(N : ℤ)) s‖ ^ 2 +
          ‖Ψ (N : ℤ) s‖ ^ 2 + ‖Ψ ((N : ℤ) + 1) s‖ ^ 2)) (Ioc 0 t) :=
      (((hInt_Ioc _).add (hInt_Ioc _)).add (hInt_Ioc _)).add (hInt_Ioc _) |>.const_mul _
    have h_flux_le : ∀ k : ℤ, ∀ s : ℝ,
        |flux k s| ≤ (1 / (2 * h ^ 2)) * (‖Ψ k s‖ ^ 2 + ‖Ψ (k + 1) s‖ ^ 2) := fun k s ↦ by
      have him_le : |(starRingEnd ℂ (Ψ k s) * Ψ (k + 1) s).im| ≤
          ‖Ψ k s‖ * ‖Ψ (k + 1) s‖ := by
        calc |(starRingEnd ℂ (Ψ k s) * Ψ (k + 1) s).im|
            ≤ ‖starRingEnd ℂ (Ψ k s) * Ψ (k + 1) s‖ := Complex.abs_im_le_norm _
          _ = ‖Ψ k s‖ * ‖Ψ (k + 1) s‖ := by rw [norm_mul, Complex.norm_conj]
      have hsq_le : ‖Ψ k s‖ * ‖Ψ (k + 1) s‖ ≤ (‖Ψ k s‖ ^ 2 + ‖Ψ (k + 1) s‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖Ψ k s‖ - ‖Ψ (k + 1) s‖)]
      dsimp only [flux]
      rw [abs_div, abs_of_pos (sq_pos_of_ne_zero hh.ne')]
      calc |(starRingEnd ℂ (Ψ k s) * Ψ (k + 1) s).im| / h ^ 2
          ≤ ((‖Ψ k s‖ ^ 2 + ‖Ψ (k + 1) s‖ ^ 2) / 2) / h ^ 2 := by gcongr; exact him_le.trans hsq_le
        _ = (1 / (2 * h ^ 2)) * (‖Ψ k s‖ ^ 2 + ‖Ψ (k + 1) s‖ ^ 2) := by ring
    have h_mono : ∫ s in Ioc 0 t, |flux (-(N : ℤ) - 1) s - flux (N : ℤ) s| ≤
        ∫ s in Ioc 0 t, (1 / (2 * h ^ 2)) *
          (‖Ψ (-(N : ℤ) - 1) s‖ ^ 2 + ‖Ψ (-(N : ℤ)) s‖ ^ 2 +
            ‖Ψ (N : ℤ) s‖ ^ 2 + ‖Ψ ((N : ℤ) + 1) s‖ ^ 2) := by
      refine setIntegral_mono_on
        (((hflux_cont _).sub (hflux_cont _)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs
        h_dom measurableSet_Ioc fun s _ ↦ ?_
      have h1 := h_flux_le (-(N : ℤ) - 1) s
      have h2 := h_flux_le (N : ℤ) s
      rw [show -(N : ℤ) - 1 + 1 = -(N : ℤ) by ring] at h1
      calc |flux (-(N : ℤ) - 1) s - flux (N : ℤ) s|
          ≤ |flux (-(N : ℤ) - 1) s| + |flux (N : ℤ) s| := abs_sub _ _
        _ ≤ (1 / (2 * h ^ 2)) * (‖Ψ (-(N : ℤ) - 1) s‖ ^ 2 + ‖Ψ (-(N : ℤ)) s‖ ^ 2) +
              (1 / (2 * h ^ 2)) * (‖Ψ (N : ℤ) s‖ ^ 2 + ‖Ψ ((N : ℤ) + 1) s‖ ^ 2) :=
            add_le_add h1 h2
        _ = (1 / (2 * h ^ 2)) *
              (‖Ψ (-(N : ℤ) - 1) s‖ ^ 2 + ‖Ψ (-(N : ℤ)) s‖ ^ 2 +
                ‖Ψ (N : ℤ) s‖ ^ 2 + ‖Ψ ((N : ℤ) + 1) s‖ ^ 2) := by ring
    have h_eval : ∫ s in Ioc 0 t, (1 / (2 * h ^ 2)) *
          (‖Ψ (-(N : ℤ) - 1) s‖ ^ 2 + ‖Ψ (-(N : ℤ)) s‖ ^ 2 +
            ‖Ψ (N : ℤ) s‖ ^ 2 + ‖Ψ ((N : ℤ) + 1) s‖ ^ 2) =
        (1 / (2 * h ^ 2)) *
          (I (-(N : ℤ) - 1) + I (-(N : ℤ)) + I (N : ℤ) + I ((N : ℤ) + 1)) := by
      rw [integral_const_mul]
      congr 1
      have h12 : ∫ s in Ioc 0 t, (‖Ψ (-(N : ℤ) - 1) s‖ ^ 2 + ‖Ψ (-(N : ℤ)) s‖ ^ 2) =
          I (-(N : ℤ) - 1) + I (-(N : ℤ)) :=
        integral_add (hInt_Ioc _) (hInt_Ioc _)
      have h123 : ∫ s in Ioc 0 t,
            (‖Ψ (-(N : ℤ) - 1) s‖ ^ 2 + ‖Ψ (-(N : ℤ)) s‖ ^ 2 + ‖Ψ (N : ℤ) s‖ ^ 2) =
          I (-(N : ℤ) - 1) + I (-(N : ℤ)) + I (N : ℤ) := by
        rw [← h12]
        exact integral_add ((hInt_Ioc _).add (hInt_Ioc _)) (hInt_Ioc _)
      rw [← h123]
      exact integral_add (((hInt_Ioc _).add (hInt_Ioc _)).add (hInt_Ioc _)) (hInt_Ioc _)
    exact h_abs_int.trans (h_mono.trans_eq h_eval)
  have h1 : Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) atTop cofinite :=
    tendsto_atTop_cofinite_of_injective fun _ _ e ↦ by omega
  have h2 : Tendsto (fun N : ℕ ↦ -(N : ℤ)) atTop cofinite :=
    tendsto_atTop_cofinite_of_injective fun _ _ e ↦ by omega
  have h3 : Tendsto (fun N : ℕ ↦ (N : ℤ)) atTop cofinite :=
    tendsto_atTop_cofinite_of_injective Int.ofNat_injective
  have h4 : Tendsto (fun N : ℕ ↦ (N : ℤ) + 1) atTop cofinite :=
    tendsto_atTop_cofinite_of_injective fun _ _ e ↦ by omega
  have hrhs_lim : Tendsto (fun N : ℕ ↦
      (1 / (2 * h ^ 2)) * (I (-(N : ℤ) - 1) + I (-(N : ℤ)) + I (N : ℤ) + I ((N : ℤ) + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero] using
      ((((hI_lim.comp h1).add (hI_lim.comp h2)).add (hI_lim.comp h3)).add
        (hI_lim.comp h4)).const_mul (1 / (2 * h ^ 2))
  have hdiff_lim : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j t‖ ^ 2) -
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j 0‖ ^ 2)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by simpa [Real.norm_eq_abs] using hbound N) hrhs_lim
  have hlhs_lim : Tendsto (fun N : ℕ ↦
        (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j t‖ ^ 2) -
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j 0‖ ^ 2))
      atTop (𝓝 ((∑' j : ℤ, ‖Ψ j t‖ ^ 2) - (∑' j : ℤ, ‖Ψ j 0‖ ^ 2))) :=
    (tendsto_symm_Icc_sum_of_summable (summable_norm_sq_of_memℓp (hmem t ht))).sub
      (tendsto_symm_Icc_sum_of_summable (summable_norm_sq_of_memℓp (hmem 0 le_rfl)))
  have heq : (∑' j : ℤ, ‖Ψ j t‖ ^ 2) - (∑' j : ℤ, ‖Ψ j 0‖ ^ 2) = 0 :=
    tendsto_nhds_unique hlhs_lim hdiff_lim
  rw [wholeLatticeNorm_def, wholeLatticeNorm_def, sub_eq_zero.mp heq]

/-- Whole-lattice norm conservation $M_{\mathbb{Z}}(t) = M_{\mathbb{Z}}(0)$ (`paper.tex:592`) for
any uniformly $\ell^2(\mathbb{Z})$-bounded solution of `\eqref{sdse}` on $[0, t]$. -/
theorem wholeLatticeNorm_const_of_bounded_sol {h : ℝ} {Ψ : ℤ → ℝ → ℂ}
    (hsol : IsWholeLatticeSchrodingerSol h Ψ) {t : ℝ} (ht : 0 ≤ t) {M₀ : ℝ}
    (hbdd : ∀ s ∈ Icc 0 t, wholeLatticeNorm h (fun j ↦ Ψ j s) ≤ M₀) :
    wholeLatticeNorm h (fun j ↦ Ψ j t) = wholeLatticeNorm h (fun j ↦ Ψ j 0) := by
  have hsol' := (isWholeLatticeSchrodingerSol_iff).mp hsol
  rcases hsol' with ⟨hh, hmem, hcont, _⟩
  let g : ℕ → ℝ → ℝ := fun N s ↦ h * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖Ψ j s‖ ^ 2
  have hg_meas : ∀ N : ℕ, AEStronglyMeasurable (g N) (volume.restrict (Icc 0 t)) := fun N ↦
    ((continuousOn_const.mul (continuousOn_finset_sum' _ fun j _ ↦
      ((hcont j).mono Icc_subset_Ici_self).norm.pow 2)).aestronglyMeasurable measurableSet_Icc)
  have hg_lim : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
      Tendsto (fun N : ℕ ↦ g N s) atTop (𝓝 (wholeLatticeNorm h (fun j ↦ Ψ j s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [wholeLatticeNorm_def]
    exact (tendsto_symm_Icc_sum_of_summable
      (summable_norm_sq_of_memℓp (hmem s hs.1))).const_mul h
  have hmeas : AEStronglyMeasurable (fun s ↦ wholeLatticeNorm h (fun j ↦ Ψ j s))
      (volume.restrict (Icc 0 t)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hg_meas hg_lim
  let g_ind : ℝ → ℝ := Set.indicator (Icc 0 t) (fun s ↦ wholeLatticeNorm h (fun j ↦ Ψ j s))
  have hg_ind_meas : AEStronglyMeasurable g_ind volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hmeas
  have hint_ind : IntegrableOn g_ind (Icc 0 t) volume := by
    refine Measure.integrableOn_of_bounded (measure_Icc_lt_top.ne) hg_ind_meas (M := M₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    dsimp only [g_ind]
    rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (wholeLatticeNorm_nonneg hh.le _)]
    exact hbdd s hs
  have hint : IntegrableOn (fun s ↦ wholeLatticeNorm h (fun j ↦ Ψ j s)) (Icc 0 t) :=
    hint_ind.congr_fun (fun s hs ↦ Set.indicator_of_mem hs _) measurableSet_Icc
  exact wholeLatticeNorm_const_of_sol hsol ht hint

/-- Exact whole-lattice norm conservation $M_{\mathbb{Z}}(t) = h$ and finite-box evacuation
$M(t) \to 0$ as $t \to \infty$ (`paper.tex:590-592`) for the lattice Bessel Green's function
$\Psi_j(t) = \mathrm{i}^{j - 1} \mathrm{e}^{-\mathrm{i} t / h^2} J_{j - 1}(t / h^2)$. -/
theorem bessel_green_wholeLatticeNorm_eq_and_box_tendsto_zero {h : ℝ} (hh : 0 < h) (J : ℕ) :
    let Ψ : ℤ → ℝ → ℂ := fun j t ↦
      Complex.I ^ (j - 1) * Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ)) *
        (Real.besselJ ((j - 1 : ℤ) : ℝ) (t / h ^ 2) : ℂ)
    (∀ t : ℝ, wholeLatticeNorm h (fun j ↦ Ψ j t) = h) ∧
      Tendsto (fun t : ℝ ↦ discreteNorm h J (fun j ↦ Ψ j t)) atTop (𝓝 0) := by
  intro Ψ
  have hnorm_sq : ∀ (j : ℤ) (t : ℝ),
      ‖Ψ j t‖ ^ 2 = (Real.besselJ ((j - 1 : ℤ) : ℝ) (t / h ^ 2)) ^ 2 := fun j t ↦ by
    have hexp : ‖Complex.exp (-Complex.I * ((t / h ^ 2 : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((t / h ^ 2 : ℝ) : ℂ) = ((-(t / h ^ 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hzpow : ‖Complex.I ^ (j - 1)‖ = 1 := by
      rw [norm_zpow, Complex.norm_I, one_zpow]
    dsimp only [Ψ]
    rw [norm_mul, norm_mul, hzpow, hexp, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  constructor
  · intro t
    rw [wholeLatticeNorm_def]
    have hsum : HasSum (fun j : ℤ ↦ ‖Ψ j t‖ ^ 2) 1 := by
      have hsub := (Equiv.subRight (1 : ℤ)).hasSum_iff.mpr (Real.hasSum_besselJ_sq (t / h ^ 2))
      refine hsub.congr_fun fun j ↦ ?_
      dsimp [Function.comp_apply, Equiv.subRight]
      exact hnorm_sq j t
    rw [hsum.tsum_eq, mul_one]
  · have harg : Tendsto (fun t : ℝ ↦ t / h ^ 2) atTop atTop :=
      tendsto_id.atTop_div_const (sq_pos_of_pos hh)
    have hsite : ∀ j : ℕ, Tendsto (fun t : ℝ ↦ ‖Ψ (j : ℤ) t‖ ^ 2) atTop (𝓝 0) := fun j ↦ by
      have hbessel_lim : Tendsto (fun t : ℝ ↦ Real.besselJ (((j : ℤ) - 1 : ℤ) : ℝ) (t / h ^ 2))
          atTop (𝓝 0) := by
        have hbd : ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
            |Real.besselJ (((j : ℤ) - 1 : ℤ) : ℝ) x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
          rcases j with _ | k
          · obtain ⟨C, hC, hJ1⟩ :=
              PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half (ν := 1) (by norm_num)
            refine ⟨C, hC, fun x hx ↦ ?_⟩
            have hneg := Real.besselJ_neg_int 1 x
            simp only [Int.cast_neg, Int.cast_one, zpow_one, neg_one_mul] at hneg
            have heq : Real.besselJ ((((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) x = -Real.besselJ 1 x := by
              simpa using hneg
            rw [heq, abs_neg]
            exact hJ1 x hx
          · have hν : (-1 : ℝ) < (((((k + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ)) := by
              push_cast
              linarith [k.cast_nonneg (α := ℝ)]
            exact PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half hν
        obtain ⟨C, _, hJ⟩ := hbd
        have hpow : Tendsto (fun t : ℝ ↦ C * (t / h ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
          have hr := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp harg
          simpa using hr.const_mul C
        refine squeeze_zero_norm' ?_ hpow
        filter_upwards [harg.eventually_ge_atTop 1] with t ht
        rw [Real.norm_eq_abs]
        exact hJ (t / h ^ 2) ht
      have hsq : Tendsto (fun t : ℝ ↦ (Real.besselJ (((j : ℤ) - 1 : ℤ) : ℝ) (t / h ^ 2)) ^ 2)
          atTop (𝓝 0) := by
        simpa using hbessel_lim.pow 2
      exact hsq.congr fun t ↦ (hnorm_sq (j : ℤ) t).symm
    have hsum_lim : Tendsto (fun t : ℝ ↦ h * ∑ j ∈ Finset.range (J + 1), ‖Ψ (j : ℤ) t‖ ^ 2)
        atTop (𝓝 0) := by
      have hs := tendsto_finset_sum' (Finset.range (J + 1)) fun j _ ↦ hsite j
      simpa using hs.const_mul h
    refine hsum_lim.congr fun t ↦ ?_
    exact (discreteNorm_def h J (fun j ↦ Ψ j t)).symm

end Papers.arxiv_2608_05338

end
